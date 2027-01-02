"""Rebuild independent modules against pinned public outputs on ARM64."""
import json
import os
import platform
from pathlib import Path
import signal
import subprocess as sp
import sys
import tempfile
import time
import traceback
import remaining as ci
from remaining import reader, require

HERE = Path(__file__).resolve().parent
OUT = Path('collected')
INDEX = '00d5726c6cbc82aa7682bbd3093c2afacb8305c3c7d8303c43b16097b9382148'


def lake(args, log, limit):
    cmd = ['lake', '--no-ansi', '--wfail', *args]
    print('Starting', *cmd[:7], flush=True)
    with log.open('w') as sink:
        with sp.Popen(cmd, stdout=sink, stderr=sp.STDOUT, start_new_session=True) as proc:
            started = time.monotonic()
            while proc.poll() is None:
                try:
                    proc.wait(30)
                except sp.TimeoutExpired:
                    secs = int(time.monotonic() - started)
                    print(log.name, secs, 'seconds', flush=True)
                    sp.run(['ps', '-C', 'lean', '-o', 'pid,etimes,time,rss,pcpu,stat'])
                    if secs >= limit:
                        os.killpg(proc.pid, signal.SIGTERM)
                        try:
                            proc.wait(10)
                        except sp.TimeoutExpired:
                            os.killpg(proc.pid, signal.SIGKILL)
                        raise TimeoutError(log.name)
    print(log.read_text(errors='replace')[-2400:])
    require(proc.returncode == 0, 'Lake failed: ' + log.name)


def run(group, folder):
    require(platform.machine() == 'aarch64' and os.environ['GITHUB_REPOSITORY'] == reader.REPO, 'wrong runner')
    inputs = json.loads((HERE / 'held.json').read_bytes())[group]
    names = list(inputs)
    p = reader.plan.make_plan(names, base=ci.ROOT)
    require(all(p['hashes'][n] == h for n,h in inputs.items()), 'changed inputs')
    index = folder / 'index-63010.json'
    reader.get(reader.RELEASES + reader.TAG + '/' + index.name, index, 64 * 1024**2)
    require(reader.digest(index) == INDEX, 'unexpected index')
    idx = json.loads(index.read_bytes())
    deps = [n for n in p['order'] if n not in inputs]
    require(not set(names).intersection(idx['entries']), 'already built')
    require(all(set(p['deps'][n]) <= idx['entries'].keys() for n in names), 'blocked')
    reader.validate(idx, ci.ROOT, deps, plan_data=p)
    print('Verified', len(deps), 'dependencies for', names)
    ci.restore_deps(idx, deps, folder)
    roots = sorted({d for n in names for d in p['deps'][n]})
    lake(['--rehash','--no-build','build', *['+' + d for d in roots]], OUT/'inputs.log', 1200)
    passed = {}
    for n in names:
        key = n.split('.')[-1]
        try:
            lake(['build', '+' + n], OUT/(key + '.log'), 3600)
            ci.check_trace(n, p['deps'][n])
            lake(['--rehash','--no-build','build','+' + n], OUT/(key + '.check.log'), 600)
            sp.run(['git','diff','--exit-code','--','StacksFrontier','StacksCore','lean-toolchain','lakefile.toml','lake-manifest.json'],check=True)
            f = OUT / (key + '.tar.zst')
            reader.archive.pack([n], f)
            passed[n] = dict(sha256=reader.digest(f), input=p['hashes'][n], file=f.name,
                             head=os.environ['GITHUB_SHA'], run=os.environ['GITHUB_RUN_ID'])
            (OUT/'passed.json').write_text(json.dumps(passed, indent=2))
            print('Verified', n, passed[n])
        except Exception:
            traceback.print_exc()
    require(set(passed) == set(names), 'not all targets passed')


if __name__ == '__main__':
    OUT.mkdir()
    with tempfile.TemporaryDirectory(dir=os.environ['RUNNER_TEMP']) as tmp:
        run(sys.argv[1], Path(tmp))
