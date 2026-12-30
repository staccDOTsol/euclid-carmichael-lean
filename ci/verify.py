"""Check the pinned Lean certificates and execute the full C++ sweep at checkout root."""
from bisect import bisect_right
from itertools import accumulate
import json
from math import isqrt, prod
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

PIN = 'leanprover/lean4:v4.37.1'
CONTRACT = 'ci/contract.json'
WORKFLOW = '.github/workflows/lean-and-companion-ci.yml'
SOURCE = 'search_ec12_fast.cpp'
MODULES = ('EuclidCarmichael.lean', 'ci/StatementLocks.lean')
INCOMPLETE = ('11', '30000', '--divisor-budget=0')
DEFAULT = (12, 10**14)
LEAN = ['lean', '-DwarningAsError=true', '-DautoImplicit=false']
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def unique(pairs):
    obj = {}
    for key, val in pairs:
        require(key not in obj, f'duplicate key {key}')
        obj[key] = val
    return obj


def integrity():
    files = set()
    for directory, dirs, names in os.walk('.'):
        if directory == '.':
            for entries in (dirs, names):  # linked worktrees use a .git file
                if '.git' in entries:
                    entries.remove('.git')
        for name in dirs + names:
            path = Path(directory, name)
            require(not path.is_symlink(), f'unexpected symlink {path}')
        files.update(str(Path(directory, name)) for name in names)
    listed = set()
    for line in Path('SHA256SUMS.txt').read_text().splitlines():
        match = re.fullmatch(r'[0-9a-f]{64}  (.+)', line)
        require(match, f'bad manifest line {line!r}')
        path = match[1]
        require(path in files and path not in listed and path != 'SHA256SUMS.txt',
                f'noncanonical, duplicate or missing file {path}')
        listed.add(path)
    missing = files - listed - {'SHA256SUMS.txt'}
    require(not missing, f'unlisted files {sorted(missing)}')
    required = {WORKFLOW, CONTRACT, 'ci/verify.py', 'lean-toolchain', *MODULES, SOURCE,
                'README.md', 'LICENSE', 'P0_FIX_RESULT.md'}
    require(required <= listed, f'missing files {sorted(required - listed)}')
    subprocess.run(['shasum', '-a', '256', '-c', 'SHA256SUMS.txt'], check=True)
    return listed


# Inspect compiled declarations directly. No name extraction from source
# and no matching pretty-printed messages on stdout.
PROBE = r"""import Lean
import MODULE
open Lean
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `MODULE | throwError "missing module"
  let data := env.header.moduleData[idx.toNat]!
  let imports := data.imports.map (·.module)
  unless imports == EXPECTED_IMPORTS do
    throwError "unexpected imports {imports}"
  let mut rows : Array Json := #[]
  for name in data.constNames do
    match (← getConstInfo name) with
    | .axiomInfo _ => throwError "custom axiom {name}"
    | .thmInfo _ =>
      let axs ← collectAxioms name
      for ax in axs do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "unapproved axiom {ax} in {name}"
      rows := rows.push (toJson (name.toString, axs.map fun a => a.toString))
    | _ => pure ()
  IO.FS.writeFile "observed.json" (Json.arr rows).compress
"""


def compile_proofs(proofs, temp):
    require(any(proofs.values()), 'empty theorem contract')
    build = temp / 'build'
    build.mkdir()
    env = dict(os.environ, LEAN_PATH=str(build), ELAN_TOOLCHAIN=PIN)
    version = subprocess.check_output(['lean', '--version'], env=env, text=True)
    require(version.startswith('Lean (version 4.37.1,'), f'wrong Lean executable: {version}')
    print(version, end='', flush=True)
    for path, expected in proofs.items():
        require(re.fullmatch(r'[a-zA-Z][a-zA-Z0-9_]*(/[a-zA-Z][a-zA-Z0-9_]*)*\.lean', path),
                f'unsupported module path {path}')
        require(isinstance(expected, dict), f'expected theorem map in {path}')
        for name, axs in expected.items():
            require(isinstance(axs, list) and len(set(axs)) == len(axs)
                    and set(axs) <= STANDARD, f'invalid axiom contract for {name}')
        module = path[:-5].replace('/', '.')
        dest = build / path
        dest.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(path, dest)
        subprocess.run([*LEAN, '-o', path[:-5] + '.olean', path],
                       cwd=build, env=env, check=True, timeout=1200)
        probe = temp / 'BackfillAudit.lean'
        # Lean 4.37.1 records two implicit Init entries even for zero source imports.
        imports = '#[`Init, `Init]' if path == MODULES[0] else '#[`Init, `Init, `EuclidCarmichael]'
        probe.write_text(PROBE.replace('MODULE', module).replace('EXPECTED_IMPORTS', imports))
        result = temp / 'observed.json'
        result.unlink(missing_ok=True)
        subprocess.run([*LEAN, probe.name], cwd=temp, env=env, check=True, timeout=240)
        observed = unique(json.loads(result.read_text()))
        for name in sorted(observed.keys() | expected.keys()):
            actual, wanted = observed.get(name), expected.get(name)
            require(actual is not None and wanted is not None and sorted(actual) == sorted(wanted),
                    f'{path} {name} expected {wanted}, observed {actual}')
        print(f'{path} exact axiom sets matched for {len(observed)} theorems', flush=True)
    return env


def prime(q):
    return q >= 2 and all(q % d for d in range(2, isqrt(q) + 1))


PRIMES = [p for p in range(2, 38) if prime(p)]


def products(primes, limit):
    values = [1]
    for p in primes:
        # Include newly appended multiples while processing p, for all its powers.
        i = 0
        while i < len(values):
            x = values[i] * p
            if x <= limit:
                values.append(x)
            i += 1
    return sorted(values)


def coverage(ps, limit):
    # Independent of the C++ DFS. Each k splits uniquely across disjoint prime sets.
    left = products(ps[::2], limit)
    right = products(ps[1::2], limit)
    prefix = list(accumulate(right, initial=0))
    count = largest = total = 0
    for x in left:
        j = bisect_right(right, limit // x)
        count += j
        largest = max(largest, x * right[j - 1])
        total += x * prefix[j]
    return count, largest, total


def witness(line, ps, limit):
    match = re.fullmatch(r'hit n=(\d+) k=(\d+) N=(\d+) factors=(\d+(?:\*\d+)+)', line)
    require(match, f'invalid hit {line!r}')
    n, k, N = map(int, match.groups()[:3])
    qs = list(map(int, match[4].split('*')))
    require(n == len(ps) and 1 <= k <= limit and prod(ps) * k + 1 == N, line)
    require(len(qs) >= 3 and qs == sorted(set(qs)) and prod(qs) == N and
            all(prime(q) and (N - 1) % (q - 1) == 0 for q in qs), line)
    m = N - 1
    pes = []
    for p in ps:
        e = 0
        while m % p == 0:
            m //= p
            e += 1
        require(e > 0, line)
        pes.append((p, e))
    require(m == 1, line)
    # These literals come from the running binary. Compare the unreduced
    # proposition with the actual declaration, not just its Boolean result.
    guard = f'#guard_expr (type_of% ec_n{n}) =ₛ checkEC {ps} {N} {qs} {pes} = true'
    factors = ' * '.join(map(str, qs))
    axioms = '`0` axioms' if n < 10 else 'std-3'
    row = f'| {n} | {ps[-1]} | `{N}` | `{factors}` | {axioms} |'
    return guard, row


def check_run(args, output, guards):
    n, limit = map(int, args[:2]) if args else DEFAULT
    ps = PRIMES[:n]
    P = prod(ps)
    header, *hits, summary = output.splitlines()
    require(header == f'search n={n} primorial={P} k_limit={limit} N_limit={P * limit + 1} self_test=ok',
            f'wrong parameters {header}')
    count, largest, total = coverage(ps, limit)
    fields = re.fullmatch(
        r'status=(complete|incomplete) tested=(\d+) max_k=(\d+) sum_k=(\d+) '
        r'fermat_rejected=(\d+) certified_prime=(\d+) checked=(\d+) found=(\d+) unresolved=(\d+)',
        summary)
    require(fields, f'bad summary {summary}')
    tested, maximum, actual_sum, rejected, certified, checked, found, unresolved = map(
        int, fields.groups()[1:])
    require((tested, maximum, actual_sum) == (count, largest, total) and
            tested == rejected + certified + checked + unresolved and
            len(set(hits)) == len(hits) == found <= checked, f'coverage mismatch {summary}')
    if args == INCOMPLETE:
        require(fields[1] == 'incomplete' and unresolved == 1 and not hits, summary)
        return
    require(fields[1] == 'complete' and unresolved == 0, summary)
    if n == 12:
        require(not hits, f'new n=12 result requires review: {hits}')
        if limit in (10**8, 10**14):
            label = '10^8' if limit == 10**8 else '10^14 (default)'
            row = (f'| {label} | {tested:,} | {rejected:,} | {certified:,} | '
                   f'{checked:,} | {found} | {unresolved} |')
            require(row in Path('README.md').read_text().splitlines(), f'missing sweep row {row}')
    else:
        statements = [witness(line, ps, limit) for line in hits]
        if len(statements) == 1:
            guard, row = statements[0]
            require(n not in guards and row in Path('README.md').read_text().splitlines(),
                    f'duplicate witness or missing README row {row}')
            guards[n] = guard


def smoke(tests, temp, env):
    binary = temp / 'search_ec12_fast'
    compiler = os.environ.get('CXX', 'g++')
    subprocess.run([compiler, '--version'], check=True)
    subprocess.run([compiler, '-std=c++17', '-O2', '-Wall', '-Wextra', '-Werror',
                    '-fsanitize=undefined', '-fno-sanitize-recover=all', SOURCE, '-o', str(binary)],
                   check=True, timeout=240)

    invalid = [('0',), ('1',), ('13',), ('-2',), ('12x',), ('',), ('12', '0'), ('12', '-1'),
               ('12', ' 1'), ('12', '1x'), ('12', str(2**64)), (str(2**64),),
               ('12', '1', '--divisor-budget='), ('12', '1', '--divisor-budget=-1'),
               ('12', '1', 'extra'), ('12', '1', '--divisor-budget=0', 'extra')]
    usage = b'usage: search_ec12_fast [n=2..12 [positive_max_k [--divisor-budget=uint64]]]\n'
    for args in invalid:
        run = subprocess.run([binary, *args], capture_output=True, cwd=temp, timeout=10)
        require((run.returncode, run.stdout, run.stderr) == (2, b'', usage),
                f'bad input did not fail cleanly: {args}')
    print(f'{len(invalid)} invalid invocations rejected', flush=True)

    require(isinstance(tests, list), 'smoke must be an array')
    seen = set()
    guards = {}
    for test in tests:
        require(test.keys() == {'source', 'args', 'stdout', 'stderr'} and
                test['source'] == SOURCE and isinstance(test['args'], list), 'bad sweep contract')
        args = tuple(test['args'])
        require(args not in seen and (not args or len(args) == 2 or args == INCOMPLETE),
                f'duplicate or unsupported sweep {args}')
        seen.add(args)
        print(SOURCE, list(args), flush=True)
        run = subprocess.run([binary, *args], capture_output=True, cwd=temp, timeout=1200,
                             stdin=subprocess.DEVNULL)
        # Compare literal bytes on both streams including all line endings.
        require(run.returncode == (3 if args == INCOMPLETE else 0) and
                run.stdout == test['stdout'].encode() and run.stderr == test['stderr'].encode()
                and bool(run.stderr) == (args == INCOMPLETE),
                f'unexpected exit {run.returncode} or output {run.stdout[:1500]!r} {run.stderr[:500]!r}')
        print(run.stdout.decode() + run.stderr.decode(), end='', flush=True)
        check_run(args, run.stdout.decode(), guards)

    require({(), ('12', '100000000'), ('11', '30000'), INCOMPLETE, ('12', '1'),
             ('12', '41'), ('2', str(2**64 - 1))} <= seen, 'missing required sweep')
    require(guards.keys() == set(range(2, 12)), 'need one certified hit for each n=2..11')
    replay = temp / 'Replay.lean'
    replay.write_text('import EuclidCarmichael\nopen EuclidCarmichael\n' +
                      '\n'.join(guards.values()) + '\n')
    subprocess.run([*LEAN, replay.name], cwd=temp, env=env, check=True, timeout=240)
    print('All ten C++ certificates matched the compiled ec_n2..ec_n11 statements.', flush=True)


def main():
    files = integrity()
    manifest = Path('SHA256SUMS.txt').read_bytes()
    require(Path('lean-toolchain').read_text().strip() == PIN, 'wrong Lean pin')
    contract = json.loads(Path(CONTRACT).read_text(), object_pairs_hook=unique)
    require(contract.keys() == {'proofs', 'smoke'}, 'invalid contract keys')
    proofs = contract['proofs']
    require(isinstance(proofs, dict) and tuple(proofs) == MODULES and
            set(proofs) == {f for f in files if f.endswith('.lean')}, 'unexpected Lean modules')
    require({f for f in files if f.endswith(('.py', '.cpp'))} == {SOURCE, 'ci/verify.py'},
            'unexpected companion sources')
    with tempfile.TemporaryDirectory() as scratch:
        temp = Path(scratch)
        env = compile_proofs(proofs, temp)
        smoke(contract['smoke'], temp, env)
    require(integrity() == files and Path('SHA256SUMS.txt').read_bytes() == manifest,
            'checkout changed')


if __name__ == '__main__':
    main()
