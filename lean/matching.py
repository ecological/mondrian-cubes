"""Rebuild or compare the matching certificates with a fresh audit run.

Supply a directory of q_N_M files and boxes_N.txt files from the primary
4–13 enumeration. The generator is outside the Lean proof. The certificates
are checked independently by the kernel. Only coverage of the one-axis lists is
a separate obligation. No factorization properties are trusted by the proof.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product as cross
from math import factorial, gcd, lcm, prod
from pathlib import Path
import argparse
import re

BASE = Path(__file__).resolve().parent / 'Mondrian'


def data(run, n):
    side = factorial(n)
    rows = {(side,) * n}
    for m in range(1, (2*n-4)//3 + 1):
        for line in (run / f'q_{n}_{m}').read_text().splitlines():
            row = tuple(map(int, line.split()))
            if len(row) != n or min(row) <= 0:
                raise ValueError((n, m, row))
            rows.add(row)
    return sorted((prod(row), row) for row in rows)


def triples(rows, target):
    """The product of all axis lengths is the nth power of piece volume."""
    groups = defaultdict(list)
    for i, (v, _) in enumerate(rows):
        groups[v].append(i)
    for i, (a, _) in enumerate(rows):
        if a**3 > target:
            break
        ab, r = divmod(target, a)
        if r:
            continue
        for j in range(i, len(rows)):
            b = rows[j][0]
            if b*b > ab:
                break
            c, r = divmod(ab, b)
            if not r:
                for k in groups.get(c, ()):
                    if k >= j:
                        yield (i, j, k)


def reason(side, vol, spectra):
    # Try all choices of a fixed length and retain a short certificate.
    shortage = []
    for i, j, k in permutations(range(3)):
        x, y, z = spectra[i], spectra[j], spectra[k]
        for a, count in Counter(x).items():
            cap = sum(vol % (a*b) == 0 and vol // (a*b) in z for b in set(y))
            if cap < count:
                shortage.append((len(set(y)), i, a, count, j, k))
    if shortage:
        _, i, a, _, j, k = min(shortage)
        order = ''.join('xyz'[axis] for axis in [i, j, k])
        return f'.short .{order} {a}'

    # In a saturated fiber every possible triple must occur.
    x, y, z = spectra
    candidates = sorted((i, j, vol//(i*j)) for i in set(x) for j in set(y)
                        if vol % (i*j) == 0 and vol//(i*j) in z)
    forced = {}
    axes = ['xyz', 'yxz', 'zxy']
    for m, lengths in enumerate(spectra):
        for a, count in Counter(lengths).items():
            slots = [i for i, t in enumerate(candidates) if t[m] == a]
            if len(slots) == count:
                forced.update({i: axes[m] for i in slots})
    for i, j in combinations(forced, 2):
        a, b = candidates[i], candidates[j]
        args = f'.{forced[i]} {a} .{forced[j]} {b}'
        if all(u+v > side for u, v in zip(a, b)):
            return f'.clash {args}'
        for m in range(3):
            if a[m] == b[m] and spectra[m].count(a[m]) == 1:
                return f'.repeated {args} .{axes[m]}'
    raise ValueError(f'Unrefuted product triple {spectra}')


def valuation(value, prime):
    k = 0
    while value % prime == 0:
        value //= prime
        k += 1
    return k


def group_key(pair):
    # A heuristic choice only. The Lean verifier checks every bound.
    return tuple(valuation(pair[0], p) for p in (13, 11, 7, 5, 3, 2))


def lean_list(items):
    return '[' + ', '.join(items) + ']'


def emit(n, side, volume, rows):
    target = volume**n
    rows = sorted(rows, key=group_key)
    groups = defaultdict(list)
    for i, row in enumerate(rows):
        key = group_key(row)
        for k in (0, 3, 4, 5, 6):
            groups[key[:k]].append(i)

    children = defaultdict(list)
    for key in sorted(groups):
        if key:
            children[key[:-1] if len(key) > 3 else ()].append(key)
    bounds = {}
    for key, members in groups.items():
        values = [rows[i][0] for i in members]
        bounds[key] = (gcd(*values), lcm(*values))

    def expand(t):
        for a, b, c in cross(*(children[k] for k in t)):
            if a > b or b > c:
                continue
            x, y, z = bounds[a], bounds[b], bounds[c]
            if target % (x[0]*y[0]*z[0]) or (x[1]*y[1]*z[1]) % target:
                continue
            yield a, b, c

    def output(t):
        for s in expand(t):
            for w in expand(s):
                for x, y, z in cross(*(groups[k] for k in w)):
                    if x <= y <= z:
                        yield x, y, z

    start = [v for t in expand(((), (), ())) for v in expand(t)]
    results = {t: list(output(t)) for t in start}

    def size(t):
        return prod(len(children[k]) for k in t)

    def cost(t):
        return size(t) + sum(map(size, expand(t))) + 4*len(results[t])

    pages = []
    for t in start:
        if not pages or sum(map(cost, pages[-1])) + cost(t) > 1100:
            pages.append([])
        pages[-1].append(t)

    lines = []
    out = lines.append
    out('import Mondrian.ProductCheck')
    out('open Mondrian.Terminal.Join')
    out(f'namespace Mondrian.Terminal.Products{n}')
    out('set_option maxRecDepth 64000')
    out('set_option maxHeartbeats 100000000')
    out(f'def D : Nat := {side}')
    out(f'def V : Nat := {volume}')
    out(f'def T : Nat := {target}')
    for i, (_, row) in enumerate(rows):
        out(f'def a{i} : Entry := ⟨{i}, {list(row)}⟩')
    names = {}
    for k in (6, 5, 4, 3):
        level = sorted(key for key in groups if len(key) == k)
        for i, key in enumerate(level):
            names[key] = f'b{k}_{i}'
            if k == 6:
                items = lean_list(f'a{j}' for j in groups[key])
            else:
                items = lean_list(names[v] for v in children[key])
            cls = ('One', 'Two', 'Three', 'Four')[6-k]
            low, high = bounds[key]
            members = groups[key]
            out(f'def {names[key]} : {cls} := ⟨{members[0]}, {members[-1]}, '
                f'{low}, {high}, {items}⟩')

    out('def roots : List Four := ' + lean_list(names[v] for v in children[()]))
    out('theorem validates : roots.all Inspect.valid = true := by decide +kernel')
    for i, page in enumerate(pages):
        items = lean_list('(' + ', '.join(names[u] for u in t) + ')' for t in page)
        out(f'def p{i} : List (Triple Three) := ' + items)
    page_names = lean_list(f'p{i}' for i in range(len(pages)))
    out('def pages : List (List (Triple Three)) := ' + page_names)
    out('theorem covers : start T roots = pages.flatten := by rfl')
    stats = Counter()
    for i, page in enumerate(pages):
        hints = [reason(side, volume, tuple(rows[j][1] for j in w))
                 for t in page for w in results[t]]
        stats.update(h.split()[0] for h in hints)
        out(f'def hints{i} : List Reason := ' + lean_list(hints))
        out(f'theorem pass{i} : batch T V D p{i} hints{i} = true := by decide +kernel')
    out('theorem passes : Passed T V D pages := by')
    for i in range(len(pages)):
        out(f'  refine Passed.cons pass{i} ?_')
    out('  exact Passed.nil')
    out(f'end Mondrian.Terminal.Products{n}')
    return '\n'.join(lines) + '\n', stats


def modules(n, code):
    """Serialize the largest order in stages to bound peak build memory."""
    name = f'Products{n}'
    if n != 13:
        yield name, code
        return

    head, tail = code.split('\ndef hints0 :', 1)
    checks, finish = ('def hints0 :' + tail).split('theorem passes :', 1)
    suffix = f'end Mondrian.Terminal.{name}\n'
    scope = '\n'.join(head.splitlines()[1:5]) + '\n'
    previous = name + 'Data'
    yield previous, head + '\n' + suffix
    current = ''
    k = 0
    for line in checks.splitlines(keepends=True):
        if line.startswith('def ') and current and len(line) + len(current) > 46000:
            part = name + f'Part{k}'
            yield part, f'import Mondrian.{previous}\n' + scope + current + suffix
            previous = part
            current = ''
            k += 1
        current += line
    yield name, f'import Mondrian.{previous}\n' + scope + current + 'theorem passes :' + finish


def main(run, write):
    tables = (BASE / 'Terminal.lean').read_text(encoding='utf-8')
    for n in range(4, 14):
        side = factorial(n)
        vol = side**3 // n
        rows = data(run, n)
        expected, stats = emit(n, side, vol, rows)
        count = sum(1 for _ in triples(rows, vol**n))
        if sum(stats.values()) != count:
            raise ValueError(f'Unexpected number of triples for order {n}')
        print(n, 'axis lists', len(rows), 'triples', count, dict(stats))
        for name, text in modules(n, expected):
            path = BASE / f'{name}.lean'
            if write:
                path.write_text(text, encoding='utf-8')
            if path.read_text(encoding='utf-8') != text:
                raise ValueError(f'Mismatch in {path.name}')
        actual = tuple(map(int, (run / f'boxes_{n}.txt').read_text().split()))
        specified = ()
        if n in (9, 10, 12):
            raw = tables.split(f'def table{n} : List Shape := [')[1].split(']')[0]
            specified = tuple(map(int, re.findall(r'\d+', raw)))
        if actual != specified:
            raise ValueError(f'Mismatch in boxes_{n}.txt')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('run', type=Path)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    main(args.run, args.write)
