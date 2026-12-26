"""Exact coordinates for the seven-region and three-region constructions.

Python 3.10+, standard library only. Each box is a tuple of (low, high)
intervals in axis order, interpreted as half-open. The first three
coordinates are x, y, z. Both generators return (integer side, boxes).
"""

from fractions import Fraction as F
from math import lcm

UNIT = (F(0), F(1))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def width(interval):
    return interval[1] - interval[0]


def change(box, axis, interval):
    return box[:axis] + (interval,) + box[axis + 1:]


def cut(box, axis, fraction):
    """Divide the current interval, including for a reused axis."""
    lo, hi = box[axis]
    mid = lo + fraction * (hi - lo)
    return change(box, axis, (lo, mid)), change(box, axis, (mid, hi))


def integral(boxes):
    side = 1
    for box in boxes:
        for lo, hi in box:
            side = lcm(side, lo.denominator, hi.denominator)

    def scale(t):
        return t.numerator * (side // t.denominator)

    return side, [tuple((scale(lo), scale(hi)) for lo, hi in box)
                  for box in boxes]


def layer(i, y, z):
    return ((F(i, 2), F(i + 1, 2)), y, z)


def anchored(outer, inner):
    """Remove an end interval from a strictly longer interval."""
    a, b = outer
    c, d = inner
    if a == c and a < d < b:
        return d, b
    if b == d and a < c < b:
        return a, c
    raise ValueError("intervals do not share the required endpoint")


def bridge(arms):
    """Q filling. Extend the intersection of footprints through both layers."""
    common = (UNIT,) + tuple((max(a[0], b[0]), min(a[1], b[1]))
                             for a, b in zip(arms[0][1:], arms[1][1:]))
    pieces = [common]
    for arm in arms:
        axis, = [i for i in (1, 2) if arm[i] != common[i]]
        pieces.append(change(arm, axis, anchored(arm[axis], common[axis])))
    return pieces


def seven_board(k):
    """Three-dimensional regions in order A, S, B, C, D, T, E."""
    z = 6 * k + 6

    def cell(i, y0, z0, y1, z1):
        return layer(i, (F(y0, 6), F(y1, 6)), (F(z0, z), F(z1, z)))

    return {
        'A': (cell(0, 0, 0, 6, 2*k), cell(1, 0, 0, 2, 6*k)),
        'S': (cell(1, 0, 6*k, 2, z),),
        'B': (cell(0, 0, 2*k, 6, 3*k), cell(1, 4, 0, 6, 3*k)),
        'C': (cell(0, 0, 3*k, 6, 4*k+2), cell(1, 4, 3*k, 6, z)),
        'D': (cell(0, 0, 4*k+4, 3, z), cell(1, 2, 0, 3, z)),
        'T': (cell(0, 0, 4*k+2, 6, 4*k+4),),
        'E': (cell(0, 3, 4*k+4, 6, z), cell(1, 3, 0, 4, z)),
    }


def capacity(k):
    return 3*k - 5 + k % 2


def parameter(d):
    require(d >= 5, "seven-region construction requires d >= 5")
    k = 9
    while capacity(k) < d:
        k += 1
    return k


def splits(d, k):
    """Return internal nodes in preorder as (region, path, left, right).

    A path is a binary word. In the finite range, coordinates may repeat
    even on a single path. Each node splits its current domain.
    """
    roots = dict(A=2*k, B=k, C=k+2, D=k+1, E=k+1)
    nodes = []
    for label, weight in roots.items():
        stack = [('', weight)]
        while stack:
            path, h = stack.pop()
            if h <= 3:
                require(h in (2, 3), "bad tree leaf")
                continue
            if d == 5 and label in ('A', 'C'):
                a = 2 if h == 5 or h >= 16 else 3
            elif label == 'E' and k == 9:
                a = 3 if h == 8 else 2
            elif label == 'D' and k % 2 == 0 and not path:
                a = (k - 1) // 2
                a -= 1 - a % 2
            elif not path and h % 2 == 0:
                a = (h - 1) // 2
                a -= 1 - a % 2
                if label == 'E' and k % 2 == 1:
                    a -= 2
            elif h % 2 == 0:
                require(label == 'D' and path == '1', "unknown even child")
                a = 3
            else:
                a = 2
            nodes.append((label, path, a, h-a))
            stack.append((path + '1', h-a))
            stack.append((path + '0', a))
    return nodes


def assign(d, k, nodes):
    """Assign additional axes, numbered starting at zero."""
    count = d - 3
    if k >= 10:
        require(len(nodes) == capacity(k) - 3, "incorrect capacity")
        deficit = len(nodes) - count
        used = {}
        for label, path, _, _ in nodes:
            if label == 'A' and path.startswith('1') and len(path) <= deficit:
                yield used['A', '0' + path[1:]]
            else:
                used[label, path] = len(used)
                yield used[label, path]
        return

    height = 1 + max(len(path) for _, path, _, _ in nodes)
    fresh = height
    seen = set()
    for j, (_, path, _, _) in enumerate(nodes):
        axis = len(path) % count
        if axis in seen and fresh < count:
            axis = fresh
            fresh += 1
        seen.add(axis)
        if d == 7 and j == 6:
            axis = 1
        yield axis


def seven(d):
    """Dimension d >= 5. The number of pieces is 6k+6."""
    k = parameter(d)
    board = seven_board(k)
    nodes = splits(d, k)
    coordinates = assign(d, k, nodes)
    whole = (UNIT,) * (d-3)
    boxes = [board[name][0] + whole for name in ('S', 'T')]
    domains = {(name, ''): whole for name in 'ABCDE'}
    for (name, path, a, b), axis in zip(nodes, coordinates, strict=True):
        domain = domains.pop((name, path))
        left, right = cut(domain, axis, F(a, a+b))
        for digit, h, sub in (('0', a, left), ('1', b, right)):
            if h in (2, 3):
                pieces = board[name] if h == 2 else bridge(board[name])
                boxes.extend(piece + sub for piece in pieces)
            else:
                domains[name, path + digit] = sub
    require(not domains, "unfinished tree")
    require(len(boxes) == 6*k + 6 <= max(60, 2*d+20), "wrong count")
    return integral(boxes)


def three_board():
    """Anchored footprint pairs in order A, B, C."""
    return {
        'A': (layer(0, UNIT, (F(0), F(5, 8))),
              layer(1, (F(2, 7), F(1)), (F(0), F(7, 8)))),
        'B': (layer(0, (F(0), F(16, 21)), (F(5, 8), F(1))),
              layer(1, (F(0), F(2, 7)), UNIT)),
        'C': (layer(0, (F(16, 21), F(1)), (F(5, 8), F(1))),
              layer(1, (F(2, 7), F(1)), (F(7, 8), F(1)))),
    }


def strip(arms, h):
    removed, retained = [], []
    for arm, other in (arms, arms[::-1]):
        axis, = [j for j in (1, 2) if width(arm[j]) < width(other[j])]
        lo, hi = arm[axis]
        amount = (hi - lo) * F(2, h)
        if lo == other[axis][0]:
            keep = (lo, hi - amount)
        else:
            require(hi == other[axis][1], "unanchored strip")
            keep = (lo + amount, hi)
        removed.append(change(arm, axis, anchored(arm[axis], keep)))
        retained.append(change(arm, axis, keep))
    return removed, retained


def three(m):
    """Odd m >= 3. This has d = 28m-5 and N = 56m = 2d+10."""
    require(m >= 3 and m % 2 == 1, "three-region construction needs odd m >= 3")
    d = 28*m - 5
    whole = (UNIT,) * (d-3)
    boxes = []
    axis = 0
    weights = {'A': 35*m, 'B': 16*m, 'C': 5*m}
    for name, arms in three_board().items():
        h = weights[name]
        domain = whole
        while h > 3:
            if (name == 'A' and h in (9, 5)) or (name == 'B' and h == 18):
                pieces, arms = strip(arms, h)
                boxes.extend(piece + domain for piece in pieces)
                h -= 2
            else:
                t = 3 if name == 'B' and h == 16 else 2
                pieces = arms if t == 2 else bridge(arms)
                emitted, domain = cut(domain, axis, F(t, h))
                axis += 1
                boxes.extend(piece + emitted for piece in pieces)
                h -= t
        require(h == 3, "bad final weight")
        boxes.extend(piece + domain for piece in bridge(arms))
    require(len(boxes) == 56*m and 3 + axis == d, "bad count or dimension")
    return integral(boxes)
