"""Direct integer verification of generated Mondrian cubes. Run --help for options."""

import argparse
import csv
from fractions import Fraction
from itertools import combinations
from math import prod

from constructions import parameter, seven, three, seven_board, three_board, bridge


def check(ok, message):
    if not ok:
        raise ValueError(message)


def volume(box):
    return prod(b-a for a, b in box)


def hull(boxes):
    return tuple((min(a for a, _ in col), max(b for _, b in col)) for col in zip(*boxes))


def separated(x, y):
    return any(b <= c or d <= a for (a, b), (c, d) in zip(x, y))


def subsets(boxes, start, stop):
    for r in range(start, stop+1):
        yield from combinations(boxes, r)


def rectangular(boxes):
    # This equivalence is only used on collections with disjoint interiors.
    return sum(map(volume, boxes)) == volume(hull(boxes))


def verify_board(board, weights):
    """Check the initial 3D board independently, before adding dimensions."""
    boxes = [b for region in board.values() for b in region]
    check(all(0 <= a < b <= 1 for box in boxes for a, b in box), "board containment")
    check(all(separated(x, y) for x, y in combinations(boxes, 2)), "board overlap")
    check(sum(map(volume, boxes)) == 1, "board coverage")
    for name, group in board.items():
        w = Fraction(weights[name], sum(weights.values()))
        check(all(volume(x) == w/len(group) for x in group), "bad board weight")
        if len(group) > 1:
            check(not rectangular(group), "rectangular pair on board")
            if len(board) == 7 or name == 'C':
                q = bridge(group)
                check(all(volume(x) == w/3 for x in q), "bad bridge volume")
                check(all(separated(x, y) for x, y in combinations(q, 2)), "Q overlap")
                check(all(not rectangular(xs) for xs in subsets(q, 2, 3)),
                      "rectangular group within Q")
    count = 0
    for regions in subsets(list(board.values()), 2, len(board)-1):
        check(not rectangular([b for g in regions for b in g]), "rectangular board group")
        count += 1
    return count


def signatures(boxes, side):
    """Encode each tile's position at every interior cut.

    Each cut has two bits. One says the tile is entirely on the low
    side, the other entirely on the high side. A straddling tile
    has neither bit. Cuts at every tile endpoint suffice.
    """
    data = [0] * len(boxes)
    rev = [0] * len(boxes)
    offset = 0
    for axis, col in enumerate(zip(*boxes)):
        cuts = sorted({v for edge in col for v in edge if v not in (0, side)})
        check(cuts, f"inactive direction {axis}")
        # Use adjacent low/high bits for each cut in increasing order.
        lows = [0]
        for j in range(len(cuts)):
            lows.append(lows[-1] | (1 << (offset + 2*j)))
        index = {cut: i for i, cut in enumerate(cuts)}
        for i, (a, b) in enumerate(col):
            # High side of each cut at or below a, low side at or above b.
            high = 0 if a == 0 else lows[index[a]+1]
            low = 0 if b == side else lows[-1] ^ lows[index[b]]
            data[i] |= low | (high << 1)
            rev[i] |= high | (low << 1)
        offset += 2*len(cuts)
    return list(zip(data, rev))


def pair_closures(codes):
    """Test interior disjointness and every pair's rectangular closure.

    AND on position masks gives exactly the mask of the bounding box.
    For a tile with swapped mask r and a hull with mask H, H & r
    is nonzero exactly when a coordinate separates their interiors.

    A rectangular union containing two tiles must contain their hull,
    hence every tile meeting its interior in positive volume. Repeat
    until the hull fills the cube or stops growing. A stopped proper
    hull is itself tiled by whole tiles, by coverage. Successful hulls
    are memoized, including those encountered before the final scan.
    """
    for i, (left, _) in enumerate(codes):
        for j in range(i):
            if not (left & codes[j][1]):
                raise ValueError(f"overlap of tiles {j}, {i}")
    proved = {0}   # Only the entire cube has no one-sided cut constraint.
    for i, (left, _) in enumerate(codes):
        for j in range(i):
            mask = left & codes[j][0]
            path = []
            while mask not in proved:
                path.append(mask)
                for row, reverse in codes:
                    if not mask & reverse:
                        mask &= row
                        if not mask:
                            break
                if mask == path[-1]:
                    raise ValueError(f"proper rectangular group from tiles {j}, {i}")
            proved.update(path)


def verify(side, boxes, d, n):
    """Verify the output using only its coordinates and claimed parameters."""
    check(type(side) is int and side > 0 and d >= 1 and len(boxes) == n >= 2, "header")
    seen = set()
    for i, box in enumerate(boxes):
        check(len(box) == d, f"bad dimension at {i}")
        check(all(type(a) is type(b) is int and 0 <= a < b <= side for a, b in box),
              f"containment or integrality at {i}")
        short = tuple(sorted(b-a for a, b in box if b-a < side))
        check(n * prod(short) == side ** len(short), f"wrong volume at {i}")
        check(short not in seen, f"duplicate shape at {i}")
        seen.add(short)
    # These exact volume identities and disjointness imply full coverage.
    pair_closures(signatures(boxes, side))


def controls():
    """Compare the bit test against direct subset checks on small partitions."""
    pinwheel = [((0, 2), (2, 3)), ((2, 3), (1, 3)), ((1, 3), (0, 1)),
                ((0, 1), (0, 2)), ((1, 2), (1, 2))]
    for mask in range(16):
        # Independently subdivide any subset of the four long rectangles.
        partition = []
        for i, box in enumerate(pinwheel):
            if mask & (1 << i):
                partition.extend(((x, x+1), (y, y+1))
                                 for x in range(*box[0]) for y in range(*box[1]))
            else:
                partition.append(box)
        reducible = any(rectangular(group) for group in subsets(partition, 2, len(partition)-1))
        check(reducible == (mask != 0), "bad self-test model")
        try:
            pair_closures(signatures(partition, 3))
        except ValueError as exc:
            check(reducible and "proper rectangular group" in str(exc), "false failure")
        else:
            check(not reducible, "missed rectangular group")
    try:
        pair_closures(signatures(pinwheel + [pinwheel[0]], 3))
    except ValueError as exc:
        check("overlap" in str(exc), "wrong overlap diagnosis")
    else:
        raise ValueError("missed duplicate tile")
    print("controls OK  16 pinwheel variants and one overlap")


def board_check(k):
    weights = dict(A=2*k, S=1, B=k, C=k+2, D=k+1, T=1, E=k+1)
    check(verify_board(seven_board(k), weights) == 119, "board group count")


def output(filename, boxes):
    d = len(boxes[0])
    with open(filename, "w", newline="", encoding="ascii") as out:
        writer = csv.writer(out)
        writer.writerow(['id'] + [f'x{a}' for a in range(1, d+1)] +
                        [f'w{a}' for a in range(1, d+1)])
        for i, box in enumerate(boxes, start=1):
            writer.writerow([i] + [a for a, b in box] + [b-a for a, b in box])


def run(d=None, m=None, csv_path=None):
    if m is None:
        tag, parameter_value = 'seven', parameter(d)
        board_check(parameter_value)
        n = 6 * parameter_value + 6
        side, boxes = seven(d)
    else:
        tag, parameter_value = 'three', m
        check(verify_board(three_board(), dict(A=35*m, B=16*m, C=5*m)) == 3,
              "three-region group count")
        d, n = 28*m - 5, 56*m
        side, boxes = three(m)
    verify(side, boxes, d, n)
    print(tag, parameter_value, d, n, n-2*d, n*(n-1)//2, side, "OK")
    if csv_path:
        output(csv_path, boxes)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument('--dimension', type=int, metavar='D',
                      help='one seven-region example, D >= 5')
    mode.add_argument('--turn', type=int, metavar='M',
                      help='one three-region example, odd M >= 3')
    mode.add_argument('--extended', action='store_true',
                      help='finite cases plus a selection of larger examples in both families')
    cli.add_argument('--csv', metavar='FILE', help='export the specified single example')
    opt = cli.parse_args()
    print("family parameter d N excess pairs side status")
    if opt.dimension is not None or opt.turn is not None:
        run(opt.dimension, opt.turn, opt.csv)
        return
    if opt.csv:
        cli.error('--csv requires --dimension or --turn')
    controls()
    for d in range(5, 24):
        run(d)
    print("finite cases OK  19 dimensions from 5 to 23")
    if opt.extended:
        for d in [*range(24, 126), *range(186, 192), *range(294, 300), 404, 511]:
            run(d)
        for m in (3, 5, 7, 9, 11, 15, 21):
            run(m=m)
        print("larger cases OK  116 seven-region and 7 three-region examples")


if __name__ == '__main__':
    main()
