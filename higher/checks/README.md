# Integer checks for the higher-dimensional constructions

Use Python 3.10 or newer. Both files use only the standard library. Start in this directory. No input data is needed.

```sh
python3 -B verify.py
python3 -B verify.py --extended
python3 -B verify.py --dimension 7 --csv seven7.csv
python3 -B verify.py --turn 3 --csv three79.csv
```

The default run checks all 19 dimensions from 5 through 23 of the seven-region construction. This includes the exceptional trees at 5 and the exceptional coordinate assignment at 7. The extended run adds 116 examples of that construction in larger dimensions and 7 examples of the three-region construction. The checks of the larger cases illustrate the two general constructions. Their proofs for unbounded dimensions are mathematical arguments in the paper.

The extended output is recorded in `verify.log`. To compare a new run on a system with a POSIX shell, use

```sh
python3 -B verify.py --extended > rerun.log
diff -u verify.log rerun.log
```

Each data row reports the family, its parameter (k for seven regions or m for three), dimension d, tile count N, excess N − 2d, number of unordered pairs checked, integer side and result. Optional CSV files list one-based IDs, lower coordinates in axis order, then side lengths in the same order. To check a single new case use `--dimension D` for D ≥ 5, or `--turn M` for odd M ≥ 3. With the latter option the dimension is 28M − 5.

## Generation

`constructions.py` builds the footprints with rational arithmetic, subdivides them, then takes the least common multiple of the denominators of every endpoint and scales to one integer cube. The seven-region trees use preorder A, B, C, D, E. Each path descends from its root through the indicated children, with child 0 occupying the lower part of the split. Reused coordinates are subdivided within their current intervals. In the large range the matched nodes in A are the first nodes of the two child chains, paired by depth. In the three-region construction each peel has its own axis, while each strip removal changes the board footprints and leaves all extra coordinates unchanged.

## Verification

`verify.py` checks the initial board separately. It tests all 119 proper groups of two or more regions of the seven-region board and all three such groups of the three-region board. For each group the disjoint pieces form a box exactly when the sum of their volumes equals the volume of their bounding box.

The final checker `verify(side, boxes, d, n)` uses only the integer output and claimed parameters. It tests positive integer lengths, containment, activity of every coordinate, equal volumes summing to the cube volume, distinct sorted length lists, disjoint interiors, and irreducibility. Omitting lengths equal to the host side in the shape test loses no information because the dimension is fixed.

Every distinct internal endpoint on each axis defines two half-spaces. A mask records which of these contain an entire tile. Intersecting the masks of several tiles gives the mask of their smallest enclosing box. Two such boxes have disjoint interiors precisely when they lie on opposite sides of at least one cut. Together with the volume count this certifies coverage.

For each starting pair, repeatedly enlarge its enclosing box by including any tile meeting its interior in positive volume. Every rectangular union of whole tiles containing the pair must include each such tile. If the box stops growing, coverage shows that it is tiled by whole tiles. The check succeeds exactly when every pair reaches the cube. The code remembers previously successful masks. The default and extended runs compare this method with direct subset checks on 16 small test partitions and include a deliberate overlap.

## Second finite check

Run `python3 -B direct.py` with assertions enabled. This takes the same integer coordinates from the generator and uses ordinary endpoint comparisons to test disjointness and grow each starting pair, one forced box at a time. Its output columns give the word `direct`, dimension, tile count, number of cached bounding boxes and integer side. The cache size can depend on tile order.
