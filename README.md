# Perfect Mondrian dissections of the cube

**Minimality and classification**  
Randal S. Pope · Preprint of 23 December 2026

[Read the paper](https://zenodo.org/records/25577034/files/Mondrian_Cubes.pdf) · [DOI 10.5281/zenodo.25577034](https://doi.org/10.5281/zenodo.25577034) · [Lean proofs](lean/README.md) · [Archived software and data](https://zenodo.org/records/25577034/files/Mondrian_Cubes_Source.zip)

**Higher dimensions** · [The asymptotic minimum for irreducible perfect Mondrian dissections](higher/paper/Mondrian_Dimensions.pdf) · [DOI 10.5281/zenodo.25658146](https://doi.org/10.5281/zenodo.25658146) · [Source and checks](higher/README.md). This separate preprint proves $I(d)=2d+O(1)$ when every axis is active. The Lean development covers the three-dimensional result.

![Exploded view of the 14-piece cube of side 2520](paper/fig01.png)

Dissect an integer cube into at least two axis-parallel boxes with equal volume and integer lengths. No two may have the same three lengths in any order. Spans between opposite faces are allowed.

The computer-assisted minimum is **14**. Up to uniform scale, permutations of axes and reflections, there are two minimum layouts. The second minimum layout has twice the primitive side of the first. At 15 pieces, eight inequivalent layouts exist.

| Pieces | Complete cut | Primitive cube sides |
| --- | --- | --- |
| 14 | No | 2520, 5040 |
| 15 | No | 360, 540 |
| 15 | Yes | 1080, 1260, 2520, 12600, 25200, 75600 |

A layout can be scaled to any positive integer multiple of its primitive side. When all spans are forbidden, the exact minimum remains open here. The 51-piece construction is reducible. A separate computation rules out 16 distinct volume-720 pieces in a 24 × 24 × 20 host.

## What Lean verifies

[Minimum.lean](lean/Minimum.lean) proves **the minimum is 14**. The lower bound is stronger than the cube problem. It holds in any positive integer rectangular host, even when only identical ordered triples of dimensions are forbidden. A perfect 14-piece cube of side 2520 supplies the upper bound.

The [Lean 4 proof](lean/README.md) checks the mathematical reduction and exhausts orders 4 through 13. The order 11, 12 and 13 projection sweeps use Lean's `native_decide`, so the full result trusts compiled Lean evaluation. The kernel alone verifies a lower bound of 11, the enumeration and certificate logic, and all product and matching checks through order 13.

Lean also verifies all 11 published layouts, distinguishes the two order-14 examples and the eight order-15 examples within their respective families, and proves irreducibility for the four uncut examples at these orders. The classification claims at 14 and 15 still rely on the original computation.

With the pinned Lean 4.31.0 toolchain, Lake, Bash and Python 3.10 or newer, run the following from the repository root on 64-bit Linux. The [proof guide](lean/README.md) explains the two axiom audits and the scope of kernel replay.

```sh
bash lean/check.sh --replay
```

## Check the examples

Run these from the extracted directory with Python 3.10 or newer. The quick checks need only the standard library. Keep assertions enabled throughout.

```sh
python3 verify.py
python3 reference/lift.py
python3 pegg/check.py
```

The first command checks every layout with exact integers, including all nontrivial proper groups in each uncut 14- and 15-piece cube. It checks the minimum rectangular host volume at order 14 and the five-color certificates for both minima and invokes fullcuts.py to construct and compare the six cut layouts. The second reconstructs the 51-piece example from fractions. The third answers the separate fixed packing question.

The coordinate files in reference/ have columns id, x, y, z, dx, dy, dz. Each row gives a lower corner and three positive lengths. The class files give the four uncut layouts. The cut files name the seed and axis of compression. The file cube140.csv is a copy of class_14_1.csv used by the lift. The file cube51.csv gives the result of that lift.

## Reproduce the exhaustive lower bound

Use a 64-bit Linux system with Bash, GNU C++17 supporting signed 128-bit integers, Python 3.10 or newer and standard shell utilities. For the second implementation, install the GMP development headers and libraries for C++ and use extended-precision long double. For example, the Debian packages are g++, python3 and libgmp-dev. Run one of the following.

```sh
bash run.sh
bash run.sh --both
```

Both commands build fresh outputs in a new run directory. The second includes the first. Keep that directory to inspect the generated q files, shape sets, log files and layouts. A failed assertion or comparison stops the run. Successful runs end with “Primary checks passed” or “Both implementations passed”.

* Sections 2–4 of the preprint justify the finite search at all integer scales. Orders 2 and 3 are excluded analytically. The minimum/ programs generate the necessary projected length lists at orders 4 through 15, match three lists to sets of distinct ordered shapes, and exhaust placements. The search covers every solution with no complete cut. Section 5 deals with complete cuts separately.
* The primary run checks the reference logs, ignoring axis timing, and compares every canonical coordinate file. The 16 raw completions at each of orders 14 and 15 depend on the ordering convention. The corresponding two uncut classes at each order are the counts modulo symmetry.
* The extended run checks the number of graphs by a counting recurrence and regenerates the projected lists by ending levels using GMP. It recomputes the shape sets with binary constraints and the layouts with three sweeps and overlap masks. See reaxis/README.md and repack/README.md. The checks share mathematical lemmas. Agreement cross-checks the computation. The exhaustive computation has not been formalized in Lean or independently peer reviewed.
* As an optional stress test, run `bash relaxed/run.sh`. This removes the reversal reduction and the small transition filter through order 14. It tests 2,145 candidate shape sets at order 14 in place of 12, leaving the same two classes. It uses the primary matching and placement code.

To verify archive contents on Linux before running, use `sha256sum -c SHA256SUMS`. The manifest covers the source, illustrations, reference data and documentation. Fresh outputs are separate.

## Build the paper

With a standard TeX Live installation including Latin Modern, the AMS packages, booktabs, fancyhdr, microtype and hyperref, run the following commands.

```sh
cd paper
python3 table.py
pdflatex -halt-on-error Mondrian_Cubes.tex
pdflatex -halt-on-error Mondrian_Cubes.tex
```

The table generator uses the reference CSVs. The three PNG illustrations are included. See the preprint for the historical context, related constructions, exact claims and limitations.

## Attribution

Randal S. Pope, *Perfect Mondrian dissections of the cube: minimality and classification*, preprint and computational supplement, 23 December 2026.

The author directed this investigation. OpenAI ChatGPT and Codex assisted substantially with constructions, mathematical arguments, software, computational checks, literature review and writing. This includes both implementations and the subsequent Lean development.

## Archive and license

The [version 1.0 deposit](https://zenodo.org/records/25577034) is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The [original repository revision](https://github.com/ecological/mondrian-cubes/tree/f5afb9352f4c6b86e4cb589aa3ce9f0389681649) accompanies that deposit. The Lean project was added later on GitHub. The root checksum manifest covers the current repository files.
