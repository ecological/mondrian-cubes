# A Lean proof of the minimum for perfect Mondrian cubes

[Minimum.lean](Minimum.lean) proves **the minimum is 14**. The lower bound also holds in any positive integer rectangular host when two boxes may differ by a permutation of their lengths and only repeated *ordered* triples are forbidden. A perfect cube requires the stronger condition that all triples differ even after permutations. The upper bound uses an explicit perfect dissection of the cube of side 2520.

```lean
theorem uncut_exclusion : UncutExclusion
theorem Layout.fourteen_le {r : Box} {bs : List Box} (h : Layout r bs) :
    14 ≤ bs.length
theorem minimum_fourteen : Minimum 14
```

**Trust boundary.** The final theorem has no search hypothesis. Three exhaustive projection sweeps, for orders 11, 12 and 13, use Lean's `native_decide`. These steps trust the Lean compiler and runtime. The kernel checks the proof of the enumeration algorithm, the exact integer verifier, the projection sweeps through order 10, all the product and matching checks through 13, and the geometric arguments. The kernel-only lower bound is **11**. The full result is a computer-assisted Lean proof.

This project accompanies Randal S. Pope, [*Perfect Mondrian dissections of the cube, minimality and classification*](https://doi.org/10.5281/zenodo.25577034). The [original computational supplement](https://github.com/ecological/mondrian-cubes/tree/f5afb9352f4c6b86e4cb589aa3ce9f0389681649) is archived separately. The Lean results establish minimality and verify the given examples. Exhaustive classification at 14 and 15 remains outside this proof.

## Run the checks

Use Lean 4.31.0 with Lake, Bash and Python 3.10 or newer. The toolchain is pinned in `lean-toolchain`. No Mathlib, network access after installation or external search program is required. Run from the Lean project directory on 64-bit Linux.

```sh
bash check.sh --replay
```

Allow several minutes for a clean build and several more for replay. The script uses one Lean worker by default to limit peak memory. It compares the 11 coordinate tables with the reference CSVs, builds the kernel-only library, checks its axioms, evaluates the three larger sweeps and checks the final theorem and its dependencies. Omit `--replay` to skip the additional kernel replay.

| Entry point | What it checks |
| --- | --- |
| `lake build Mondrian` followed by `lake env lean Audit.lean` | The standard-axiom library, including `Layout.kernel_lower_bound` |
| `bash native.sh` after building the library | Compiles and evaluates the remaining sweeps and builds `Minimum.olean` |
| `lake env lean AuditMinimum.lean` after that step | Checks the final statements and the exact list of compiler-backed dependencies |
| `lake env leanchecker -v Mondrian Minimum` with `LEAN_NUM_THREADS=1` | Replays the declarations in the same kernel. The three native checks remain trusted during replay. |

To use the full theorem in another Lean file in this project, run the script first and write `import Minimum`. The theorem is `Mondrian.minimum_fourteen`. The definition of `Minimum` in [Reduction.lean](Mondrian/Reduction.lean) combines existence at order 14 with a universal lower bound.

## How the lower bound works

1. **Reduce to an uncut layout.** A full planar cut gives a smaller nontrivial layout unless both sides are single boxes, in which case their shapes agree. Descent and a corner count leave an uncut rectangular host of order 4 through 13 for any hypothetical counterexample. See [Reduction.lean](Mondrian/Reduction.lean).
2. **Bound the denominators.** A weighted interval identity on each axis yields divisibility constraints. Testing divisors whose divisors form a chain gives an elementary factorial bound. For order `n` and `D = n!`, each endpoint lies on the normalized grid of side `D`. Each box width `w` divides `D²` and satisfies `D/n < w ≤ D`. The normalized box volume is `D³/n`. See [Balance.lean](Mondrian/Balance.lean), [Divisors.lean](Mondrian/Divisors.lean), [Grid.lean](Mondrian/Grid.lean) and [Normalize.lean](Mondrian/Normalize.lean).
3. **Enumerate every projection.** Each box is an edge from its first to its last level. At a level the sweep chooses how many active intervals from each starting point end there, then how many new intervals begin. It keeps multiplicities. One-to-one transitions force a repeated shape. A one-to-many transition with two to four equal-length boxes would itself give a forbidden small layout. The sweep follows both orientations. See [Graph.lean](Mondrian/Graph.lean), [Four.lean](Mondrian/Four.lean), [Transition.lean](Mondrian/Transition.lean) and [Sweep.lean](Mondrian/Sweep.lean).
4. **Check each suggested set of coordinates.** A proposal uses scale `S = 10^15`. For each edge of proposed length `w`, use the weight `floor(S²/w)`. Let `G` be the sum of the absolute imbalances at internal vertices. A cut through the coordinate errors bounds every normalized edge error by `(G+n)/S`. Integer arithmetic checks the bound before using a rounded width. A bad hint can fail the verification. No accuracy or convergence assumption about Newton iteration is used. See [Proposal.lean](Mondrian/Proposal.lean), [Certify.lean](Mondrian/Certify.lean) and [Newton.lean](Mondrian/Newton.lean).
5. **Exclude all three-axis matches.** For three projected lists the product of all lengths must equal `(D³/n)^n`. Common divisors and common multiples let the checker skip whole groups, with a proof of why those skips are sound. For each fixed width, distinct boxes need distinct pairs of other lengths. A lack of pairs rejects 19,670 of the 19,675 product-compatible triples. The remaining five force either an overlap (three cases) or a repeated length beyond its available multiplicity (two cases). No position search is needed. See [ProductSound.lean](Mondrian/ProductSound.lean), [MatchingCheck.lean](Mondrian/MatchingCheck.lean) and [ProductResults.lean](Mondrian/ProductResults.lean).
6. **Connect the checks.** [Exclusion.lean](Mondrian/Exclusion.lean) proves how the successful sweeps imply the full exclusion. [KernelBound.lean](Mondrian/KernelBound.lean) applies the kernel-checked sweeps. [Minimum.lean](Minimum.lean) supplies the remaining sweeps and uses the explicit 14-piece witness.

### Size of the finite check

The counts below describe the data and traversal, including the all-span graph for each order. The proof requires coverage and successful rejection. It does not use the numerical counts as assumptions.

| Pieces | Projection graphs | Axis lists | Product-compatible triples |
| ---: | ---: | ---: | ---: |
| 4 | 1 | 1 | 0 |
| 5 | 3 | 2 | 0 |
| 6 | 10 | 3 | 0 |
| 7 | 42 | 9 | 0 |
| 8 | 186 | 19 | 0 |
| 9 | 901 | 48 | 3 |
| 10 | 4,812 | 116 | 66 |
| 11 | 27,888 | 286 | 127 |
| 12 | 174,665 | 753 | 4,689 |
| 13 | 1,174,975 | 1,882 | 14,790 |

## Witnesses and other results

| Result | Where to read it |
| --- | --- |
| Integer grid, containment, separation and cell ownership | [Basic.lean](Mondrian/Basic.lean) |
| Counting disjoint unit cells gives full, unique coverage | [Cover.lean](Mondrian/Cover.lean) |
| Equal volume, all six permutations of dimensions, cuts | [Perfect.lean](Mondrian/Perfect.lean) |
| All 11 witnesses, including the 51-piece cube without spans | [Certificates.lean](Mondrian/Certificates.lean) |
| A proper rectangular group is impossible in both 14-piece and both uncut 15-piece witnesses | [Irreducible.lean](Mondrian/Irreducible.lean) |
| Primitive sides and pairwise distinctions within each family | [Primitive.lean](Mondrian/Primitive.lean) |
| Positive integer dilations and sufficient conditions on the cube side | [Scale.lean](Mondrian/Scale.lean) and [Sides.lean](Mondrian/Sides.lean) |
| No-span tilings need at least eight boxes | [Corners.lean](Mondrian/Corners.lean) |
| Rectangular hosts, the two-piece obstruction and splitting at a complete cut | [Host.lean](Mondrian/Host.lean), [Two.lean](Mondrian/Two.lean) and [HostSplit.lean](Mondrian/HostSplit.lean) |
| Every nontrivial perfect cube contains an uncut auxiliary layout of at least four pieces | [HostCorners.lean](Mondrian/HostCorners.lean) and [Reduction.lean](Mondrian/Reduction.lean) |

The formal model assigns each unit cell to a half-open integer box. The lower corner is included and the upper corner is excluded on each axis. For integer endpoints this records the entire tiling apart from the convention for shared boundaries. The coverage proof counts the cells symbolically. It does not loop over the volume of the cube.

For irreducibility, start with two pieces. Every rectangular union containing them must also contain all pieces that meet their bounding box in a cell. Enlarge the bounding box as such pieces are found. Three passes force the full layout for every starting pair in the four examples. The proof checks all 392 pairs and proves why the procedure suffices.

The primitive side is certified by the gcd of the side and all piece lengths. The two 14-piece examples have primitive sides 2520 and 5040. The eight 15-piece examples have primitive sides 360, 540, 1080, 1260, 2520, 12600, 25200 and 75600. Within each family even the sets of normalized lengths differ for every pair. Permuting or reflecting the axes and scaling cannot change such a set.

## Reproducing optional inputs

All Lean inputs are included in the source tree. The following tools can regenerate the data in a disposable copy.

- `python3 data.py --write` imports the 11 CSV coordinate lists into [Data.lean](Mondrian/Data.lean).
- `python3 matching.py /path/to/run` compares the product certificates and the three terminal shape tables with a run of the published `minimum/axes.cpp` and `minimum/combine.py` for orders 4 through 13. Add `--write` to regenerate the product modules.
- `lake env python3 kernel_hints.py 4 5 6 7 8 9 10` regenerates the explicit suggestions after building the library. The kernel checks the actual enumeration and the suggestions. [KernelBatches.lean](Mondrian/KernelBatches.lean) proves that the batches cover the full sweep.

[Audit.lean](Audit.lean) rejects project axioms in the kernel-only library and allows only `propext`, `Classical.choice` and `Quot.sound` as theorem dependencies. [AuditMinimum.lean](AuditMinimum.lean) checks the final statements against their expanded types and identifies the three compiler-generated axioms. Running the external enumeration is optional. The formal proofs contain no `sorry` or user-declared axioms.

The software and proofs were developed with substantial OpenAI ChatGPT and Codex assistance. The formal statements and their correspondence to the paper remain open to review.
