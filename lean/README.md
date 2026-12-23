# Lean proofs for perfect Mondrian cubes

Companion to Randal S. Pope, [*Perfect Mondrian dissections of the cube, minimality and classification*](https://doi.org/10.5281/zenodo.25577034). This is a later proof development. The [archived computation](https://github.com/ecological/mondrian-cubes/tree/f5afb9352f4c6b86e4cb589aa3ce9f0389681649) remains the source for the exhaustive enumeration.

**Status.** Lean proves the existence of two inequivalent 14-piece layouts and eight inequivalent 15-piece layouts. It also proves irreducibility for the four uncut layouts at these two orders. Exhaustiveness at those orders and the exclusion of all smaller solutions still rely on the external computation.

## Run the checks

Use Lean 4.31.0 and Lake. The toolchain is pinned in `lean-toolchain`. No Mathlib checkout or external Lean packages are required. From this directory run

```sh
bash check.sh
```

The script compares all eleven tables with the original CSV files using Python 3.10 or newer, builds the proof library and runs the axiom audit. To replay the compiled declarations with Lean's kernel, run `bash check.sh --replay`. The replay is another check with the same kernel.

For a Lean-only build, use `lake build` followed by `lake env lean Audit.lean`. The coordinates in [Data.lean](Mondrian/Data.lean) are literal natural numbers. Python is only needed to compare those definitions with the archived CSVs. Calling `python3 data.py --write` regenerates the data module.

## What the proofs establish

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

## The remaining proof obligation

The main declarations in [Reduction.lean](Mondrian/Reduction.lean) have these types, within namespace `Mondrian`.

```lean
def UncutExclusion : Prop :=
  ∀ (r : Box) (bs : List Box), Layout r bs → Uncut r bs →
    4 ≤ bs.length → bs.length ≤ 13 → False

theorem minimum_of_exclusion (exclude : UncutExclusion) : Minimum 14
```

The argument `exclude` is required. The project proves the implication and leaves its premise open. The auxiliary problem allows a rectangular host and forbids repeated ordered triples. It is weaker than the ordinary cube condition. The split and descent lemmas show why this weaker problem is sufficient.

To close the gap using the preprint, a formal development must justify the normalized factorial grid, the complete generation of projected length lists, the certified bounds on those lists, all shape matches and all placements for orders 4 through 13. A different proof of the displayed exclusion would work too. The stronger classification requires more work at 14 and 15. The formalization makes no claim about the separate Pegg packing test.

## Trust and scope

Finite certificates use kernel reduction. [Audit.lean](Audit.lean) rejects project axioms and scans theorem dependencies, including private and generated declarations. The allowed axioms are the standard `propext`, `Classical.choice` and `Quot.sound`. The formal proofs do not accept a precomputed search result as an axiom. The software and proofs were developed with substantial OpenAI ChatGPT and Codex assistance. The formal statements and their correspondence to the paper remain open to review.
