# The asymptotic minimum for irreducible perfect Mondrian dissections

Randal S. Pope · Preprint · 26 December 2026

[Read the preprint](paper/Mondrian_Dimensions.pdf) · [DOI 10.5281/zenodo.25658146](https://doi.org/10.5281/zenodo.25658146) · [LaTeX source](paper/Mondrian_Dimensions.tex) · [Reproduce the checks](checks/README.md)

How many equal-volume integer boxes of different shapes does it take to fill a cube when every direction is used? Write $I(d)$ for the minimum in dimension $d$ when no proper group of two or more tiles can be combined into a box. Congruence allows any permutation of the side lengths. Every axis must be active, although individual tiles may span it.

For every integer $d\ge5$,

$$2d\le I(d)\le\max\{60,2d+20\}.$$

For $d=79+56j$ with $j\ge0$ integral, $I(d)\le 2d+10$. Thus $I(d)/d$ tends to 2. The exact additive term remains open.

## Why two?

One construction adds a direction by splitting off two equal-volume boxes. Later in the same region a tile crosses the boundary between their footprints, preventing the pieces from being recombined. On the lower-bound side each interior cut level contributes to a rank count. Directions with only one level contribute an additional unit, with at most two exceptions. Equal volumes and distinct shapes rule out the case in which every direction has just one level.

## Scope and reproduction

The proof for every dimension from 24 onward is analytic. The bound of 60 in dimensions 5 through 23 uses 19 finite checks. A smaller construction in a fixed dimension is compatible with these upper bounds. The included code verifies coordinates, with no search for optimality.

From this directory, use Python 3.10 or later with the standard library.

```sh
cd checks
python3 -B verify.py
python3 -B direct.py
python3 -B verify.py --extended > rerun.log
diff -u verify.log rerun.log
```

The extended run tests 142 constructions and all 5,555,989 pairs of tiles in them. The additional examples illustrate the two infinite families. The direct check uses ordinary coordinate bounds on the same 19 small cases.

To rebuild the paper with a standard TeX Live installation, run these commands from the directory containing this README.

```sh
cd paper
pdflatex -halt-on-error Mondrian_Dimensions.tex
pdflatex -halt-on-error Mondrian_Dimensions.tex
```

## Attribution and status

The paper adapts arguments for Boolean subcube partitions by Masiyuan Niu and discusses related work communicated by Yuval Filmus. Full references are in the preprint. OpenAI ChatGPT and Codex assisted substantially with research, proof development, code, checks and writing. This is a preprint for review. The Lean project and the DOI for the earlier three-dimensional paper concern that paper only.

Randal S. Pope, *The asymptotic minimum for irreducible perfect Mondrian dissections*, preprint and computational supplement, 26 December 2026. [Zenodo version 1.0](https://zenodo.org/records/25658146) · [Matching source revision](https://github.com/ecological/mondrian-cubes/tree/74f670cc3b43db9c7a02ca17324b28320ef16797/higher) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
