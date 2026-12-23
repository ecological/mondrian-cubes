# A second check of the matching and packing stages

Run the primary enumeration first. From the directory containing this file run the following command, replacing PATH with the directory containing the generated q_n_m lists, boxes_n.txt files and class_n_i.csv files.

    python3 -B crosscheck.py PATH

Use Python 3.10 or later with assertions enabled. The standard library suffices. Add --through 14 for the minimum and its classification alone. Add --lists-only to work solely from the q_n_m files. The reference output for the full comparison is crosscheck.log.

## What the comparison covers

This implementation starts from the same projected length lists as the primary calculation. It tests the two subsequent stages by other algorithms. It does not independently certify the generation of those lists. With the default settings the program reads the shape and coordinate files only after computing its own answers for the corresponding n. It compares the complete sets of candidate shapes and the complete sets of canonical layouts. The reported number of packings counts placements under the ordering convention of the primary calculation. The n = 15 claim concerns dissections without a complete planar cut, as in the primary search.

## Matching

Let L = n! and V = L³/n. Include the constant list with every entry L. Group the distinct sorted axis lists by the product of their lengths. For a nondecreasing triple of products a,b,c, test whether ab divides Vⁿ by two successive integer divisions with remainder. Require the resulting quotient c to occur in the groups. Resolve tied products by ordering their lists lexicographically. This checks the full integer products directly.

For each available ordered triple of lengths with product V, assign a binary variable for inclusion. For each axis and each distinct length on that axis, the sum of the relevant variables must equal its multiplicity. The algorithm chooses a constraint with the least slack, then chooses one variable from it. It tries including this variable and omitting it, except where zero slack forces inclusion. A met demand removes all further variables using that length on that axis. Negative slack rules out a branch. At fixed first length x, distinct triples must have distinct second lengths and distinct third lengths. This gives the initial multiplicity filters. No assumption about equality up to rotation is needed.

## Packing by one-dimensional sweeps

For each axis, enumerate the possible sets of boxes in a regular perpendicular slice. Their cross-sectional areas must sum to L². For each box of the slice, each transverse direction admits a line through that box avoiding the other edges of the section. The lengths of the boxes on this line sum to L. Thus for each of the two directions, every member of the slice must belong to some subset with length sum L. The program collects all subsets passing these tests, allowing additional unrealizable subsets.

Start at coordinate zero. Given the boxes still active, try every eligible slice containing these boxes and at least one entrant, with every entrant unused. Start the entrants at the current coordinate and advance to the smallest upper endpoint of an active box. The sweep is exhaustive because a positive-area start inside the cube requires an end at the same coordinate, and an end strictly before L requires a start. Intervals cannot extend past L. On reaching L every box must have appeared. This produces complete vectors of lower endpoints for each axis separately.

Record, as a bit set, the pairs of boxes overlapping in positive length along each axis. Three vectors from the three sweeps form a dissection precisely when their bit sets have empty triple intersection. Indeed, the condition excludes interior overlaps, and all boxes are contained in the cube with total volume L³. Apply all axis permutations and reflections and keep the lexicographically least sorted coordinate table. Dividing the common grid by the gcd of L and all coordinates and lengths gives the primitive integer side.
