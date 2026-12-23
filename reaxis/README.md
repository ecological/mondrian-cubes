# Independent generation of the one-axis lists

Run the main enumeration first. In this directory use the following commands with DIRECTORY replaced by the directory of the generated q_n_m files and the full 4–15 axis.log.

    g++ -O3 -std=c++17 recount.cpp -lgmpxx -lgmp -o recount
    ./recount DIRECTORY 15
    python3 -B count.py DIRECTORY/axis.log

Use GNU C++17 with assertions enabled, 64-bit long, extended long double and GMP C++ development headers. Python 3.10 or later suffices for count.py. For the minimum and classification only, substitute 14 for 15 in the recount command. The optional count.py comparison expects a full 4–15 run.

## What changes

The second implementation enumerates multigraphs by final rather than initial endpoint. It includes both orientations of each graph. It searches all multiples of 1/n! for the vertices, without using the additional divisor restriction on lengths. The same area balance argument, denominator bound, gradient estimate and necessary geometric conditions are used. Thus this tests the implementation, including its orientation and numerator filters, and shares some of its mathematical assumptions.

## Enumeration

At a level t the live groups are indexed by their starting levels. Each holds the number of open edges from that earlier level. Choose how many end at t from each source. At least one edge must end and at least one must cross. Choose how many new edges start at t, reserving at least one for each remaining internal level. The first and final sections have at least two boxes apiece.

If a single edge starts and all ending edges come from one source, their count must exceed four by the equal-face argument. For the opposite orientation, when only one edge ends and two to four new edges start, mark the new group as negative. Until the first end it cannot lose all its edges at once. A partial end removes the mark. A marked group still live at the terminal makes the graph invalid. This also excludes the case of one incoming and one outgoing edge.

The separate count.py test compresses equivalent suffix states by sorting the groups. Sources with equal sizes remain distinct for the choices of ends. It compares the unquotiented graph counts with the log, and checks the sizes of the sets of admissible length divisors.

## Arithmetic

A Cholesky solve generates trial points. Round to the grid of scale S = 10^17. Check that every rounded point lies in the closed unit interval and that each edge length in integer units is at least S/100. For a proposed length w/S, accumulate the signed floor of S²/w at its endpoints for each copy. Let R equal the sum of absolute values of the internal entries plus 2n. The gradient 1-norm is at most R/S and the coordinate error is at most mR/S, as in the main proof.

For each rounded vertex a/S, intersect [(a−mR)/S,(a+mR)/S] with the grid of denominator n!. If one intersection is empty the graph is impossible. If each intersection contains a single point, check increasing order, the lower bound 1/n on edge lengths and the exact balances using GMP rationals. Ambiguity or a failed precision check triggers a new proposal at extended precision. Unresolved cases abort. No rejection depends on floating-point convergence. Products S² and (a±mR)n! and the reciprocal sums fit signed 128-bit arithmetic. Before conversion to long, coordinate bounds are restricted to the host.

The output columns are n, m, unreversed graph count, number of distinct length lists, number of extended-precision retries and cumulative CPU seconds. The program compares the entire sorted sequence of lists with the corresponding q file and aborts on disagreement. Timings and retry counts can vary. There is no file for an axis with no interior levels. Its unique list consists entirely of full lengths and is inserted at matching.

## Recorded comparison

The 4–14 run and a separate 15 run agreed with every q file across all 56 cases. The 9,835,052 graphs through 14 and the 64,744,992 at 15 give a total of 74,580,044 before reversal. The reference log concatenates the two runs, so the CPU clock restarts at 15. To reproduce only the last run, use ./recount DIRECTORY 15 15.
