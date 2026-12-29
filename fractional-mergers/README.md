# Fractional coverage of joint mergers and the cost of a reset word

[Xinping Su](https://orcid.org/0009-0000-5308-3012) · Independent researcher, Wuhan, China · Revised 29 December 2026 · [Original preprint](https://doi.org/10.5281/zenodo.25722983)

[PDF · 11 pages](paper/fractional-mergers.pdf) · [LaTeX](paper/main.tex) · [Lean at the cited revision](https://github.com/piggy20060821/automata-rank-and-compression/tree/d697f39a2b17fc429b15b0e72489454e47ecf2ee/fractional-mergers/code) · [Verification log](verification/lean.log)

## What can be certified from a transition table

Let d be the maximum number of states lost under a single letter. Section 2.2 gives the best lower bound on the fractional optimum that depends only on n, k and d. A family of strongly connected automata attains it for all k at once. In particular, if d = 1 then all tests together cost at least n−1, even when every pair can be merged in a single step.

[RankBudget.lean](code/RankBudget.lean) proves the lower certificate, the covering bound for a supplied set of block mergers, and matching criteria. The paper constructs an attaining family. The [checker](verification/rank_budget.py) computes a lower bound conditional on synchronization. Given rational cover weights, it checks every k-set, extracts a reset word and reports when the bounds match. This feasibility check can take exponential time when k varies.

~~~sh
python3 -B verification/rank_budget.py verification/example.json
python3 -B verification/rank_budget.py --test
~~~

The [example](verification/example.json) has n = 5, k = 2 and d = 3. The fractional cost is exactly 5/3. The output word has length 2 and is shortest. The [test log](verification/rank_budget.log) covers all 204 triples with 2 ≤ n ≤ 9, 1 ≤ d < n and 2 ≤ k ≤ n in the attaining family.

## Asymptotic results

Let T be the reset threshold of a complete synchronizing n-state automaton. A word of weight λ costs λ times its length and contributes λ to every k-set that it merges. Let F_k be the least cost for which each k-set receives weight at least one. Write G(n,k) for the supremum of T/F_k. The same limits hold for all finite alphabets and for the restriction to strongly connected binary automata. Logarithms are natural.

- For each fixed k ≥ 2, G(n,k)/log n tends to the supremum of x^k/(−log(1−x)) over 0 < x < 1.
- For k tending to infinity with log k = o(log n), G(n,k) is asymptotic to log n / log k.
- If k/n^θ tends to one for 0 < θ < 1, G(n,k) tends to ⌈1/θ⌉. The floor and ceiling choices also hold at θ = 1. The limits for the exponents 0.49 and 0.5 are three and two.

The comparison is between two optimum costs. It does not assume that a fractional cover can be found efficiently. It leaves the quadratic Černý conjecture open.

## Navigating the formal proof

Start at [SharpRatios](code/SharpRatios.lean) for the three limits and the finite estimate. In [ResetGap](code/ResetGap.lean) the Boolean argument of G selects the class of automata. Use false for all finite alphabets and true for strongly connected binary automata. [AllStates](code/AllStates.lean) proves equivalence of the two covering conventions, and [MinimumCover](code/MinimumCover.lean) proves attainment. [ExactExample](code/ExactExample.lean) gives the two-step example. [PairConstant](code/PairConstant.lean) proves 0.407264 < C₂ < 0.407265 by explicit logarithm bounds.

- [Joint mergers](code/MergeSets195.lean), [word selection](code/Invoice195.lean) and [the first logarithmic estimate](code/Combine195.lean) yield the fixed-size upper bound. [CoefficientEstimate](code/CoefficientEstimate.lean) proves the finite bound 1 + log n / log k. [IntegerTransition](code/IntegerTransition.lean) supplies the missing unit at reciprocal exponents. [FloorCover195](code/FloorCover195.lean) handles the minimum-rank extension.
- [DelayMachine](code/DelayMachine.lean), [RouteMachine](code/RouteMachine.lean) and [TestLottery](code/TestLottery.lean) implement the binary construction. [CoverageBounds](code/CoverageBounds.lean) controls all groups, and [BadWords](code/BadWords.lean) bounds the probability of a short reset. [FiniteGap](code/FiniteGap.lean) combines the two estimates.
- [FixedGroups](code/FixedGroups.lean), [GrowingGroups](code/GrowingGroups.lean) and [PowerGroups](code/PowerGroups.lean) give the bounds for every sufficiently large order. The limits include the constants in the theorem. The numerical recurrence U_k organizes the paper proof. Lean proves the word inequalities directly.
- [Independent checks](verification/audit.py) cover all ordered pairs of transition maps on 2, 3 and 4 states by symmetry, using exact rational primal and dual certificates. They also check the cyclic two-step family through eight states and 330 small binary counters. To reproduce [the results](verification/audit.log), run `python3 -B verification/audit.py` from this directory.

## Reproducibility

The [proof project](code/) includes all 264 required local modules and a locked Lean 4.35.0 toolchain. From `code/`, run `lake exe cache get` and `sh check.sh`. The [verification log](verification/lean.log) records hashes, theorem statements, axiom dependencies and kernel replay. The theorem files do not require sibling projects. Use Python 3.10 or newer. Compile `paper/main.tex` with pdfLaTeX, repeating until the references are resolved.

## Authorship and license

OpenAI Codex assisted with the mathematical arguments and Lean formalization and generated most of the text. The author reviewed the original problem and main theorem. No human review is claimed for the detailed proofs, the Lean code or the added material. Original files are distributed under [CC BY 4.0](LICENSE).
