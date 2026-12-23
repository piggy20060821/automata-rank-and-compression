# A binary counterexample to the conjectured minimum-rank bound at period three

[Xinping Su](https://orcid.org/0009-0000-5308-3012) · 23 December 2026 · Version 1.0.0

[Paper](paper/period-three-minimum-rank.pdf) · [TeX](paper/main.tex) · [Zenodo](https://doi.org/10.5281/zenodo.25550741) · [Pinned proof sources](https://github.com/piggy20060821/automata-rank-and-compression/tree/281fcd2916dd49109def3a96d53f94d6a45c9891/period-three-minimum-rank/code)

Kari, Ryzhikov and Varonka [DLT 2019, end of §3.3](https://www.utupub.fi/server/api/core/bitstreams/df55c125-3bb6-4f4f-b3ef-3799b3cff98c/content#page=8) proposed the upper bound (n − r)²/r + O(n) when the graph period and minimum rank both equal r. For every m ≥ 2, a strongly connected two-letter automaton on n = 5m states has period and minimum rank three and threshold 9m² − 21m + 13. The excess over (n − 3)²/3 grows quadratically. The ordinary Černý conjecture and the general (n − r)² minimum-rank conjecture remain open in this work.

## Proof map

The five modules use Lean 4.35.0 and the Mathlib revision pinned in the manifest. Theorem 1 is formalized for every integer m ≥ 2. All words are lists of Booleans, false for 0 and true for 1.

* [Profile](code/Proofs/PeriodThree.lean#L219) collects the state count, reachability between all pairs, period, rank lower bound, matching witness and minimality. Period three means every closed walk has length divisible by three and a closed walk of length three exists.
* [family](code/Proofs/PeriodThree.lean#L227) proves this profile for a base of size k + 2. [exact_threshold](code/Proofs/PeriodThree.lean#L247) sets k = m − 2 and proves T + 21m = 9m² + 13, avoiding truncated subtraction.
* [gap](code/Proofs/PeriodThree.lean#L232) supplies a counterexample beyond each size cutoff for every natural coefficient of the additive linear term. Any real coefficient can be rounded up to a nonnegative integer.
* [ThreePhases](code/Proofs/ThreePhases.lean) assigns a cost to each operation in the three phase streams. [OperationCost](code/Proofs/OperationCost.lean), [ClassicalOptimal](code/Proofs/ClassicalOptimal.lean) and [ClassicalReset](code/Proofs/ClassicalReset.lean) establish the base estimates.

Theorems 3 and 4 in their generality and Corollary 5 have written proofs. Finite computations below test selected constructions.

## Reproduction

Install [elan](https://github.com/leanprover/elan) and Python 3.10 or later. From this article directory run

    cd code
    lake exe cache get
    lake build
    python3 -B verify.py
    cd ..
    python3 -B checks/transitions.py

The verifier compiles the local import graph in an empty temporary directory with warnings fatal, checks the reported axioms and replays every local module with leanchecker. The external dependencies use cached artifacts. See the [replay log](verification/lean.log).

The independent [transition checker](checks/transitions.py) searches full state subsets by breadth first search for 34 full-length and 25 shorter marker examples. It also checks 50 larger witnesses for the expected size and rank, strong connectivity and period. These 50 checks do not search for shorter words. See [output](verification/transitions.log).

The single TeX source compiles with Tectonic or two passes of pdfLaTeX. From this directory run **shasum -a 256 -c SHA256SUMS** to check file integrity.

## Attribution

OpenAI Codex assisted with the research, proof development, formalization and computations and generated most of the text. The author checked and understood the problem and the statement of Theorem 1. The detailed proofs and Lean source have not been reviewed by a human.

Original material is licensed under [CC BY 4.0](LICENSE).
