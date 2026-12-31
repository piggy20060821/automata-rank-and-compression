# Subcubic minimum-rank words from low-rank commutators

[Xinping Su](https://orcid.org/0009-0000-5308-3012) · Independent researcher, Wuhan, China · 31 December 2026

[Full paper](paper/low-rank-commutators.pdf) · [LaTeX source](paper/main.tex) · [Lean project](code/) · [Verification record](verification/lean.log)

### Results

For an n-state complete deterministic automaton let T be the shortest length of a word attaining the smallest possible image. If all letter commutators have real rank bounded by a fixed k, then T = o(n³). The estimate is uniform in the alphabet and the minimum rank. No connectivity assumption is needed. In particular one can edit a bounded number of rows in each of a family of commuting transition matrices, with different rows edited in different letters.

Theorem 2 allows chains of low-rank differences between short products. For integers d ≥ 21, k + 1 ≤ 2ᵈ and n ≥ 2^(2601d²), the theorem gives 2ᵈ T ≤ n³. Choosing d by rounding down √(log₂ n)/51 gives the rate in the paper. The size threshold is very large. This estimate neither gives a fixed power saving nor resolves the general quadratic minimum-rank conjecture.

### Scope and attribution

[Rystsov](https://doi.org/10.1016/S0304-3975(96)00136-3) treats commuting synchronizing automata. [Gu, Lemma 2.3](https://doi.org/10.5281/zenodo.25196201) tests arrivals into a fixed set. A [previous paper, Lemma 4](https://doi.org/10.5281/zenodo.25719788) treats deterministic preimage counts. Here one short list works for every continuation, with a lower bound on detection probability after a random prefix. The proof compares the whole list at a common suffix. It adapts [signed averaging](https://doi.org/10.5281/zenodo.25666813) to nested images. Section 5 explains how the rank profile evolves. The introduction compares [Wang and Dong, Lemma 9.1](https://arxiv.org/pdf/2612.32328#page=22).

An edited grid separates this hypothesis from those in the earlier papers on [transitive permutation letters](https://doi.org/10.5281/zenodo.25719788) and [bounded cycle count](https://doi.org/10.5281/zenodo.25720520). The grid has minimum rank m on m² states. Every word of length h has at least m − h cycles.

### Proof map

- [Operator187](code/Operator187.lean) gives bounded_bracket. It produces a short word with image no larger than that of an arbitrary comparison word.
- [Trading188](code/Trading188.lean) and [UniformRate](code/UniformRate.lean) give the integer rate, including graph_minimum and commutator_minimum, with no upper restriction on n. [LogRate](code/LogRate.lean) proves the logarithmic formula with the factor of two from rounding. In [LogLimit](code/LogLimit.lean), polylogarithmic gives the uniform limit even if k + 1 grows at most as a fixed power of the logarithm.
- [EditedLetters](code/EditedLetters.lean) treats perturbations of exact relations. [EditedGrid](code/EditedGrid.lean) verifies connectivity, minimum rank, the commutator estimate and the cycle count in the binary example.
- [Observe188](code/Observe188.lean), [AttackPrice180](code/AttackPrice180.lean), [Profile173](code/Profile173.lean), [Slope173](code/Slope173.lean) and [AllGain188](code/AllGain188.lean) contain the detection, averaging and rank estimates. The Lean argument allows an auxiliary prefix and uses the looser list budget 3n.
- Run python3 verification/audit.py to reproduce the [finite checks](verification/audit.log). These include every ordered pair of transformations on two through four labelled states and all 5,621 grid tests for sides 2 through 12 with word length at most eight. The general theorems do not use this computation.

The [file comparison](verification/source-history.tsv) identifies 285 of the 456 Lean files as byte-for-byte copies already present in [my earlier repository](https://github.com/piggy20060821/automata-rank-and-compression/tree/feb3efa52a9ddacc1f1178807299d2feaadf0b5b). The other 171 files had no exact match at that revision. File counts measure code reuse only. The introduction identifies the mathematical advances.

GitHub and Zenodo retain the individual modules. The Hexagon source package groups the Lean development into 26 files with explicit name qualification where needed. Its own verification log accompanies those files. The [section index and replay instructions](verification/hexagon.txt) locate each original module in the grouped edition.

### Reproduction

The [pinned code](https://github.com/piggy20060821/automata-rank-and-compression/tree/41d4b16a7d1d3da7cd95d1e0fbb155daf69d30bc/low-rank-commutators/code) contains all 456 local Lean modules, the toolchain file and a locked dependency manifest. With Elan, Git and Python 3.10 or newer, enter the code directory and run:

    lake exe cache get
    sh check.sh

The checker builds local sources into a temporary directory, prints the theorem types and axiom dependencies, and replays the local declarations with LeanChecker. It trusts Lean 4.35.0 and the imported library environment, including Mathlib. It does not certify the English exposition, historical attribution or novelty. To typeset the paper, run pdfLaTeX on paper/main.tex in its own directory until references stabilize. File hashes are in [SHA256SUMS](SHA256SUMS).

### Authorship and license

OpenAI Codex assisted with mathematical development, generated most of the prose and Lean code, and ran the checks. Xinping Su checked the problem and the statement of Theorem 1. No human review is claimed for the additional results. The detailed proofs and Lean source have not been checked by a human. Distributed under [CC BY 4.0](LICENSE). The cited works and external dependencies retain their own licenses.
