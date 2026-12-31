# Counting state sets with long compression times

[Xinping Su](https://orcid.org/0009-0000-5308-3012) · Independent researcher, Wuhan, China · 31 December 2026

[Full paper](paper/slow-compression.pdf) · [LaTeX source](paper/main.tex) · [Lean project](code/) · [Verification record](verification/lean.log)

### Results

For a complete deterministic automaton, h(S) is the minimum number of letters needed to reduce the size of S. Theorem 1 bounds the number of k-sets with **finite** h(S) at or above any prescribed threshold. Write M = binom(n−k+2, 2). If s = binom(a, 2) + b with 0 ≤ b < a and 0 ≤ s ≤ M, at most binom(a+k−2, k) + binom(b+k−2, k−1) sets have M−s+1 ≤ h(S) < ∞. The underlying uniform-family bound is sharp for every feasible s.

Proposition 2 determines the exact maximum number needing at least four letters for n ≥ 4. It is binom(n−3, k) + 3 binom(n−3, k−1), attained by the classical Černý automaton. At n = 10 and k = 4 this gives 140 instead of the 146 allowed by Theorem 1. Exactness at all other thresholds is not claimed.

### Scope and attribution

[Frankl](https://doi.org/10.1016/S0195-6698(82)80025-5) and [Pin](https://doi.org/10.1016/S0304-0208(08)73432-7) supply the length bound. [Kisielewicz, Kowalski and Szykuła](https://arxiv.org/pdf/1607.04025#page=3) specify allowed marks. Here the prescribed objects are the starting sets. Counting them requires the reverse extremal question in Theorem 4. [Gusev, Jungers and Průša](https://doi.org/10.1007/978-3-319-98654-8_31) study independence numbers in synchronization. [Hughes, Theorem 24](https://doi.org/10.5281/zenodo.25832965) treats the maximum cost for each size on the classical example. Proposition 2 counts starts over all automata. My [earlier preprint, §2](https://doi.org/10.5281/zenodo.25242615) counts marks on one path. The introduction and §2.4 also distinguish inclusion-matrix rank and the standard Macaulay numerical operation.

### Proof map

- [WideOrder204](code/WideOrder204.lean) gives fresh_pair_bound and fresh_pair_sharp for arbitrary finite families of k-sets, including the existence of an extremal family.
- [WideRows204](code/WideRows204.lean) and [WideLoss204](code/WideLoss204.lean) give loss_extend, tail_bound, small_loss and paid_word. In the finite tail, zero encodes an impossible compression. The family statement separately permits uncompressible members if at least one member can lose a point.
- [EarlyCount](code/EarlyCount.lean), [EarlyLoss](code/EarlyLoss.lean) and [EarlyCycle](code/EarlyCycle.lean) give the three-pair count, four_upper and four_exact. These modules use n = m + 4 for the witness. The rotation goes down one position and the second letter maps 1 to 0.
- Run python3 verification/audit.py to reproduce the [independent finite tests](verification/audit.log). The enumeration tests all 33,856 families in the three sizes specified in the paper, every ordered binary action on two to four labelled states, and the circular examples through twelve states.

### Reproduction

The [pinned code](https://github.com/piggy20060821/automata-rank-and-compression/tree/7f6706586037427444395a9eb53d6a226c13d08d/slow-compression/code) contains all 28 local Lean modules, the toolchain file and a locked dependency manifest. With Elan, Git and Python 3.10 or newer, enter the code directory and run:

    lake exe cache get
    sh check.sh

The checker builds local sources into a temporary directory, prints the theorem types and axiom dependencies, and replays the local declarations with LeanChecker. It trusts Lean 4.35.0 and the imported library environment, including Mathlib. It does not certify the English exposition, historical attribution or novelty. To typeset the paper, run pdfLaTeX on paper/main.tex in its own directory until references stabilize. File hashes are in [SHA256SUMS](SHA256SUMS).

### Authorship and license

OpenAI Codex assisted with mathematical development, generated most of the prose and Lean code, and ran the checks. Xinping Su checked the problem and the statement of Theorem 1. The additional threshold-four proposition has not been checked by a human. The detailed proofs and Lean source have not been checked by a human. Distributed under [CC BY 4.0](LICENSE). The cited works and external dependencies retain their own licenses.
