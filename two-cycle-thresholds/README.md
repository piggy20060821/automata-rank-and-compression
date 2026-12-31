# Exact reset and extension lengths for the two-cycle automata of Kisielewicz and Szykuła

[Xinping Su](https://orcid.org/0009-0000-5308-3012) · Independent researcher, Wuhan, China · 31 December 2026

[Full paper](paper/two-cycle-thresholds.pdf) · [LaTeX source](paper/main.tex) · [Lean project](code/) · [Verification record](verification/lean.log)

### Results

For the automaton on 2m − 1 states in [Kisielewicz and Szykuła, Figure 1](https://arxiv.org/pdf/1608.01268#page=3), m ≥ 3, the minimum reset length is 2m² − 3m + 4. Their Proposition 1 supplies a reset word of length 2m² − 2m + 2. The paper proves that the shorter length is optimal. The ordinary extension lengths for the short cycle are m² − m + 2 for odd m and m² − 3m/2 + 4 for even m. These formulas are due to the original authors. The new argument rules out all shortcuts. Theorem 2 gives both row profiles, minimizing over the starting set of a given size in one row.

### Scope and attribution

[Miccinesi, Table E.1](https://arxiv.org/pdf/2609.21603#page=29) gives finite measurements for m = 3 through 8. The theorem here is about one specified target. It makes no assertion about which subset maximizes extension time in every size. [Wu and Peng, §5.1](https://doi.org/10.5281/zenodo.25436465) treat reachable images of this automaton and explain why the short cycle is unreachable. Their §2 compares cyclic labels in a different family. Here the exchanging letter requires accounting for one extra bit and for the position at the end of the computation.

### Proof map

- [Rings202](code/Rings202.lean) defines the actual actions. The label on each cycle is the distance to its final position, so “false” decrements the label and “true” acts as the exchange and projection.
- [Sharp202](code/Sharp202.lean) gives the two-sided statements. Theorems exact_reset, exact_odd and exact_even give Theorem 1. Theorems exact_top, exact_bot and exact_bottom give Theorem 2. They are in Cerny202.Copies.Rings.
- [Laws202](code/Laws202.lean) and [Enlarge202](code/Enlarge202.lean) give lower bounds. [Attain202](code/Attain202.lean) supplies explicit words.
- Run python3 verification/audit.py for an independent breadth-first search using the numbering in the 2015 paper. [Recorded results](verification/audit.log) cover every m from 3 to 12. The search is separate from the general proofs.

### Reproduction

The [pinned code](https://github.com/piggy20060821/automata-rank-and-compression/tree/f18de7f46124437f1e4e37869aff8f489be50564/two-cycle-thresholds/code) contains all 17 local Lean modules, the toolchain file and a locked dependency manifest. With Elan, Git and Python 3.10 or newer, enter the code directory and run:

    lake exe cache get
    sh check.sh

The checker builds local sources into a temporary directory, prints the theorem types and axiom dependencies, and replays the local declarations with LeanChecker. It trusts Lean 4.35.0 and the imported library environment, including Mathlib. It does not certify the English exposition, historical attribution or novelty. To typeset the paper, run pdfLaTeX on paper/main.tex in its own directory until references stabilize. File hashes are in [SHA256SUMS](SHA256SUMS).

### Authorship and license

OpenAI Codex assisted with mathematical development, generated most of the prose and Lean code, and ran the checks. Xinping Su checked the problem and the main theorem statements. The detailed proofs and Lean source have not been checked by a human. Distributed under [CC BY 4.0](LICENSE). The cited works and external dependencies retain their own licenses.
