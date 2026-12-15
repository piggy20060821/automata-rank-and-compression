# Avoiding a state by counting suffix images

[Xinping Su](https://orcid.org/0009-0000-5308-3012) · Independent researcher, Wuhan, China

[Read the 5-page preprint](paper/avoiding-a-state.pdf) · [LaTeX](paper/main.tex) · [Lean entry point](code/Proofs/AvoidingState.lean) · [Verification log](verification/lean.log)

Let P be a nonempty set of states and N = n − |P| + 1. If some word omits at least one member of P from its image, such a word exists of length at most 2(1 − ln 2)N² + N + 2. This includes a single prescribed avoidable state. The theorem requires neither strong connectivity nor synchronization.

The proof compares a low-rank word with a second word that forces many outputs via its suffixes. A logarithmic potential pays for replacements. Lean proves the word-length assertions. The running time of the algorithm is justified in the paper. Avoiding all members of P simultaneously is a different problem.

## Reproducing the proofs

The source cited in the paper is [pinned to this commit](https://github.com/piggy20060821/automata-rank-and-compression/tree/a875c872e550ca379e588c63b2f0310bb0ec1ea4/avoiding-a-state/code). The local project contains 11 Lean modules, the Lean 4.35.0 toolchain specification and the Mathlib dependency manifest. The main checks in `AvoidingState.lean` are

- `Cerny112.general_bound`
- `Cerny112.avoid_point`

Install [elan](https://github.com/leanprover/elan) and Python 3.10 or newer. From this article directory run

```sh
cd code
lake exe cache get
lake build
python3 -B verify.py
```

The independent verifier compiles the entire local import graph in a fresh directory with warnings treated as errors. It checks the axiom reports against `propext`, `Classical.choice` and `Quot.sound`, then replays every local module with `leanchecker`. The pinned external dependencies use their own compiled caches.

## Reproducing the finite checks

The breadth-first search checks the local step on finite examples. The additional queue search and sample runs are exploratory and are unnecessary for the proof.

From the article directory run

```sh
cd checks
python3 -B verify_bound.py
```

The outputs are in [verification](verification/). These finite checks supplement the mathematical proofs. To typeset the article, run `pdflatex main.tex` twice in `paper/` and rerun if cross-references change. To check the distributed files, use `shasum -a 256 -c SHA256SUMS` in the article directory.

## Attribution

OpenAI Codex assisted with mathematical exploration, proof development, formalization, computation and manuscript preparation. The manuscript text was primarily AI-generated. The author reports that parts of the work have been checked and understood by a human.

Original material is licensed under [CC BY 4.0](LICENSE). The author is [Xinping Su](https://orcid.org/0009-0000-5308-3012).
