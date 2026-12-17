# Avoiding a state by counting suffix images

[Xinping Su](https://orcid.org/0009-0000-5308-3012) · Independent researcher, Wuhan, China

[Read the 7-page revision](paper/avoiding-a-state.pdf) · [LaTeX](paper/main.tex) · [Lean entry point](code/Proofs/AvoidingState.lean) · [Verification log](verification/lean.log)

## The result

In a complete deterministic automaton on n states, let P be a nonempty target set and N = n − |P| + 1. If a word omits at least one member of P from the image of the whole automaton, some such word has length at most **N(N + 1)/2 − min(2, N − 1)**. The automaton can be disconnected and need not synchronize. For a single avoidable state when n = 100, the guarantee improves from 6,239 to 5,048 letters.

A short path back to the target may shrink the image of a prefix. If every chosen path is injective there, the prefix itself can serve as a suffix that detects missing outputs. This gives two units of progress for a single increase of the common length allowance. The argument leaves the linear avoidance conjecture open. It gives no guarantee of simultaneously avoiding all members of P.

Version 2.0.0 replaces the estimate and proof from [version 1 on Zenodo](https://doi.org/10.5281/zenodo.25242850) and [Hexagon v1](https://hexagonmath.org/abs/2612.02734v1). The old sources and the original search scripts remain available.

## Reproducing the proofs

The [pinned sources](https://github.com/piggy20060821/automata-rank-and-compression/tree/1aec7e3b318eb690a108e116e86186a58093ad45/avoiding-a-state/code) include 19 proof modules and one entry point, for Lean 4.35.0 with pinned Mathlib dependencies. Lean verifies the existence and length statements. The paper gives the polynomial-time implementation and its consequence for dropping rank.

- [Arbitrary target](code/Proofs/Omit146.lean#L69) — `Cerny146.avoid`
- [Single state](code/Proofs/Omit146.lean#L100) — `Cerny146.one`
- [Prefix conversion](code/Proofs/Convert146.lean), [length accounting](code/Proofs/Counting146.lean), [last step](code/Proofs/TestBoth146.lean), [small cases](code/Proofs/Initial146.lean)
- [First version](code/Proofs/General112.lean) — `Cerny112.general_bound` and `Cerny112.avoid_point`

Install [elan](https://github.com/leanprover/elan) and Python 3.10 or newer. From this article directory run

```sh
cd code
lake exe cache get
lake build
python3 -B verify.py
```

The independent verifier compiles the entire local import graph in a fresh directory with warnings treated as errors. It checks the axiom reports against `propext`, `Classical.choice` and `Quot.sound`, then replays every local module with `leanchecker`. The pinned external dependencies use their own compiled caches.

## Reproducing the finite checks

From this article directory run

```sh
python3 -B checks/triangle.py
```

The script constructs a word on inputs satisfying the theorem's promise and compares it with breadth-first search on subsets. It checks all pairs of letter tables up to interchange for 2 to 4 states, including repeated letters, and every nonempty feasible target. It also runs 968 sampled and classical examples on 5 to 12 states. The [test output](verification/triangle.log) includes counts for N = 2. The older `verify_bound.py` and queue experiments concern the first version.

To typeset the article, run `pdflatex main.tex` twice in `paper/` and rerun if cross-references change. To check the distributed files, use `shasum -a 256 -c SHA256SUMS` in the article directory.

## Attribution

OpenAI Codex assisted with mathematical exploration, proof development, formalization, computation and manuscript preparation. The manuscript text was primarily AI-generated. The author personally checked and understood the problem and the revised main theorem statement. The detailed proofs and Lean source have not been human-checked.

Original material is licensed under [CC BY 4.0](LICENSE). The author is [Xinping Su](https://orcid.org/0009-0000-5308-3012).
