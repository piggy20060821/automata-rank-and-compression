# A one-quarter bound for merging a specified state

[Xinping Su](https://orcid.org/0009-0000-5308-3012) · Independent researcher, Wuhan, China · Earlier note · Bibliography updated 29 December 2026

[PDF · 6 pages](paper/merging-a-specified-state.pdf) · [LaTeX](paper/main.tex) · [Lean at the cited revision](https://github.com/piggy20060821/automata-rank-and-compression/tree/a875c872e550ca379e588c63b2f0310bb0ec1ea4/merging-a-specified-state/code) · [Verification log](verification/lean.log) · [First version](https://doi.org/10.5281/zenodo.25242883)

The [consolidated paper](../prescribed-state-merging/) incorporates this argument, improves the finite formula and supplies the subquadratic bound. The original note predates the [counterexample to a linear estimate](https://doi.org/10.5281/zenodo.25461657). This copy updates the references and retains the original proof.

Use the joint treatment for current estimates. This note supplies provenance for the square-root formula and covers the earlier finite constants.

## Reproducing the proofs

The source cited in the paper is [pinned to this commit](https://github.com/piggy20060821/automata-rank-and-compression/tree/a875c872e550ca379e588c63b2f0310bb0ec1ea4/merging-a-specified-state/code). The local project contains 33 Lean modules, the Lean 4.35.0 toolchain specification and the Mathlib dependency manifest. The main checks in `MergingState.lean` are

- `Cerny113.collision_bound`
- `Cerny113.catch_quarter`

Install [elan](https://github.com/leanprover/elan) and Python 3.10 or newer. From this article directory run

```sh
cd code
lake exe cache get
lake build
python3 -B verify.py
```

The independent verifier compiles the entire local import graph in a fresh directory with warnings treated as errors. It checks the axiom reports against `propext`, `Classical.choice` and `Quot.sound`, then replays every local module with `leanchecker`. The pinned external dependencies use their own compiled caches.

## Reproducing the finite checks

Both scripts use the Python standard library. The audit also reads the supplied sample file `search.log`.

From the article directory run

```sh
cd checks
python3 -B relax.py
python3 -B audit.py
```

The outputs are in [verification](verification/). These finite checks supplement the mathematical proofs. To typeset the article, run `pdflatex main.tex` twice in `paper/` and rerun if cross-references change. To check the distributed files, use `shasum -a 256 -c SHA256SUMS` in the article directory.

## Attribution

OpenAI Codex assisted with mathematical exploration, proof development, formalization, computation and manuscript preparation. The manuscript text was primarily AI-generated. The author reports that parts of the work have been checked and understood by a human.

Original material is licensed under [CC BY 4.0](LICENSE). The author is [Xinping Su](https://orcid.org/0009-0000-5308-3012).
