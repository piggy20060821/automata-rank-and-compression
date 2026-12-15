# A monolith obstruction and sharp rank bounds for finite automata

[Xinping Su](https://orcid.org/0009-0000-5308-3012) · Independent researcher, Wuhan, China

[Read the 38-page preprint](paper/monolith-ranks-and-radicals.pdf) · [LaTeX](paper/main.tex) · [Lean entry point](code/Proofs/CircularAutomata.lean) · [Verification log](verification/lean.log)

A proper least nonidentity congruence obstructs simplicity of the complex augmentation algebra. An explicit eight-state automaton shows that irreducibility need not imply a word of rank two. Studying a smallest nonconstant image leads to lower bounds for the order of the state set and to restrictions on radical products.

This substantially expanded version develops the earlier [two-page article](https://doi.org/10.5281/zenodo.24707138). The section “Verification and scope” identifies the formal results, including the monolith theorem, eight-state witness, four numerical order inequalities, five-state minimum, a radical collision criterion and the bound on products of differences. The equality classifications, dimension theorem, further radical formulas and effective dimensions have proofs in the text. The finite computations provide additional checks of selected examples.

## Reproducing the proofs

The source cited in the paper is [pinned to this commit](https://github.com/piggy20060821/automata-rank-and-compression/tree/a875c872e550ca379e588c63b2f0310bb0ec1ea4/monolith-ranks-and-radicals/code). The local project contains 52 Lean modules, the Lean 4.35.0 toolchain specification and the Mathlib dependency manifest. The main checks in `CircularAutomata.lean` are

- `Cerny102.Action.proper_monolith_not_simple`
- `Cerny102.Action.quasiDFA`
- `Cerny103.Eight.venturi_counterexample`
- `Cerny104.Design.Former.generalBound`
- `Cerny104.Design.Former.circularBound`
- `Cerny104.sharp_five`
- `Cerny104.Layers.span_depth`

Install [elan](https://github.com/leanprover/elan) and Python 3.10 or newer. From this article directory run

```sh
cd code
lake exe cache get
lake build
python3 -B verify.py
```

The independent verifier compiles the entire local import graph in a fresh directory with warnings treated as errors. It checks the axiom reports against `propext`, `Classical.choice` and `Quot.sound`, then replays every local module with `leanchecker`. The pinned external dependencies use their own compiled caches.

## Reproducing the finite checks

Use a C++17 compiler, Python, NumPy and SymPy with assertions enabled. The replay script compares 17 outputs with the supplied reference data.

From the article directory run

```sh
cd checks
python3 -B replay.py
```

The outputs are in [verification](verification/). These finite checks supplement the mathematical proofs. To typeset the article, run `pdflatex main.tex` twice in `paper/` and rerun if cross-references change. To check the distributed files, use `shasum -a 256 -c SHA256SUMS` in the article directory.

## Attribution

OpenAI Codex assisted with mathematical exploration, proof development, formalization, computation and manuscript preparation. The manuscript text was primarily AI-generated. The author reports that parts of the work have been checked and understood by a human.

Original material is licensed under [CC BY 4.0](LICENSE). The author is [Xinping Su](https://orcid.org/0009-0000-5308-3012).
