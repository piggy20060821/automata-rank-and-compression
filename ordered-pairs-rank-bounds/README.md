# Ordered pairs and a uniform cubic bound for minimum-rank words

[Xinping Su](https://orcid.org/0009-0000-5308-3012) · Independent researcher, Wuhan, China

[Read the 11-page preprint](paper/ordered-pairs-rank-bounds.pdf) · [LaTeX](paper/main.tex) · [Lean entry point](code/Proofs/RankBounds.lean) · [Verification log](verification/lean.log)

For every nonempty finite state set and every attainable rank threshold, a single absolute quadratic remainder works for all alphabets. In a synchronizing automaton the minimum rank is one. The leading term improves the comparison in the introduction, but the large remainder prevents a claim of shorter words for every finite size.

Order the pairs merged on a shortest compression path by the time they still need to merge. A cut separates each successive pair from the earlier ones. Counting the cuts inside a short word's image reduces the first-compression cost. The separate two-image argument concerns a single compression near half the image size.

`Cerny114.uniform` gives the threshold theorem. The two corollaries specialize it to sufficiently large state sets and to reset words. `Cerny117.Sparse.linear` and `Cerny117.first_linear` address the second argument. The illustrative examples for abstract lists are proved in the paper.

## Reproducing the proofs

The source cited in the paper is [pinned to this commit](https://github.com/piggy20060821/automata-rank-and-compression/tree/a875c872e550ca379e588c63b2f0310bb0ec1ea4/ordered-pairs-rank-bounds/code). The local project contains 76 Lean modules, the Lean 4.35.0 toolchain specification and the Mathlib dependency manifest. The main checks in `RankBounds.lean` are

- `Cerny114.uniform`
- `Cerny114.thirteen_ninetieths`
- `Cerny114.reset_bound`
- `Cerny117.Sparse.linear`
- `Cerny117.first_linear`

Install [elan](https://github.com/leanprover/elan) and Python 3.10 or newer. From this article directory run

```sh
cd code
lake exe cache get
lake build
python3 -B verify.py
```

The independent verifier compiles the entire local import graph in a fresh directory with warnings treated as errors. It checks the axiom reports against `propext`, `Classical.choice` and `Quot.sound`, then replays every local module with `leanchecker`. The pinned external dependencies use their own compiled caches.

## Reproducing the finite checks

The four Python checks use the standard library. A C++17 compiler is needed for the covering calculation. The vector figures are supplied with the article and can be regenerated with ReportLab.

From the article directory run

```sh
cd checks
python3 -B orders.py
python3 -B blocks.py
python3 -B physical.py
python3 -B payment.py
c++ -O3 -std=c++17 cover.cpp -o cover
./cover
```

The outputs are in [verification](verification/). These finite checks supplement the mathematical proofs. To typeset the article, run `pdflatex main.tex` twice in `paper/` and rerun if cross-references change. To check the distributed files, use `shasum -a 256 -c SHA256SUMS` in the article directory.

## Attribution

OpenAI Codex assisted with mathematical exploration, proof development, formalization, computation and manuscript preparation. The manuscript text was primarily AI-generated. The author reports that parts of the work have been checked and understood by a human.

Original material is licensed under [CC BY 4.0](LICENSE). The author is [Xinping Su](https://orcid.org/0009-0000-5308-3012).
