# Ordered pairs and a uniform cubic bound for minimum-rank words

[Xinping Su](https://orcid.org/0009-0000-5308-3012) · Independent researcher, Wuhan, China · Revised 29 December 2026

[PDF · 13 pages](paper/ordered-pairs-rank-bounds.pdf) · [LaTeX](paper/main.tex) · [Lean at the cited revision](https://github.com/piggy20060821/automata-rank-and-compression/tree/996226f161bae89beae6a29c50c3780393bb4388/ordered-pairs-rank-bounds/code) · [Verification log](verification/lean.log) · [First version](https://doi.org/10.5281/zenodo.25242615)

A set of reference states gives a certificate for the first compression of every compressible set of a given size. It uses the positive distances missing from the reference set. On a five-state example, the bound drops from six to five and a triple requires all five steps. For the global asymptotic bound see [the one-third reduction](../one-third-rank-reduction/).

[MissingTimes.lean](code/Proofs/MissingTimes.lean) contains the general certificate and the sharp example. The classical upper bound and its old numerical comparison are retained for their explicit remainder. The earlier coefficient 12998/90000 is superseded asymptotically by 19/162 for arbitrary attainable rank targets.

Order the pairs merged on a shortest compression path by the time they still need to merge. A cut separates each successive pair from the earlier ones. Counting the cuts inside a short word's image reduces the first-compression cost. The separate two-image argument concerns a single compression near half the image size.

`Cerny114.uniform` gives the threshold theorem. The two corollaries specialize it to sufficiently large state sets and to reset words. `Cerny117.Sparse.linear` and `Cerny117.first_linear` address the second argument. The illustrative examples for abstract lists are proved in the paper.

## Reproducing the proofs

The source cited in the paper is [pinned to this commit](https://github.com/piggy20060821/automata-rank-and-compression/tree/996226f161bae89beae6a29c50c3780393bb4388/ordered-pairs-rank-bounds/code). The local project contains 77 Lean modules, the Lean 4.35.0 toolchain specification and the Mathlib dependency manifest. The main checks in `RankBounds.lean` are

- `Cerny114.missing_compression`
- `Cerny114.Five.sharp`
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

OpenAI Codex assisted with mathematical exploration, proof development, formalization, computation and manuscript preparation. The manuscript text was primarily AI-generated. The author checked the original problem and main statements. No human review is claimed for the added material or Lean code.

Original material is licensed under [CC BY 4.0](LICENSE). The author is [Xinping Su](https://orcid.org/0009-0000-5308-3012).
