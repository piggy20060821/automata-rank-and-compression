# Binary automata with a maximally distant pair of states

[Xinping Su](https://orcid.org/0009-0000-5308-3012) · Independent researcher, Wuhan, China · 1 January 2027

[Full paper](paper/extremal-pairs.pdf) · [LaTeX source](paper/main.tex) · [Lean project](code/) · [Verification record](verification/lean.log)

### Result

Let a complete deterministic automaton have two letters and n ≥ 5 states. Suppose one pair can be merged, but no word shorter than n(n−1)/2 merges it. Then a relabelling of the states and letters makes the first letter a single cycle and the second the map fixing every state except the last, which it sends to the first. Conversely, this Černý table attains the pair bound. Its shortest reset length is (n−1)².

[Casas and Montoya, §3.1, pp. 963–964](https://www.m-hikari.com/ams/ams-2018/ams-17-20-2018/p/montoyaAMS17-20-2018.pdf#page=5) refuted the unrestricted binary classification at four states and asked whether there could be infinitely many exceptions. Theorem 1 confines all binary exceptions to orders below five. Their example is the automaton of [Černý, Pirická and Rosenauerová, Fig. 9](https://dml.cz/handle/10338.dmlcz/125229). It resets in nine steps. A second table has the same pair distance six but resets in eight, so the square implication also needs a size restriction.

### Proof and limits

The argument starts with the pair ordering of Casas and Montoya and the cycle lemma in [Gonze, §3.3](https://hdl.handle.net/2078.5/169526). If the letters are the permutation u and the singular map f, consider F = f ∘ u⁻¹. Each final union of pair orbits has exactly one incoming pair under F when the union is nonempty and proper. Applying this to the final orbit and the final two orbits together forces the full transition table. F is an auxiliary map. All distances count the actual letters. The result concerns binary automata attaining the pair bound. It leaves the general Černý conjecture and the larger-alphabet numbering problem outside its scope.

| Claim | Lean source |
|---|---|
| Meaning of a Černý table | [CernyTable](code/WideRotate206.lean#L18) |
| The classification from an extremal pair | [binary_classification](code/WideClassify206.lean#L113) |
| Pair attaining the bound and equivalence | [Polygon.pair and binary_iff](code/WideConverse206.lean#L66) |
| Reset word and matching lower bound | [binary_exact](code/WideCost206.lean#L121) |
| Positive complete numbering when all pairs can merge | [equivalent and binary](code/PositiveNumbering.lean) |
| Exact distances in both four-state tables | [first_result and second_result](code/BoundaryFour.lean) |

The [Python check](verification/audit.py) tests all labelled binary tables at orders 3 and 4 and uses the letter reduction at orders 5 and 6. The [separate C++ check](verification/all5.cpp) tests all 9,765,625 labelled ordered tables at order 5 without that reduction. The 240 successful tables coincide with the relabellings of the Černý table, including letter swaps. The general proof does not depend on these checks. From this directory the logs can be reproduced with

    python3 -B verification/audit.py | diff -u verification/audit.log -
    c++ -std=c++17 -O2 verification/all5.cpp -o all5
    ./all5 | diff -u verification/all5.log -

### Reproduction

The [pinned code](https://github.com/piggy20060821/automata-rank-and-compression/tree/a2e5edfe3874fadd636122256ee76d3ffa3546e1/extremal-pairs/code) contains all 28 local Lean modules, the toolchain file and a locked dependency manifest. With Elan, Git and Python 3.10 or newer, enter the code directory and run the following commands.

    lake exe cache get
    sh check.sh

The checker builds local sources into a temporary directory, prints the theorem types and axiom dependencies, and replays the local declarations with LeanChecker. It trusts Lean 4.35.0 and the imported library environment, including Mathlib. It does not certify the English exposition, historical attribution or novelty. To typeset the paper, run pdfLaTeX on paper/main.tex in its own directory until references stabilize. File hashes are in [SHA256SUMS](SHA256SUMS).

### Authorship and license

OpenAI Codex assisted with mathematical development, generated most of the prose and Lean code, and ran the checks. Xinping Su checked the problem and the statement of the main classification and reset result. The detailed proofs and Lean source have not been checked by a human. Distributed under [CC BY 4.0](LICENSE). The cited works and external dependencies retain their own licenses.
