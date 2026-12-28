# Lean proofs for *The Barnes–Gindikin Symbol at Fractional Rank*

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper in this repository. They were
written by Anthropic's Claude, through Claude Code, in December 2026.

| Library | What is proved |
|---|---|
| [`GindikinRank`](GindikinRank/README.md) | all numbered theorems, propositions, lemmas and corollaries except Theorem 12.3 and Corollary 12.4, with the Barnes double zeta function, the Barnes factor and its continuation constructed |
| [`JackFunctions`](JackFunctions/README.md) | the theory of Jack symmetric functions that Section 12.3 needs; Theorem 12.3 in the direction from `s` to the measure, and the converse under one hypothesis; Corollary 12.4; the Laguerre law at the points `s = jD` |

In each library `README.md` lists the results of the paper with their Lean names, says where the formal
statement differs from the paper, and names what is not formalized. `CORRESPONDENCE.md` prints the Lean
statements next to the paper's statements.

## Checking the proofs

Install [elan](https://github.com/leanprover/elan), which fetches the Lean version named in `lean-toolchain`. Then, in this folder:

```sh
lake exe cache get          # downloads the compiled Mathlib
lake build                  # checks every proof
lake env lean Axioms.lean   # fails if a theorem uses more than Lean's three standard axioms
```

There is no `sorry`, and no check is delegated to compiled code.

## License

MIT, like the other code in this repository. See [`LICENSE`](../LICENSE).
