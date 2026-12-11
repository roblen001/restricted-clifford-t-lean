# Restricted Clifford+T: a Lean formalization

A Lean 4 / Mathlib formalization of

> M. Amy, A. N. Glaudell, N. J. Ross, *Number-Theoretic Characterizations of Some
> Restricted Clifford+T Circuits*, Quantum 4, 252 (2020).
> [arXiv:1908.06076](https://arxiv.org/abs/1908.06076)

Every result the paper proves is formalized, along with the three results from other papers
that its proofs rely on ([GS13], [NC §4.5.2], [BBC95]). Where the paper has a gap or an error,
we prove a corrected version; [NOTES.md](NOTES.md) lists every correction and deviation.

## Repository layout

| Path | Contents |
|---|---|
| `RestrictedCliffordT/Spec/` | The definitions used to state the results |
| `RestrictedCliffordT/Spec/Challenge.lean` | The main theorems and the three external results, stated with `sorry` |
| `RestrictedCliffordT/Solution.lean` | The same theorems, with proofs |
| `RestrictedCliffordT/Solution/` | Lemmas, one file per part of the paper, and the paper's remaining claims (`Background.lean`, `CliffordT.lean`) |
| `NOTES.md` | Corrections of the paper, deviations from it, and the proofs it omits |

## What to review

Lean checks every proof, so the proofs need no review. What Lean cannot check is whether the
statements match the paper. That part is kept small: it is the `Spec/` folder. To review the
formalization, read `Spec/` against the paper, with `NOTES.md` alongside.

`lake comparator` then confirms that each theorem in `Solution.lean` has exactly the statement
in `Challenge.lean`, uses only the standard axioms (`propext`, `Quot.sound`,
`Classical.choice`), and is accepted by the kernel. Add `--paranoid` to also run the other
kernels bundled with Lean.

Statements outside `Spec/` (lemmas and the smaller claims) carry a docstring naming where they
appear in the paper.

The graph shows every result of the paper, where its statement lives, and what it depends on.

![Dependency graph](scope-dependencies.svg)

## Building

```
lake exe cache get   # download prebuilt Mathlib
lake build
lake comparator      # needs bubblewrap (Linux only; on Windows, use WSL)
```

## License

MIT. See [LICENSE](LICENSE).
