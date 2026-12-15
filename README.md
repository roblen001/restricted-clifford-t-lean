<p align="center">
  <img width="300" alt="Formal proof" src="https://github.com/user-attachments/assets/47b085a7-e24d-461e-9c31-8da4ecb6c5e3" />
</p>

# Restricted Clifford+T: a Lean formalization

A Lean 4 / Mathlib formalization of

> M. Amy, A. N. Glaudell, N. J. Ross, *Number-Theoretic Characterizations of Some
> Restricted Clifford+T Circuits*, Quantum 4, 252 (2020).
> [arXiv:1908.06076](https://arxiv.org/abs/1908.06076)

Every result the paper proves is formalized, along with the three results from other papers
that its proofs rely on ([GS13], [NC §4.5.2], [BBC95]). Where the paper has a gap or an error,
we prove a corrected version; [FINDINGS.md](FINDINGS.md) lists the corrections and deviations we
found, and [FINDINGS-SUMMARY.md](FINDINGS-SUMMARY.md) gives each one in a single line.

## Repository layout

| Path | Contents |
|---|---|
| `RestrictedCliffordT/Spec/` | The definitions used to state the results |
| `RestrictedCliffordT/Spec/Challenge.lean` | The main theorems and the three external results, stated with `sorry` |
| `RestrictedCliffordT/Solution.lean` | The same theorems, with proofs |
| `RestrictedCliffordT/Solution/` | Lemmas, one file per part of the paper, and the paper's remaining claims (`Background.lean`, `CliffordT.lean`) |
| `FINDINGS.md` | Corrections of the paper, deviations from it, and the proofs it omits |
| `FINDINGS-SUMMARY.md` | A short line for each entry of `FINDINGS.md`, with links to it |

## Review process

Lean checks every proof, so we did not review the proofs. What Lean cannot check is whether the
statements match the paper. That part is kept small: the `Spec/` folder, with the definitions and
the main theorems, and the statements of the paper's remaining claims in
`Solution/Background.lean` and `Solution/CliffordT.lean`. We reviewed the formalization by
reading these against the paper, with `FINDINGS.md` alongside.

We then ran `lake comparator --paranoid`. It confirms that each theorem in `Solution.lean` has
exactly the statement in `Challenge.lean`, uses only the standard axioms (`propext`,
`Quot.sound`, `Classical.choice`), and is accepted by the kernel; `--paranoid` also checks it
with the other kernels bundled with Lean.

Outside `Spec/`, every lemma or claim that states a result of the paper carries a docstring
naming where it appears in the paper. The other lemmas are steps of our own proofs.

The graph shows the paper's numbered results and the other claims we formalized, where each
statement lives, and what it depends on.

![Dependency graph](scope-dependencies.svg)

## Building

```
lake exe cache get   # download prebuilt Mathlib
lake build
lake comparator --paranoid   # needs bubblewrap (Linux only; on Windows, use WSL)
```

## AI contributions

This formalization was written with an AI assistant.

**Verified by a human, against the paper:**
- every definition and theorem statement in `Spec/`, including `Spec/Challenge.lean`;
- the statements of the paper's remaining claims in `Solution/Background.lean` and
  `Solution/CliffordT.lean`;
- every entry in `FINDINGS.md`.

**Written by the AI:** all the Lean proofs (`Solution.lean` and `Solution/`) and the lemma
statements they use.

**What this does and does not guarantee.** The statements above were checked against the paper
by a human. Lean has checked every proof, so each statement is proved as written. The proofs,
however, were written by the AI and do not always follow the paper's proofs step by step. We
recorded every deviation we found in `FINDINGS.md`, but with AI-written proofs some differences may
have gone unnoticed. Treat `FINDINGS.md` as a careful list, not a guaranteed complete one.

## License

MIT. See [LICENSE](LICENSE).
