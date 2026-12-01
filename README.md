# Restricted Clifford+T: a Lean formalization

A Lean 4 / Mathlib formalization of results from

> M. Amy, A. N. Glaudell, N. J. Ross, *Number-Theoretic Characterizations of Some
> Restricted Clifford+T Circuits*, Quantum 4, 252 (2020).
> [arXiv:1908.06076](https://arxiv.org/abs/1908.06076)

## Scope

**Current target:** Theorem 5.5, the case D = ℤ[1/2] (§5.1). Every n×n unitary
matrix with entries in D is a product of the generators (2).

The repository is laid out so that more results from the paper can be added later.

## How to review

| Path | What it contains | Trust |
|---|---|---|
| `RestrictedCliffordT/Spec/Defs.lean` | Definitions needed to state the results | **Read by a human** |
| `RestrictedCliffordT/Spec/Statements.lean` | The main theorems, stated without proof | **Read by a human** |
| `RestrictedCliffordT/Proofs.lean` | All proofs, written with AI help | Checked by Lean |
| `NOTES.md` | Changes from the paper we agreed on, and problems we found in it | Read by a human |

To check the result, confirm that `Spec/` says what the paper says, that the project
builds, and that `#print axioms` at the end of `Proofs.lean` lists only `propext`,
`Classical.choice` and `Quot.sound`.

## Building

```
lake exe cache get   # download prebuilt Mathlib
lake build
```

## GitHub configuration

To set up your new GitHub repository, follow these steps:

* Under your repository name, click **Settings**.
* In the **Actions** section of the sidebar, click "General".
* Check the box **Allow GitHub Actions to create and approve pull requests**.
* Click the **Pages** section of the settings sidebar.
* In the **Source** dropdown menu, select "GitHub Actions".

After following the steps above, you can remove this section from the README file.
