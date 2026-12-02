# Restricted Clifford+T: a Lean formalization

A Lean 4 / Mathlib formalization of results from

> M. Amy, A. N. Glaudell, N. J. Ross, *Number-Theoretic Characterizations of Some
> Restricted Clifford+T Circuits*, Quantum 4, 252 (2020).
> [arXiv:1908.06076](https://arxiv.org/abs/1908.06076)

## Scope

**Current target:** Theorem 5.5, the case D = ℤ[1/2] (§5.1):

> "If V is an n-dimensional unitary matrix with entries in D, then there exist
> generators G₁, …, G_ℓ from (2) such that G₁ ⋯ G_ℓ V = I."

The repository is laid out so that more results from the paper can be added later.

### Dependency graph of the full paper

The plan is to extend the formalization to the whole paper. The graph shows every
definition and result, how they depend on each other, and which ones a human has to
check (the Spec files) and which ones only Lean checks. Results marked ✓ are done.

![Dependency graph of the full paper](scope-dependencies.svg)

## How to review

| Path | What it contains | Trust |
|---|---|---|
| `RestrictedCliffordT/Spec/Rings.lean`, `MultiLevel.lean`, `Gates.lean`, `Generators.lean` | Definitions needed to state the results, one file per part of the paper (`Spec/Defs.lean` imports them all) | **Read by a human** |
| `RestrictedCliffordT/Spec/Challenge.lean` | The main theorems, stated with `sorry` | **Read by a human** |
| `RestrictedCliffordT/Solution.lean` | The same theorems with full proofs, written with AI help | Checked by Lean |
| `RestrictedCliffordT/Solution/` | The lemmas those proofs use, one file per part of the paper | Checked by Lean |
| `comparator.json` | Configuration for `lake comparator` | |
| `NOTES.md` | Changes from the paper we agreed on, and problems we found in it | Read by a human |

To check the result:

1. Confirm that `Spec/` says what the paper says. No tool can check this.
2. Confirm that the project builds.
3. Run `lake comparator`. It checks that every theorem in `Solution.lean` has exactly
   the statement given in `Challenge.lean`, uses only `propext`, `Quot.sound` and
   `Classical.choice`, and is accepted by the kernel. Add `--paranoid` to also run
   the other kernels bundled with Lean.

## Building

```
lake exe cache get   # download prebuilt Mathlib
lake build
```

`lake comparator` requires `bubblewrap`, which only runs on Linux. On Windows, use WSL.
