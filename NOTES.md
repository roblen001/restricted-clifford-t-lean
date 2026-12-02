# Notes

Changes from the paper that we agreed on, and problems we found in the paper.

## Deviations from the paper

- **Indexing: [n] is encoded as `Fin n`.** The paper writes [n] = {1, …, n} (§3.1). Lean uses `Fin n` = {0, …, n−1}, so paper index k is Lean index k−1. This is only a relabelling, and no statement depends on the labels: "distinct elements of [n]" becomes "distinct elements of `Fin n`". We chose `Fin n` because Mathlib's matrices and concrete matrix notation are built on it. (Agreed 2026-12-01.)
- **Def 3.7: the indices a₁, …, a_n must be distinct.** The paper only says a₁, …, a_n ∈ [n']. If two of them are equal, the defining formula is ambiguous, because one j matches two different j′. The result also need not be unitary, although the definition calls it "the n′ × n′ unitary matrix". In Lean, a is an injective map `Fin n ↪ Fin n'`, which also implies the paper's n ≤ n′. The generator set (2) and Theorem 5.5 are unaffected, because (2) already requires distinct indices. (Agreed 2026-12-01.)

## Issues found in the paper
