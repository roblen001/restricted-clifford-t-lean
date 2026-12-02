# Notes

Changes from the paper that we agreed on, and problems we found in the paper.

## Deviations from the paper

- **Indexing: [n] is encoded as `Fin n`.** The paper writes [n] = {1, …, n} (§3.1). Lean uses `Fin n` = {0, …, n−1}, so paper index k is Lean index k−1. This is only a relabelling, and no statement depends on the labels: "distinct elements of [n]" becomes "distinct elements of `Fin n`". We chose `Fin n` because Mathlib's matrices and concrete matrix notation are built on it. (Agreed 2026-12-01.)

## Issues found in the paper
