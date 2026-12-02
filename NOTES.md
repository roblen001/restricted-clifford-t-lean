# Notes

Changes from the paper that we agreed on, and problems we found in the paper.

## Deviations from the paper

- **Indexing: [n] is encoded as `Fin n`.** The paper writes [n] = {1, …, n} (§3.1). Lean uses `Fin n` = {0, …, n−1}, so paper index k is Lean index k−1. This is only a relabelling, and no statement depends on the labels: "distinct elements of [n]" becomes "distinct elements of `Fin n`". We chose `Fin n` because Mathlib's matrices and concrete matrix notation are built on it. (Agreed 2026-12-01.)

## Issues found in the paper
- **Def 3.7: the indices a₁, …, a_n must be distinct.** The paper only says a₁, …, a_n ∈ [n']. If two of them are equal, the defining formula is ambiguous, because one j matches two different j′. The result also need not be unitary, although the definition calls it "the n′ × n′ unitary matrix". In Lean, a is an injective map `Fin n ↪ Fin n'`, which also implies the paper's n ≤ n′. The generator set (2) and Theorem 5.5 are unaffected, because (2) already requires distinct indices. (Agreed 2026-12-01.)
- **Lemma 5.3, proof: "q > 1" should be q ≥ 1, and q should be lde₂(v).** The proof begins "Write v as v = u/2^q where u ∈ ℤⁿ and q > 1". This has two problems.
  - **q > 1 leaves out lde₂(v) = 1.** The lemma's hypothesis lde₂(v) > 0 allows lde₂(v) = 1, which "q > 1" excludes. For example, v = (½, ½, ½, ½) is a unit vector over D with lde₂(v) = 1. The argument itself works for q = 1, since 4¹ ≡ 0 (mod 4).
  - **q is never tied to lde₂(v).** Neither eq. (3) nor Def 3.8 makes q the least exponent, and unlike Lemma 5.1's proof ("q = lde₂(v)"), Lemma 5.3's proof doesn't say so either. The argument shows that q − 1 is an exponent of v′, which gives lde₂(v′) < lde₂(v) only when q = lde₂(v). For example, writing v = (½, ½, ½, ½) as (2, 2, 2, 2)/2² gives no odd entries, so no generators are applied, and lde₂(v′) = lde₂(v) = 1.
  - The Lean proof takes q = lde₂(v) ≥ 1. (Agreed 2026-12-02.)