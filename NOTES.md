# Notes

Changes from the paper that we agreed on, proofs the paper omits that we wrote ourselves, and problems we found in the paper.

## Deviations from the paper

- **Indexing: [n] is encoded as `Fin n`.** The paper writes [n] = {1, …, n} (§3.1). Lean uses `Fin n` = {0, …, n−1}, so paper index k is Lean index k−1. This is only a relabelling, and no statement depends on the labels: "distinct elements of [n]" becomes "distinct elements of `Fin n`". We chose `Fin n` because Mathlib's matrices and concrete matrix notation are built on it. (Agreed 2026-12-01.)

## Omitted proofs, written by us

The paper states these results without proofs, or only says they are similar to earlier ones. Our proofs follow the earlier proofs the paper points to; where a detail had to differ, it is listed.

- **Lemma 5.14 and Theorem 5.15.** The paper says these "are established like the corresponding ones in the previous section" (Lemma 5.4 and Theorem 5.5) and omits the proofs. We wrote them with the same structure: induction on lde_√2 for Lemma 5.14, and the column recursion for Theorem 5.15. Two details differ from Lemma 5.4:
  - **Base case.** Lemma 5.4 argues "v is a unit vector in ℤⁿ. Hence v = ±e_j", which works because a nonzero integer has square at least 1. That fails in ℤ[√2], where nonzero elements can be small (for example (√2 − 1)² ≈ 0.17). Our proof writes u_k = x_k + y_k√2 and uses that √2 is irrational to split Σu_k² = 1 into Σ(x_k² + 2y_k²) = 1 and Σx_ky_k = 0. That forces every y_k = 0 and exactly one x_k = ±1, so v = ±e_{j′}.
  - **No case split on the dimension.** Lemma 5.4 first treats n < 4 separately (Lemma 5.1), because Lemma 5.3 needs n ≥ 4 to find four odd entries. Lemma 5.13 only pairs two entries and has no dimension hypothesis, so our proof of Lemma 5.14 handles every n the same way and needs no analogue of Lemma 5.1.

  (Agreed 2026-12-02.)
- **Lemma 5.19 and Theorem 5.20.** The paper states them without proofs. We wrote them with the same structure as Lemma 5.4 and Theorem 5.5: induction on lde_{i√2} for Lemma 5.19, and the column recursion for Theorem 5.20. Two details differ from Lemma 5.4:
  - **Base case.** Writing u_k = x_k + y_k i√2, the unit condition is Σ(x_k² + 2y_k²) = 1. That forces every y_k = 0 and exactly one x_k = ±1, so v = ±e_{j′}, which (−1)_[j′] and X_[j,j′] reduce to e_j. Unlike Lemma 5.14, this needs no irrationality argument: x_k and y_k√2 are the real and imaginary parts of u_k.
  - **No case split on the dimension**, for the same reason as in Lemma 5.14: Lemma 5.18 only pairs two entries.

  (Agreed 2026-12-03.)
- **Lemma 5.25 and Theorem 5.26.** The paper says "We reason as in the previous cases" and gives no proofs. We wrote them with the same structure as Lemma 5.4 and Theorem 5.5: induction on lde_{(1+i)} for Lemma 5.25, and the column recursion for Theorem 5.26. Two details differ from Lemma 5.4:
  - **Base case.** A unit vector in ℤ[i]ⁿ is i^m e_{j′} for some m ∈ {0, 1, 2, 3}, not just ±e_{j′}: its single nonzero entry can be 1, i, −1 or −i. Writing u_k = x_k + y_k i, the unit condition Σ(x_k² + y_k²) = 1 forces exactly one (x_k, y_k) ∈ {(±1, 0), (0, ±1)}. The generator set (10) contains no (−1)_[a], so the phase is removed with i_[j′] applied 3m times (i^{3m} · i^m = 1), followed by X_[j,j′].
  - **No case split on the dimension**, for the same reason as in Lemma 5.14: Lemma 5.24 only pairs two entries.

  (Agreed 2026-12-02.)
- **Lemma 5.29.** The paper's proof is "Similar to the proof of Lemma 5.7." We followed Lemma 5.7's argument. Suppose q < q′ are √2-denominator exponents of V with different parity, so q′ = q + 2m + 1. For an entry V_ij ≠ 0, a = √2^q V_ij is a nonzero element of ℤ[i], and √2^{q′} V_ij = 2^m √2 · a. That cannot be in ℤ[i] (see the issue on "√2 ∉ ℤ[i]" below), so q and q′ have the same parity. Theorem 5.30's proof does not use Lemma 5.29; we prove it because the paper states it. (Agreed 2026-12-03.)

## Issues found in the paper

- **Def 3.7: the indices a₁, …, a_n must be distinct.** The paper only says a₁, …, a_n ∈ [n']. If two of them are equal, the defining formula is ambiguous, because one j matches two different j′. The result also need not be unitary, although the definition calls it "the n′ × n′ unitary matrix". In Lean, a is an injective map `Fin n ↪ Fin n'`, which also implies the paper's n ≤ n′. The generator set (2) and Theorem 5.5 are unaffected, because (2) already requires distinct indices. (Agreed 2026-12-01.)
- **Lemma 5.3, proof: "q > 1" should be q ≥ 1, and q should be lde₂(v).** The proof begins "Write v as v = u/2^q where u ∈ ℤⁿ and q > 1". This has two problems.
  - **q > 1 leaves out lde₂(v) = 1.** The lemma's hypothesis lde₂(v) > 0 allows lde₂(v) = 1, which "q > 1" excludes. For example, v = (½, ½, ½, ½) is a unit vector over D with lde₂(v) = 1. The argument itself works for q = 1, since 4¹ ≡ 0 (mod 4).
  - **q is never tied to lde₂(v).** Neither eq. (3) nor Def 3.8 makes q the least exponent, and unlike Lemma 5.1's proof ("q = lde₂(v)"), Lemma 5.3's proof doesn't say so either. The argument shows that q − 1 is an exponent of v′, which gives lde₂(v′) < lde₂(v) only when q = lde₂(v). For example, writing v = (½, ½, ½, ½) as (2, 2, 2, 2)/2² gives no odd entries, so no generators are applied, and lde₂(v′) = lde₂(v) = 1.
  - The Lean proof takes q = lde₂(v) ≥ 1. (Agreed 2026-12-02.)
- **Lemma 5.12, proof: "(mod 2)" should be "(mod √2)".** The statement says that if u₁ ≡ u₂ (mod 2), then H(u₁, u₂)ᵀ = (u₁′, u₂′)ᵀ with u₁′ ≡ u₂′ ≡ 0 (mod √2). The proof instead ends with "for some u₁′ ≡ u₂′ ≡ 0 (mod 2)". That is false: u₁ = u₂ = 1 gives H(1, 1)ᵀ = (√2, 0)ᵀ, and √2 ≢ 0 (mod 2), since √2 = 2t would need t = 1/√2 ∉ ℤ[√2]. The statement's "mod √2" is correct, and the Lean proof proves the statement as written. (Agreed 2026-12-02.)
- **Lemma 5.13, proof: q is not tied to lde_√2(v).** The proof begins "Write v as v = u/√2^q where u ∈ ℤ[√2] and q > 0", without saying q = lde_√2(v); this is the same gap as in Lemma 5.3. The argument shows that q − 1 is a √2-denominator exponent of v′, which lowers lde_√2 only when q = lde_√2(v). For example, v = (1, 1)/√2 has lde_√2(v) = 1. Written instead with q = 2 as v = (√2, √2)/√2², every entry has even first coordinate, so no pairs are formed, no generators are applied, and lde_√2 does not decrease. The Lean proof takes q = lde_√2(v). (Agreed 2026-12-02.)
- **Lemma 5.13, proof: the scope of Σ in the displayed equation.** The paper writes "2^q = Σ x_j² + 2y_j² + x_jy_j2√2". As typeset, the Σ covers only x_j². What is meant is 2^q = Σ_j (x_j² + 2y_j² + 2√2·x_jy_j), and the Lean proof uses that. (Agreed 2026-12-02.)
- **Lemma 5.18, proof: "(−2)^q = Σ u_j†u_j" should be 2^q.** From v = u/(i√2)^q and v†v = 1 we get Σ u_j†u_j = ((i√2)^q)†(i√2)^q = 2^q, since (i√2)†(i√2) = 2. The paper's (−2)^q = (i√2)^{2q} leaves out the complex conjugate. The argument only uses that the sum is ≡ 0 (mod 2), which holds either way. The Lean proof uses 2^q. (Agreed 2026-12-03.)
- **Lemma 5.18, proof: q is not tied to lde_{i√2}(v).** The proof begins "Write v as v = u/i√2^q where u ∈ ℤ[i√2] and q > 0", without saying q = lde_{i√2}(v); this is the same gap as in Lemmas 5.3 and 5.13. The argument shows that q − 1 is an i√2-denominator exponent of v′, which lowers lde_{i√2} only when q = lde_{i√2}(v). For example, v = (1, 1)/(i√2) has lde_{i√2}(v) = 1. Written instead with q = 2 as v = (i√2, i√2)/(i√2)², every entry has u_j†u_j = 2 ≡ 0 (mod 2), so no pairs are formed, no generators are applied, and lde_{i√2} does not decrease. The Lean proof takes q = lde_{i√2}(v). (Agreed 2026-12-03.)
- **Lemma 5.23, proof: "u₁, u₂ ∈ ℤ" should be ℤ[i].** The proof says "Hence, given u₁, u₂ ∈ ℤ such that u₁² ≡ u₂² ≡ 1 (mod 2), we can find m₁ and m₂ …", but the lemma is about u₁, u₂ ∈ ℤ[i]. The Lean lemma follows the statement (ℤ[i]). (Agreed 2026-12-02.)
- **Lemma 5.24, proof: "q > 1" should be q ≥ 1, and q should be lde_{(1+i)}(v).** The proof begins "Write v as v = u/(1+i)^q where u ∈ ℤ[i] and q > 1". These are the same two problems as in Lemma 5.3.
  - **q > 1 leaves out lde_{(1+i)}(v) = 1.** The lemma's hypothesis lde_{(1+i)}(v) > 0 allows lde_{(1+i)}(v) = 1. For example, v = (1, 1)/(1+i) is a unit vector over D[i] with lde_{(1+i)}(v) = 1. The argument works for q = 1, since Σu_j†u_j = 2^q is still even.
  - **q is never tied to lde_{(1+i)}(v).** The argument shows that q − 1 is an exponent of v′, which lowers lde_{(1+i)} only when q = lde_{(1+i)}(v).
  - The Lean proof takes q = lde_{(1+i)}(v) ≥ 1. (Agreed 2026-12-02.)
- **§5.4 and Lemma 5.29: "√2 ∉ ℤ[i]" is not enough.** §5.4 says that, for the √2-denominator exponents of form (12), "we make use of the fact that √2 ∉ ℤ[i]", and Lemma 5.29's proof refers to Lemma 5.7, which ends "since V ≠ 0 and √2 ∉ ℤ". The argument needs more: that 2^m √2 · a ∉ ℤ[i] for every nonzero a ∈ ℤ[i]. That does not follow from √2 ∉ ℤ[i] alone; compare ½ ∉ ℤ while ½ · 2 ∈ ℤ. It does follow from √2 being irrational: if 2^m √2 (x + yi) = c + di with x ≠ 0, then √2 = c/(2^m x) is rational, and similarly with y. The Lean proof uses the irrationality of √2. Lemma 5.7 has the same gap with ℤ in place of ℤ[i]. (Agreed 2026-12-03.)
