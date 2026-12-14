# Summary of FINDINGS.md

One line per entry; closely related entries share a line. Each tag links to the full entry in
[FINDINGS.md](FINDINGS.md), which gives the details, counterexamples and the arguments we used.

Each entry has a tag: D for deviations, P for omitted proofs, I for issues in the paper. 

## Issues in the paper

### Statements that do not hold as written

- [I1](FINDINGS.md#i1) §1 ancilla-free Corollary: det V = 1 cannot be dropped for n < 4 in (ii) with n = 2, 3 (diag(i, 1, …, 1)), nor in either part for n = 0.
- [I2](FINDINGS.md#i2) Def 3.7: the indices a₁, …, aₙ are not required to be distinct. But they must be.
- [I4](FINDINGS.md#i4) Cor 4.3: can fail when W_[a] is only 2^m × 2^m (n = 0); the proof covers
  size 2^{n+m} with n ≥ 1.
- [I6](FINDINGS.md#i6) Prop 4.4: false for (−1)_[a] on 0 qubits.
- [I10](FINDINGS.md#i10) Cor 5.6 and §1 Theorem* (i): a single ancilla does not suffice for n = 0
  (V = [−1]); two do.
- [I13](FINDINGS.md#i13) Remark after Lemma 5.8: false unless q = lde_√2(v), e.g. v = (2, 2)/√2³.

### Proof steps that do not work as written

- [I3](FINDINGS.md#i3) Prop 4.2: for m = 0 and n ≥ 3 the proof does not justify building CⁿX (no
  wire is left as its dirty ancilla); a different circuit works.
- [I7](FINDINGS.md#i7) Prop 4.6: the CS circuit as drawn gives CS†. Swapping S and S† gives CS.
- [I9](FINDINGS.md#i9), [I17](FINDINGS.md#i17), [I20](FINDINGS.md#i20), [I23](FINDINGS.md#i23)
  Lemmas 5.3, 5.13, 5.18, 5.24: q is not tied to the least denominator exponent. In 5.3 and
  5.24, "q > 1" leaves out q = 1.
- [I11](FINDINGS.md#i11) Lemma 5.8, base case: the X gates are 0-indexed, can be X_[a,a], and
  the first swap can move the other entry.
- [I12](FINDINGS.md#i12) Lemma 5.8: "2^q = 4^{q′}" is false for odd q; 4 ∣ 2^q is enough.
- [I14](FINDINGS.md#i14) Lemma 5.9: the unit condition does not give "one additional ±(1/√2)
  entry" (6 × 6 counterexample); one extra step using Lemma 5.4 fills the gap.
- [I21](FINDINGS.md#i21) Cor 5.22: "G₁⋯G_ℓ v = iᵐ e_j" can only be ±e_j over D[i√2].
- [I24](FINDINGS.md#i24) Lemmas 5.7, 5.29 and §5.4: √2 ∉ ℤ (resp. ℤ[i]) is not enough; the
  argument needs √2 irrational.
- [I25](FINDINGS.md#i25) Appendix A.1: the XZ circuit as drawn gives ZX (and XZ = (ZX)³).

### Typos and small issues

- [I5](FINDINGS.md#i5) Props 4.4–4.9: indices are "distinct elements of [n]", while n counts
  qubits and the matrices are 2ⁿ × 2ⁿ; Cor 4.7 also has ωI_n.
- [I8](FINDINGS.md#i8) Prop 4.9: "(ZXF)^2" is missing "= I".
- [I15](FINDINGS.md#i15) Lemma 5.9, n = 1: "V = 1", while V = −1 is also possible.
- [I16](FINDINGS.md#i16) Lemma 5.12: the proof ends with "(mod 2)", while the statement has
  (mod √2).
- [I18](FINDINGS.md#i18) Lemma 5.13: the Σ covers only x_j², not x_j² + 2y_j² + 2√2·x_jy_j.
- [I19](FINDINGS.md#i19) Lemma 5.18: "(−2)^q", while Σ u_j†u_j = 2^q.
- [I22](FINDINGS.md#i22) Lemma 5.23: "u₁, u₂ ∈ ℤ", while the lemma is about ℤ[i].

## Proofs not given in the paper

- [P1](FINDINGS.md#p1) Cor 4.5: from Prop 4.4, since H ⊗ H is H on each of its wires.
- [P2](FINDINGS.md#p2) Lemma 5.14, Thm 5.15: vector induction as in Lemma 5.4, column recursion
  as in Thm 5.5; the base case uses that √2 is irrational; no n < 4 split.
- [P3](FINDINGS.md#p3) Lemma 5.19, Thm 5.20: vector induction as in Lemma 5.4, column recursion
  as in Thm 5.5; no n < 4 split.
- [P4](FINDINGS.md#p4) Lemma 5.25, Thm 5.26: vector induction as in Lemma 5.4, column recursion
  as in Thm 5.5; the base case is iᵐ e_{j′}, cleared by i_[j′] applied 3m times.
- [P5](FINDINGS.md#p5) Lemma 5.29: as Lemma 5.7.
- [P6](FINDINGS.md#p6) Cors 5.6, 5.11, 5.16, 5.21, 5.27, 5.31 and §1: gate entries stay in the
  ring (in 5.11 and 5.31, in the form (1/√2)^q W with one common q); a generator's inverse is a
  power of it (orders 2, 4 and 8).
- [P7](FINDINGS.md#p7) §1 ancilla-free Corollary: dropping det V = 1 holds for (i) with
  1 ≤ n ≤ 3 and for (ii) with n = 1.
- [P8](FINDINGS.md#p8) Prop A.9, n = 2: no two-level ωSH or ωHS is Clifford.

## Choices made in the formalization

- [D1](FINDINGS.md#d1) [n] is indexed from 0.
- [D2](FINDINGS.md#d2) Lemma 5.9: the induction step does not need Lemma 5.7.
- [D3](FINDINGS.md#d3) Cor 4.5, Props 4.6, 4.8, 4.9 on 0 qubits: −I = ZXZX and iI = XSXS (the
  paper gives no circuit).
- [D4](FINDINGS.md#d4) Cors 5.22, 5.28 ("if"): Thms 5.20 and 5.26 are reused instead of rerunning
  the column reduction.
- [D5](FINDINGS.md#d5) Prop 3.4: "R/(r) = {…}" is read as a complete set of residues.
- [D6](FINDINGS.md#d6) Prop 4.1, [GS13]: permutation matrices as products of two-level X are
  proved with transpositions, not with the Giles–Selinger algorithm.
