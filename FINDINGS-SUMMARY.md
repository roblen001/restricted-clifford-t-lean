# Summary of FINDINGS.md

One line per entry. Each tag links to the full entry in [FINDINGS.md](FINDINGS.md), which gives
the details, counterexamples and the arguments we used.

## Issues in the paper

### Statements that do not hold as written

- [I1](FINDINGS.md#i1) §1 ancilla-free Corollary: det V = 1 cannot be dropped for n < 4 in (ii)
  with n = 2, 3 (diag(i, 1, …, 1)), nor for n = 0.
- [I2](FINDINGS.md#i2) Def 3.7: the indices a₁, …, aₙ are not required to be distinct.
- [I4](FINDINGS.md#i4) Cor 4.3: can fail when W_[a] is only 2^m × 2^m (n = 0); the proof covers
  size 2^{n+m} with n ≥ 1.
- [I5](FINDINGS.md#i5) Prop 4.4: false for (−1)_[a] on 0 qubits.
- [I9](FINDINGS.md#i9) Cor 5.6 and §1 Theorem* (i): a single ancilla does not suffice for n = 0
  (V = [−1]); two do.
- [I12](FINDINGS.md#i12) Remark after Lemma 5.8: false unless q = lde_√2(v), e.g. v = (2, 2)/√2³.

### Proof steps that do not work as written

- [I3](FINDINGS.md#i3) Prop 4.2: the circuit fails for m = 0 (no wire is left as the dirty
  ancilla); a different circuit works.
- [I6](FINDINGS.md#i6) Prop 4.6: the CS circuit as drawn gives CS†. Swapping S and S† gives CS.
- [I8](FINDINGS.md#i8), [I16](FINDINGS.md#i16), [I19](FINDINGS.md#i19), [I22](FINDINGS.md#i22)
  Lemmas 5.3, 5.13, 5.18, 5.24: q is not tied to the least denominator exponent. In 5.3 and
  5.24, "q > 1" leaves out q = 1.
- [I10](FINDINGS.md#i10) Lemma 5.8, base case: the X gates are 0-indexed, can be X_[a,a], and
  the first swap can move the other entry.
- [I11](FINDINGS.md#i11) Lemma 5.8: "2^q = 4^{q′}" is false for odd q; 4 ∣ 2^q is enough.
- [I13](FINDINGS.md#i13) Lemma 5.9: the unit condition does not give "one additional ±(1/√2)
  entry" (6 × 6 counterexample); one extra step using Lemma 5.4 fills the gap.
- [I20](FINDINGS.md#i20) Cor 5.22: "G₁⋯G_ℓ v = iᵐ e_j" can only be ±e_j over D[i√2].
- [I23](FINDINGS.md#i23) Lemmas 5.7, 5.29 and §5.4: √2 ∉ ℤ (resp. ℤ[i]) is not enough; the
  argument needs √2 irrational.
- [I24](FINDINGS.md#i24) Appendix A.1: the XZ circuit as drawn gives ZX (and XZ = (ZX)³).

### Slips in the text

- [I7](FINDINGS.md#i7) Prop 4.9: "(ZXF)^2" is missing "= I".
- [I14](FINDINGS.md#i14) Lemma 5.9, n = 1: "V = 1", while V = −1 is also possible.
- [I15](FINDINGS.md#i15) Lemma 5.12: the proof ends with "(mod 2)", while the statement has
  (mod √2).
- [I17](FINDINGS.md#i17) Lemma 5.13: the Σ covers only x_j², not x_j² + 2y_j² + 2√2·x_jy_j.
- [I18](FINDINGS.md#i18) Lemma 5.18: "(−2)^q", while Σ u_j†u_j = 2^q.
- [I21](FINDINGS.md#i21) Lemma 5.23: "u₁, u₂ ∈ ℤ", while the lemma is about ℤ[i].

## Proofs not given in the paper

- [P1](FINDINGS.md#p1) Cor 4.5: from Prop 4.4, since H ⊗ H is H on each of its wires.
- [P2](FINDINGS.md#p2) Lemma 5.14, Thm 5.15: as Lemma 5.4; the base case uses that √2 is
  irrational; no n < 4 split.
- [P3](FINDINGS.md#p3) Lemma 5.19, Thm 5.20: as Lemma 5.4; no n < 4 split.
- [P4](FINDINGS.md#p4) Lemma 5.25, Thm 5.26: as Lemma 5.4; the base case is iᵐ e_j, cleared by
  i_[j′] applied 3m times.
- [P5](FINDINGS.md#p5) Lemma 5.29: as Lemma 5.7.
- [P6](FINDINGS.md#p6) Cors 5.6, 5.11, 5.16, 5.21, 5.27, 5.31 and §1: gate entries stay in the
  ring; a generator's inverse is a power of it (orders 2, 4, 8, 24).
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
