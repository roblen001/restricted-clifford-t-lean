import RestrictedCliffordT.Solution.DICase

/-!
# §5.4: super-Gaussian Clifford+T operators (machine-checked)

Lemma 5.29 of the paper and the facts that the proof of Theorem 5.30 uses. Theorem 5.30
itself is in `RestrictedCliffordT/Solution.lean`, where Theorem 5.26 is available.
-/

open Matrix
open scoped Kronecker

namespace Sol

/-- √2 as a complex number, the same term as in the Spec statement of Theorem 5.30. -/
local notation "s2" => ((Real.sqrt 2 : ℝ) : ℂ)

/-! ## √2-denominator exponents over ℤ[i] (Def 3.8 with p = √2, R = ℤ[i]; form (12)) -/

/-- Def 3.8 (p. 6), p = √2 and R = ℤ[i]: `q` is a √2-denominator exponent of `V`. -/
def IsDenomExpSG {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℂ) (q : ℕ) : Prop :=
  ∀ i j, s2 ^ q * V i j ∈ ZI

/-- 2^m √2 a ∉ ℤ[i] for a nonzero a ∈ ℤ[i], since √2 is irrational ("√2 ∉ ℤ[i]"). -/
lemma pow_two_sqrt2_mul_notMem {m : ℕ} {a : ℂ} (ha : a ∈ ZI) (ha0 : a ≠ 0) :
    (2 : ℂ) ^ m * s2 * a ∉ ZI := by
  rintro ⟨c, d, hcd⟩
  obtain ⟨x, y, rfl⟩ := ha
  obtain ⟨R, hR, hr⟩ : ∃ R : ℝ, R = (2 : ℝ) ^ m * Real.sqrt 2 ∧ (2 : ℂ) ^ m * s2 = (R : ℂ) :=
    ⟨_, rfl, by push_cast; ring⟩
  rw [hr] at hcd
  have hre : (c : ℝ) = R * x := by
    simpa [Complex.re_ofReal_mul] using congrArg Complex.re hcd
  have him : (d : ℝ) = R * y := by
    simpa [Complex.im_ofReal_mul] using congrArg Complex.im hcd
  rw [hR] at hre him
  have hpow : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero
  apply irrational_sqrt_two
  by_cases hx : x = 0
  · have hy : y ≠ 0 := by
      rintro rfl
      apply ha0
      simp [hx]
    have hden : (2 : ℝ) ^ m * (y : ℝ) ≠ 0 := mul_ne_zero hpow (Int.cast_ne_zero.2 hy)
    have h : Real.sqrt 2 = d / ((2 : ℝ) ^ m * y) := by
      rw [eq_div_iff hden]
      linear_combination -him
    refine ⟨(d : ℚ) / (2 ^ m * y), ?_⟩
    push_cast
    exact h.symm
  · have hden : (2 : ℝ) ^ m * (x : ℝ) ≠ 0 := mul_ne_zero hpow (Int.cast_ne_zero.2 hx)
    have h : Real.sqrt 2 = c / ((2 : ℝ) ^ m * x) := by
      rw [eq_div_iff hden]
      linear_combination -hre
    refine ⟨(c : ℚ) / (2 ^ m * x), ?_⟩
    push_cast
    exact h.symm

/-! ## Lemma 5.29 -/

/-- Lemma 5.29 (p. 16). "Similar to the proof of Lemma 5.7": if q < q′ are exponents of
different parity, then √2^{q′} V = 2^k √2 · √2^q V. That is impossible at a nonzero entry:
2^k √2 a ∉ ℤ[i] for a nonzero a ∈ ℤ[i], since √2 is irrational. "√2 ∉ ℤ[i]" alone is not
enough (FINDINGS.md, I24). V is any m × n matrix, as in Lemma 5.7. -/
theorem lemma_5_29 {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℂ) (hV0 : V ≠ 0) {q q' : ℕ}
    (hq : IsDenomExpSG V q) (hq' : IsDenomExpSG V q') : q % 2 = q' % 2 := by
  suffices H : ∀ q q', q ≤ q' → IsDenomExpSG V q → IsDenomExpSG V q' → q % 2 = q' % 2 by
    rcases le_total q q' with h | h
    · exact H q q' h hq hq'
    · exact (H q' q h hq' hq).symm
  intro q q' hle hq hq'
  by_contra hne
  obtain ⟨m, hm⟩ : ∃ m, q' = q + 2 * m + 1 := ⟨(q' - q) / 2, by omega⟩
  obtain ⟨i, j, hij⟩ : ∃ i j, V i j ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hV0 (Matrix.ext fun i j => by simpa using h i j)
  have ha0 : s2 ^ q * V i j ≠ 0 := mul_ne_zero (pow_ne_zero _ sqrt2_ne_zero) hij
  apply pow_two_sqrt2_mul_notMem (m := m) (hq i j) ha0
  have e : s2 ^ q' * V i j = (2 : ℂ) ^ m * s2 * (s2 ^ q * V i j) := by
    rw [hm, pow_add, pow_add, pow_mul, sq, s2_mul_self, pow_one]
    ring
  rw [← e]
  exact hq' i j

/-! ## The two cases of the proof of Theorem 5.30 -/

/-- "If q is even": then V = W/√2^{2k} = W/2^k has entries in D[i]. -/
lemma superGaussian_even {n k : ℕ} {V W : Matrix (Fin n) (Fin n) ℂ} (hW : ∀ i j, W i j ∈ ZI)
    (hV : V = (1 / s2 ^ (2 * k)) • W) : ∀ i j, V i j ∈ DI := fun i j => by
  obtain ⟨x, y, hxy⟩ := hW i j
  have h2 : s2 ^ (2 * k) = 2 ^ k := by rw [pow_mul, sq, s2_mul_self]
  refine ⟨(x : ℂ) / 2 ^ k, ⟨x, k, rfl⟩, (y : ℂ) / 2 ^ k, ⟨y, k, rfl⟩, ?_⟩
  rw [hV, Matrix.smul_apply, smul_eq_mul, h2, ← hxy]
  ring

lemma omegaI_mul (n : ℕ) (V : Matrix (Fin n) (Fin n) ℂ) : omegaI n * V = omega • V := by
  rw [omegaI, smul_mul_assoc, one_mul]

/-- ω/√2^{2k+1} = (1+i)/√2^{2k+2} = (1+i)/2^{k+1}. -/
lemma omega_mul_inv_odd (k : ℕ) :
    omega * (1 / s2 ^ (2 * k + 1)) = (1 + Complex.I) / 2 ^ (k + 1) := by
  have hs : s2 * s2 ^ (2 * k + 1) = 2 ^ (k + 1) := by
    rw [← pow_succ', show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul, sq, s2_mul_self]
  rw [omega_eq_paper, div_mul_div_comm, mul_one, hs]

/-- "If q is odd, then (ωI_n)V is a matrix with entries in D[i]". -/
lemma superGaussian_odd {n k : ℕ} {V W : Matrix (Fin n) (Fin n) ℂ} (hW : ∀ i j, W i j ∈ ZI)
    (hV : V = (1 / s2 ^ (2 * k + 1)) • W) : ∀ i j, (omegaI n * V) i j ∈ DI := fun i j => by
  obtain ⟨x, y, hxy⟩ := hW i j
  refine ⟨((x - y : ℤ) : ℂ) / 2 ^ (k + 1), ⟨x - y, k + 1, rfl⟩,
    ((x + y : ℤ) : ℂ) / 2 ^ (k + 1), ⟨x + y, k + 1, rfl⟩, ?_⟩
  rw [omegaI_mul, Matrix.smul_apply, smul_eq_mul, hV, Matrix.smul_apply, smul_eq_mul,
    ← mul_assoc, omega_mul_inv_odd, ← hxy]
  push_cast
  linear_combination (-(y : ℂ) / 2 ^ (k + 1)) * Complex.I_mul_I

lemma omegaI_unitary (n : ℕ) : omegaI n ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff', omegaI, star_smul, star_one, smul_mul_smul_comm, star_omega_mul,
    one_mul, one_smul]

/-- The generator set (10) is contained in (13). -/
lemma generatorsDI_sub_superGaussian {n : ℕ} {G : Matrix (Fin n) (Fin n) ℂ}
    (hG : G ∈ generatorsDI n) : G ∈ generatorsSuperGaussian n := Or.inl hG

lemma omegaI_mem_superGaussian (n : ℕ) : omegaI n ∈ generatorsSuperGaussian n :=
  Or.inr (Set.mem_singleton _)

end Sol
