import RestrictedCliffordT.Solution.Rings

/-!
# Denominator exponents (machine-checked)

Definition 3.8 for vectors and p = 2, and the arithmetic of sums of squares used in §5.1.
-/

open Matrix
open scoped Kronecker

namespace Sol

/-! ## Denominator exponents (Def 3.8) -/

/-- Def 3.8 (p. 6), for vectors and p = 2: `q` is a 2-denominator exponent of `v`. -/
def IsDenomExp {n : ℕ} (v : Fin n → ℂ) (q : ℕ) : Prop :=
  ∀ i, ∃ z : ℤ, (2 : ℂ) ^ q * v i = z

/-- Def 3.8 (p. 6), for vectors: the least 2-denominator exponent `lde₂(v)`. -/
noncomputable def lde {n : ℕ} (v : Fin n → ℂ) : ℕ := sInf {q | IsDenomExp v q}

lemma exists_denomExp {n : ℕ} {v : Fin n → ℂ} (hv : ∀ i, v i ∈ D) : ∃ q, IsDenomExp v q := by
  have hv' : ∀ i, ∃ (u : ℤ) (q : ℕ), (u : ℂ) / 2 ^ q = v i := hv
  choose u p hup using hv'
  refine ⟨Finset.univ.sup p, fun i => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d, Finset.univ.sup p = p i + d :=
    ⟨_, (Nat.add_sub_cancel' (Finset.le_sup (Finset.mem_univ i))).symm⟩
  refine ⟨u i * 2 ^ d, ?_⟩
  rw [hd, ← hup i, pow_add]
  push_cast
  field_simp

lemma lde_spec {n : ℕ} {v : Fin n → ℂ} (hv : ∀ i, v i ∈ D) : IsDenomExp v (lde v) := by
  obtain ⟨q, hq⟩ := exists_denomExp hv
  exact Nat.sInf_mem (s := {q | IsDenomExp v q}) ⟨q, hq⟩

lemma lde_le {n : ℕ} {v : Fin n → ℂ} {q : ℕ} (h : IsDenomExp v q) : lde v ≤ q :=
  Nat.sInf_le (s := {q | IsDenomExp v q}) h

lemma exists_int_repr {n : ℕ} {v : Fin n → ℂ} (hv : ∀ i, v i ∈ D) :
    ∃ u : Fin n → ℤ, ∀ i, (2 : ℂ) ^ lde v * v i = u i := by
  choose u hu using lde_spec hv
  exact ⟨u, hu⟩

lemma sum_sq_eq {n : ℕ} {v : Fin n → ℂ} (hv : ∀ i, v i ∈ D) (hunit : star v ⬝ᵥ v = 1)
    {q : ℕ} {u : Fin n → ℤ} (hu : ∀ i, (2 : ℂ) ^ q * v i = u i) : ∑ i, u i ^ 2 = 4 ^ q := by
  have hs : ∀ i, star (v i) = v i := fun i => D_star (hv i)
  have h1 : ∑ i, v i * v i = 1 := by
    rw [← hunit]
    simp only [dotProduct, Pi.star_apply, hs]
  have h2 : ((∑ i, u i ^ 2 : ℤ) : ℂ) = ((4 ^ q : ℤ) : ℂ) := by
    push_cast
    calc ∑ i, (u i : ℂ) ^ 2 = ∑ i, ((2 : ℂ) ^ q * v i) ^ 2 := by simp only [hu]
      _ = (2 ^ q) ^ 2 * ∑ i, v i * v i := by
        rw [Finset.mul_sum]
        congr 1
        funext i
        ring
      _ = 4 ^ q := by
        rw [h1, mul_one, ← pow_mul, mul_comm q 2, pow_mul]
        norm_num
  exact_mod_cast h2

lemma sq_emod_four (z : ℤ) : z ^ 2 % 4 = if Odd z then 1 else 0 := by
  split_ifs with h
  · exact Int.sq_emod_four_eq_one_of_odd h
  · obtain ⟨k, rfl⟩ := Int.not_odd_iff_even.1 h
    have : (k + k) ^ 2 = 4 * (k * k) := by ring
    rw [this, Int.mul_emod_right]

lemma sum_sq_emod_four {n : ℕ} (u : Fin n → ℤ) :
    (∑ i, u i ^ 2) % 4 = ((Finset.univ.filter (fun i => Odd (u i))).card : ℤ) % 4 := by
  rw [Finset.sum_int_mod, Finset.sum_congr rfl (fun i _ => sq_emod_four (u i)),
    Finset.sum_boole]

lemma odd_count_mod_four {n : ℕ} {v : Fin n → ℂ} (hv : ∀ i, v i ∈ D)
    (hunit : star v ⬝ᵥ v = 1) (hpos : 0 < lde v) {u : Fin n → ℤ}
    (hu : ∀ i, (2 : ℂ) ^ lde v * v i = u i) :
    ((Finset.univ.filter (fun i => Odd (u i))).card : ℤ) % 4 = 0 := by
  rw [← sum_sq_emod_four, sum_sq_eq hv hunit hu]
  obtain ⟨q, hq⟩ : ∃ q, lde v = q + 1 := ⟨lde v - 1, by omega⟩
  rw [hq, pow_succ, Int.mul_emod_left]

lemma int_unit_vec {n : ℕ} (u : Fin n → ℤ) (h : ∑ i, u i ^ 2 = 1) :
    ∃ j' : Fin n, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ u = Pi.single j' s := by
  obtain ⟨j', hj'⟩ : ∃ j', u j' ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    simp [hcon] at h
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => u i ^ 2) (Finset.mem_univ j')
  have hnn : 0 ≤ ∑ i ∈ Finset.univ.erase j', u i ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hpos : 1 ≤ u j' ^ 2 := by
    rcases lt_or_gt_of_ne hj' with hl | hl
    · have : u j' ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ u j' := by omega
      nlinarith
  have hsq1 : u j' ^ 2 = 1 := by linarith
  have hrest : ∑ i ∈ Finset.univ.erase j', u i ^ 2 = 0 := by linarith
  have hzero : ∀ i, i ≠ j' → u i = 0 := fun i hi => by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (u i))).1 hrest i
      (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩)
    exact (pow_eq_zero_iff two_ne_zero).1 this
  refine ⟨j', u j', ?_, ?_⟩
  · exact Int.eq_one_or_neg_one_of_mul_eq_one (show u j' * u j' = 1 by rw [← sq]; exact hsq1)
  · funext i
    by_cases hi : i = j'
    · subst hi
      simp
    · rw [hzero i hi, Pi.single_eq_of_ne hi]

end Sol
