import RestrictedCliffordT.Solution.SuperGaussian

/-!
# §5.1.1: super-integral Clifford+T operators (machine-checked)

Lemmas 5.7 and 5.8 of the paper and the facts that the proof of Theorem 5.10 uses.
Theorem 5.10 itself is in `RestrictedCliffordT/Solution.lean`, where Theorem 5.5 is available.
-/

open Matrix
open scoped Kronecker

namespace Sol

/-- √2 as a complex number, the same term as in the Spec statement of Theorem 5.10. -/
local notation "s2" => ((Real.sqrt 2 : ℝ) : ℂ)

lemma Zint_sub_ZI {x : ℂ} (hx : x ∈ Zint) : x ∈ ZI := by
  obtain ⟨z, rfl⟩ := hx
  exact ⟨z, 0, by simp⟩

/-- The generator set (2) is contained in (5). -/
lemma dyadic_sub_superIntegral {n : ℕ} {G : Matrix (Fin n) (Fin n) ℂ}
    (hG : G ∈ generatorsDyadicRing n) : G ∈ generatorsSuperIntegral n := Or.inl hG

/-! ## √2-denominator exponents over ℤ (Def 3.8 with p = √2, R = ℤ; form (4)) -/

/-- Def 3.8 (p. 6), p = √2 and R = ℤ: `q` is a √2-denominator exponent of `V`. -/
def IsDenomExpSI {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (q : ℕ) : Prop :=
  ∀ i j, s2 ^ q * V i j ∈ Zint

/-! ## Lemma 5.7 -/

/-- Lemma 5.7 (p. 11). If q < q′ are exponents, then √2^{q′−q} W is an integer matrix, which
for q′ − q odd is impossible at a nonzero entry, since √2 is irrational. -/
theorem lemma_5_7 {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (hV0 : V ≠ 0) {q q' : ℕ}
    (hq : IsDenomExpSI V q) (hq' : IsDenomExpSI V q') : q % 2 = q' % 2 := by
  suffices H : ∀ q q', q ≤ q' → IsDenomExpSI V q → IsDenomExpSI V q' → q % 2 = q' % 2 by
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
  apply pow_two_sqrt2_mul_notMem (m := m) (Zint_sub_ZI (hq i j)) ha0
  have e : s2 ^ q' * V i j = (2 : ℂ) ^ m * s2 * (s2 ^ q * V i j) := by
    rw [hm, pow_add, pow_add, pow_mul, sq, s2_mul_self, pow_one]
    ring
  rw [← e]
  exact Zint_sub_ZI (hq' i j)

/-! ## Lemma 5.8 -/

lemma star_dot_intCast {n : ℕ} (u : Fin n → ℤ) :
    star (fun i => (u i : ℂ)) ⬝ᵥ (fun i => (u i : ℂ)) = ((∑ i, u i ^ 2 : ℤ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, star_intCast]
  push_cast
  exact Finset.sum_congr rfl fun i _ => (sq _).symm

/-- The unit condition for v = (1/√2)^q u: Σ u_k² = 2^q. -/
lemma sum_sq_sqrt2 {n q : ℕ} {u : Fin n → ℤ} {v : Fin n → ℂ}
    (hv : v = (1 / s2) ^ q • (fun i => (u i : ℂ))) (hunit : star v ⬝ᵥ v = 1) :
    ∑ i, u i ^ 2 = 2 ^ q := by
  have hs : star s2 = s2 := Complex.conj_ofReal _
  have hc : star ((1 / s2) ^ q) = (1 / s2) ^ q := by
    rw [star_pow, star_div₀, star_one, hs]
  have hcc : (1 / s2) ^ q * (1 / s2) ^ q = (1 / 2 : ℂ) ^ q := by
    rw [← mul_pow, div_mul_div_comm, one_mul, s2_mul_self]
  have h1 : star v ⬝ᵥ v = (1 / 2 : ℂ) ^ q * ((∑ i, u i ^ 2 : ℤ) : ℂ) := by
    rw [hv, star_smul, smul_dotProduct, dotProduct_smul, star_dot_intCast, hc, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, hcc]
  rw [hunit] at h1
  have h3 : (2 : ℂ) ^ q * (1 / 2) ^ q = 1 := by
    rw [← mul_pow]
    norm_num
  have h2 : ((∑ i, u i ^ 2 : ℤ) : ℂ) = (2 : ℂ) ^ q := by
    linear_combination (-(2 : ℂ) ^ q) * h1 + (-((∑ i, u i ^ 2 : ℤ) : ℂ)) * h3
  exact_mod_cast h2

/-- Integers with Σ u_k² = 2: two entries are ±1 and the others are 0. -/
lemma int_sum_sq_two {n : ℕ} (u : Fin n → ℤ) (h : ∑ i, u i ^ 2 = 2) :
    ∃ j j' : Fin n, j ≠ j' ∧ ∃ s s' : ℤ, (s = 1 ∨ s = -1) ∧ (s' = 1 ∨ s' = -1) ∧
      u = Pi.single j s + Pi.single j' s' := by
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    simp [hcon] at h
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => u i ^ 2) (Finset.mem_univ j)
  have hnn : 0 ≤ ∑ i ∈ Finset.univ.erase j, u i ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hle : u j ^ 2 ≤ 2 := by linarith
  have hb1 : u j ≤ 1 := by
    by_contra hc
    have h2 : 2 ≤ u j := by omega
    nlinarith
  have hb2 : -1 ≤ u j := by
    by_contra hc
    have h2 : u j ≤ -2 := by omega
    nlinarith
  have hs : u j = 1 ∨ u j = -1 := by omega
  have hsq1 : u j ^ 2 = 1 := by rcases hs with h' | h' <;> rw [h'] <;> norm_num
  obtain ⟨j', s', hs', hu'⟩ := int_unit_vec (fun i => if i = j then (0 : ℤ) else u i) (by
    show ∑ i, (if i = j then (0 : ℤ) else u i) ^ 2 = 1
    have e : ∀ i, (if i = j then (0 : ℤ) else u i) ^ 2 = u i ^ 2 - if i = j then u j ^ 2 else 0 :=
      fun i => by by_cases hi : i = j <;> simp [hi]
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_sub_distrib, h]
    simp [hsq1])
  have hjj : j ≠ j' := by
    intro e
    subst e
    have := congrFun hu' j
    simp at this
    rcases hs' with h' | h' <;> simp [h'] at this
  refine ⟨j, j', hjj, u j, s', hs, hs', ?_⟩
  funext i
  have hi' := congrFun hu' i
  by_cases hi : i = j
  · subst hi
    simp [hjj]
  · simp only [hi, ↓reduceIte] at hi'
    rw [Pi.add_apply, Pi.single_eq_of_ne hi, zero_add]
    exact hi'

/-- `(−1)_[j]` applied when s = −1, nothing when s = 1: multiplies entry j by s. -/
lemma exists_sign {n : ℕ} (j : Fin n) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∃ L : List (Matrix (Fin n) (Fin n) ℂ), (∀ G ∈ L, G ∈ generatorsDyadicRing n) ∧
      ∀ x : Fin n → ℂ, L.prod *ᵥ x = Function.update x j (s * x j) := by
  rcases hs with rfl | rfl
  · exact ⟨[], by simp, fun x => by simp⟩
  · refine ⟨[multiLevel negOne (pt j)], ?_, fun x => ?_⟩
    · intro G hG
      rw [List.mem_singleton.1 hG]
      exact Or.inl (Or.inl ⟨pt j, rfl⟩)
    · rw [List.prod_singleton, negOne_at_mulVec]
      simp

/-- `X_[a,b]` swaps the entries a and b; when a = b, nothing is applied (`X_[a,a]` is not a
generator). -/
lemma exists_swap {n : ℕ} (a b : Fin n) :
    ∃ L : List (Matrix (Fin n) (Fin n) ℂ), (∀ G ∈ L, G ∈ generatorsDyadicRing n) ∧
      ∀ x : Fin n → ℂ, L.prod *ᵥ x = x ∘ Equiv.swap a b := by
  by_cases hab : a = b
  · subst hab
    exact ⟨[], by simp, fun x => by simp⟩
  · refine ⟨[multiLevel X (pair a b hab)], ?_, fun x => ?_⟩
    · intro G hG
      rw [List.mem_singleton.1 hG]
      exact Or.inl (Or.inr ⟨_, rfl⟩)
    · rw [List.prod_singleton]
      funext i
      by_cases hia : i = a
      · subst hia
        rw [X_pair_fst, Function.comp_apply, Equiv.swap_apply_left]
      · by_cases hib : i = b
        · subst hib
          rw [X_pair_snd, Function.comp_apply, Equiv.swap_apply_right]
        · rw [X_pair_other _ _ _ _ hia hib, Function.comp_apply,
            Equiv.swap_apply_of_ne_of_ne hia hib]

lemma singles_comp_swap {n : ℕ} (a b j j' : Fin n) (c : ℂ) :
    (Pi.single j c + Pi.single j' c : Fin n → ℂ) ∘ Equiv.swap a b =
      (Pi.single (Equiv.swap a b j) c + Pi.single (Equiv.swap a b j') c : Fin n → ℂ) := by
  funext i
  simp only [Function.comp_apply, Pi.add_apply, Pi.single_apply, Equiv.swap_apply_eq_iff]

/-- The base case q = 1 of Lemma 5.8, for the integer vector u = √2 v: "since Σ u_k² = 2,
there exist j, j′ such that u_j = (−1)^{m_j} and u_{j′} = (−1)^{m_{j′}} and the other entries
of u are all 0". The signs are fixed with (−1)_[j] and (−1)_[j′], then X gates move j and j′
to the first two places. -/
lemma lemma_5_8_base {n : ℕ} (u : Fin n → ℤ) (h : ∑ i, u i ^ 2 = 2) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ), (∀ G ∈ Gs, G ∈ generatorsDyadicRing n) ∧
      Gs.prod *ᵥ (fun i => (u i : ℂ)) =
        fun i : Fin n => if (i : ℕ) < 2 then (1 : ℂ) else 0 := by
  obtain ⟨j, j', hjj, s, s', hs, hs', rfl⟩ := int_sum_sq_two u h
  have hn : 2 ≤ n := by
    have h1 := j.isLt
    have h2 := j'.isLt
    have h3 : (j : ℕ) ≠ j' := fun e => hjj (Fin.ext e)
    omega
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin n, (i0 : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨i1, hi1⟩ : ∃ i1 : Fin n, (i1 : ℕ) = 1 := ⟨⟨1, by omega⟩, rfl⟩
  have h01 : i0 ≠ i1 := fun e => by simp [Fin.ext_iff, hi0, hi1] at e
  have hss : (s : ℂ) * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hss' : (s' : ℂ) * s' = 1 := by rcases hs' with rfl | rfl <;> norm_num
  obtain ⟨L1, hL1, hL1x⟩ := exists_sign j hs
  obtain ⟨L2, hL2, hL2x⟩ := exists_sign j' hs'
  -- the first swap moves j to the first place and j′ to k
  obtain ⟨k, hk⟩ : ∃ k, k = Equiv.swap i0 j j' := ⟨_, rfl⟩
  have hk0 : k ≠ i0 := by
    intro e
    rw [e, eq_comm, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at hk
    exact hjj hk.symm
  obtain ⟨L3, hL3, hL3x⟩ := exists_swap i0 j
  obtain ⟨L4, hL4, hL4x⟩ := exists_swap i1 k
  refine ⟨L4 ++ L3 ++ L2 ++ L1, ?_, ?_⟩
  · intro G hG
    simp only [List.mem_append] at hG
    rcases hG with ((h | h) | h) | h
    exacts [hL4 G h, hL3 G h, hL2 G h, hL1 G h]
  · have e1 : L2.prod *ᵥ (L1.prod *ᵥ fun i => (((Pi.single j s + Pi.single j' s' : Fin n → ℤ)
        i : ℤ) : ℂ)) = Pi.single j 1 + Pi.single j' 1 := by
      rw [hL1x, hL2x]
      funext i
      by_cases hi : i = j
      · subst hi
        simp [Function.update_apply, Pi.single_apply, hjj, hss]
      · by_cases hi' : i = j'
        · subst hi'
          simp [Pi.single_apply, hi, hss']
        · simp [Function.update_apply, Pi.single_apply, hi, hi']
    have e2 : (Pi.single j 1 + Pi.single j' 1 : Fin n → ℂ) ∘ Equiv.swap i0 j =
        (Pi.single i0 1 + Pi.single k 1 : Fin n → ℂ) := by
      rw [singles_comp_swap, Equiv.swap_apply_right, ← hk]
    have e3 : (Pi.single i0 1 + Pi.single k 1 : Fin n → ℂ) ∘ Equiv.swap i1 k =
        (Pi.single i0 1 + Pi.single i1 1 : Fin n → ℂ) := by
      rw [singles_comp_swap, Equiv.swap_apply_of_ne_of_ne h01 (Ne.symm hk0),
        Equiv.swap_apply_right]
    have e4 : (Pi.single i0 1 + Pi.single i1 1 : Fin n → ℂ) =
        fun i : Fin n => if (i : ℕ) < 2 then (1 : ℂ) else 0 := by
      funext i
      simp only [Pi.add_apply, Pi.single_apply, Fin.ext_iff, hi0, hi1]
      by_cases h0 : (i : ℕ) = 0
      · simp [h0]
      · by_cases h1 : (i : ℕ) = 1
        · simp [h1]
        · have h2 : ¬ (i : ℕ) < 2 := by omega
          simp [h0, h1, h2]
    simp only [List.prod_append, ← mulVec_mulVec]
    rw [e1, hL3x, e2, hL4x, e3, e4]

/-- Lemma 5.8 for the integer vector u = √2^q v, with q = 2k + 1 and generators from (2):
the target (1/√2)(1, 1, 0, …, 0) becomes 2^k (1, 1, 0, …, 0). By induction on q: the base
case is `lemma_5_8_base`; for q ≥ 3 the odd entries are grouped in sets of 4 and Lemma 5.2
is applied to each set (`group_reduce`), which lowers q by 2. -/
lemma lemma_5_8_int {n : ℕ} (k : ℕ) : ∀ u : Fin n → ℤ, ∑ i, u i ^ 2 = 2 ^ (2 * k + 1) →
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ), (∀ G ∈ Gs, G ∈ generatorsDyadicRing n) ∧
      Gs.prod *ᵥ (fun i => (u i : ℂ)) =
        (2 : ℂ) ^ k • fun i : Fin n => if (i : ℕ) < 2 then (1 : ℂ) else 0 := by
  induction k with
  | zero =>
    intro u hu
    obtain ⟨Gs, hGs, h⟩ := lemma_5_8_base u (by simpa using hu)
    exact ⟨Gs, hGs, by rw [h, pow_zero, one_smul]⟩
  | succ k ih =>
    intro u hu
    -- "the number of u_k² ≡ 1 (mod 4) is congruent to 0 modulo 4", since 4 ∣ 2^q
    have hcount : ((Finset.univ.filter (fun i => Odd (u i))).card : ℤ) % 4 = 0 := by
      rw [← sum_sq_emod_four, hu]
      exact Int.emod_eq_zero_of_dvd ⟨2 ^ (2 * k + 1), by ring⟩
    obtain ⟨m, hm⟩ : ∃ m, (Finset.univ.filter (fun i => Odd (u i))).card = 4 * m :=
      ⟨(Finset.univ.filter (fun i => Odd (u i))).card / 4, by omega⟩
    obtain ⟨Gs1, hGs1, w, hw, hGs1w⟩ := group_reduce m u hm
    have hw2 : ∀ i, ∃ r, w i = r + r := fun i => hw i
    choose w' hw' using hw2
    have hnorm : ∑ i, w i ^ 2 = ∑ i, u i ^ 2 := by
      have := unit_preserved (list_prod_unitary hGs1) (fun i => (u i : ℂ))
      rw [hGs1w, star_dot_intCast, star_dot_intCast] at this
      exact_mod_cast this
    have hw'sum : ∑ i, w' i ^ 2 = 2 ^ (2 * k + 1) := by
      have h4 : ∑ i, w i ^ 2 = 4 * ∑ i, w' i ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hw' i]; ring
      rw [hnorm, hu, show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, pow_add] at h4
      linarith
    obtain ⟨Gs2, hGs2, h2⟩ := ih w' hw'sum
    refine ⟨Gs2 ++ Gs1, fun G hG => ?_, ?_⟩
    · rcases List.mem_append.1 hG with h | h
      · exact hGs2 G h
      · exact hGs1 G h
    · have hww : (fun i => (w i : ℂ)) = (2 : ℂ) • fun i => (w' i : ℂ) := by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, hw' i]
        push_cast
        ring
      rw [List.prod_append, ← mulVec_mulVec, hGs1w, hww, mulVec_smul, h2, smul_smul, pow_succ']

/-- Lemma 5.8 (p. 11). The generators used are all from (2), which is contained in (5). -/
theorem lemma_5_8 {n : ℕ} (v : Fin n → ℂ) (hunit : star v ⬝ᵥ v = 1) {q : ℕ} (hq : Odd q)
    (u : Fin n → ℤ) (hv : v = (1 / s2) ^ q • (fun i => (u i : ℂ))) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ), (∀ G ∈ Gs, G ∈ generatorsSuperIntegral n) ∧
      Gs.prod *ᵥ v = (1 / s2) • fun i : Fin n => if (i : ℕ) < 2 then (1 : ℂ) else 0 := by
  obtain ⟨k, rfl⟩ := hq
  obtain ⟨Gs, hGs, h⟩ := lemma_5_8_int k u (sum_sq_sqrt2 hv hunit)
  refine ⟨Gs, fun G hG => dyadic_sub_superIntegral (hGs G hG), ?_⟩
  rw [hv, mulVec_smul, h, smul_smul]
  congr 1
  -- (1/√2)^{2k+1} · 2^k = 1/√2
  rw [pow_succ, pow_mul, div_pow, one_pow, sq, s2_mul_self, mul_right_comm, ← mul_pow]
  norm_num

end Sol
