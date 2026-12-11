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
def IsDenomExpSI {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℂ) (q : ℕ) : Prop :=
  ∀ i j, s2 ^ q * V i j ∈ Zint

/-! ## Lemma 5.7 -/

/-- Lemma 5.7 (p. 11). If q < q′ are exponents, then √2^{q′−q} W is an integer matrix, which
for q′ − q odd is impossible at a nonzero entry, since √2 is irrational. V is any m × n matrix:
the paper also applies the lemma to a column of a matrix, in the proof of Lemma 5.9. -/
theorem lemma_5_7 {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℂ) (hV0 : V ≠ 0) {q q' : ℕ}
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

/-- Lemma 5.8 with the generators from (2), as the proof gives it. -/
lemma lemma_5_8_D {n : ℕ} (v : Fin n → ℂ) (hunit : star v ⬝ᵥ v = 1) {q : ℕ} (hq : Odd q)
    (u : Fin n → ℤ) (hv : v = (1 / s2) ^ q • (fun i => (u i : ℂ))) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ), (∀ G ∈ Gs, G ∈ generatorsDyadicRing n) ∧
      Gs.prod *ᵥ v = (1 / s2) • fun i : Fin n => if (i : ℕ) < 2 then (1 : ℂ) else 0 := by
  obtain ⟨k, rfl⟩ := hq
  obtain ⟨Gs, hGs, h⟩ := lemma_5_8_int k u (sum_sq_sqrt2 hv hunit)
  refine ⟨Gs, hGs, ?_⟩
  rw [hv, mulVec_smul, h, smul_smul]
  congr 1
  -- (1/√2)^{2k+1} · 2^k = 1/√2
  rw [pow_succ, pow_mul, div_pow, one_pow, sq, s2_mul_self, mul_right_comm, ← mul_pow]
  norm_num

/-- Lemma 5.8 (p. 11). The generators used are all from (2), which is contained in (5). -/
theorem lemma_5_8 {n : ℕ} (v : Fin n → ℂ) (hunit : star v ⬝ᵥ v = 1) {q : ℕ} (hq : Odd q)
    (u : Fin n → ℤ) (hv : v = (1 / s2) ^ q • (fun i => (u i : ℂ))) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ), (∀ G ∈ Gs, G ∈ generatorsSuperIntegral n) ∧
      Gs.prod *ᵥ v = (1 / s2) • fun i : Fin n => if (i : ℕ) < 2 then (1 : ℂ) else 0 := by
  obtain ⟨Gs, hGs, h⟩ := lemma_5_8_D v hunit hq u hv
  exact ⟨Gs, fun G hG => dyadic_sub_superIntegral (hGs G hG), h⟩

/-! ## Lemma 5.9 -/

lemma star_s2 : star s2 = s2 := Complex.conj_ofReal _

lemma Zint_intCast (z : ℤ) : (z : ℂ) ∈ Zint := ⟨z, rfl⟩

lemma Zint_zero : (0 : ℂ) ∈ Zint := ⟨0, by simp⟩

lemma Zint_add {x y : ℂ} (hx : x ∈ Zint) (hy : y ∈ Zint) : x + y ∈ Zint := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, by push_cast; ring⟩

lemma Zint_mul {x y : ℂ} (hx : x ∈ Zint) (hy : y ∈ Zint) : x * y ∈ Zint := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a * b, by push_cast; ring⟩

lemma Zint_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ s, f i ∈ Zint) :
    ∑ i ∈ s, f i ∈ Zint :=
  Finset.sum_induction f (· ∈ Zint) (fun _ _ => Zint_add) Zint_zero h

/-- The entries of a matrix over D have a common 2-denominator exponent. -/
lemma MatD_common {n : ℕ} {G : Matrix (Fin n) (Fin n) ℂ} (hG : MatD G) :
    ∃ r : ℕ, ∀ i k, ∃ z : ℤ, (2 : ℂ) ^ r * G i k = z := by
  have hG' : ∀ p : Fin n × Fin n, ∃ (u : ℤ) (e : ℕ), (u : ℂ) / 2 ^ e = G p.1 p.2 :=
    fun p => hG p.1 p.2
  choose u e hue using hG'
  refine ⟨Finset.univ.sup e, fun i k => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d, Finset.univ.sup e = e (i, k) + d :=
    ⟨_, (Nat.add_sub_cancel' (Finset.le_sup (Finset.mem_univ (i, k)))).symm⟩
  refine ⟨u (i, k) * 2 ^ d, ?_⟩
  rw [hd, ← hue (i, k), pow_add]
  push_cast
  field_simp

/-- Multiplying on the left by a matrix over D keeps the form W/√2^q and the parity of q. -/
lemma SI_mul_left {n q : ℕ} {G V : Matrix (Fin n) (Fin n) ℂ} (hG : MatD G)
    (hV : IsDenomExpSI V q) : ∃ r, IsDenomExpSI (G * V) (q + 2 * r) := by
  obtain ⟨r, hr⟩ := MatD_common hG
  refine ⟨r, fun i j => ?_⟩
  have e : s2 ^ (q + 2 * r) * (G * V) i j = ∑ k, ((2 : ℂ) ^ r * G i k) * (s2 ^ q * V k j) := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add, pow_mul, sq, s2_mul_self]
    ring
  rw [e]
  exact Zint_sum _ _ fun k _ => by
    obtain ⟨z, hz⟩ := hr i k
    rw [hz]
    exact Zint_mul (Zint_intCast z) (hV k j)

/-- Multiplying on the right by a matrix over D keeps the form W/√2^q and the parity of q. -/
lemma SI_mul_right {n q : ℕ} {G V : Matrix (Fin n) (Fin n) ℂ} (hG : MatD G)
    (hV : IsDenomExpSI V q) : ∃ r, IsDenomExpSI (V * G) (q + 2 * r) := by
  obtain ⟨r, hr⟩ := MatD_common hG
  refine ⟨r, fun i j => ?_⟩
  have e : s2 ^ (q + 2 * r) * (V * G) i j = ∑ k, (s2 ^ q * V i k) * ((2 : ℂ) ^ r * G k j) := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add, pow_mul, sq, s2_mul_self]
    ring
  rw [e]
  exact Zint_sum _ _ fun k _ => by
    obtain ⟨z, hz⟩ := hr k j
    rw [hz]
    exact Zint_mul (hV i k) (Zint_intCast z)

/-- The columns of a unitary matrix are unit vectors. -/
lemma col_unit {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ} (hV : V ∈ unitaryGroup (Fin n) ℂ)
    (j : Fin n) : star (fun i => V i j) ⬝ᵥ (fun i => V i j) = 1 := by
  have h := congrFun (congrFun ((mem_unitaryGroup_iff').1 hV) j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  rw [← h]
  simp only [dotProduct, Pi.star_apply, Matrix.star_apply]

/-- The rows of a unitary matrix are unit vectors. -/
lemma row_unit {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ} (hV : V ∈ unitaryGroup (Fin n) ℂ)
    (i : Fin n) : ∑ j, V i j * star (V i j) = 1 := by
  have h := congrFun (congrFun ((mem_unitaryGroup_iff).1 hV) i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  rw [← h]
  simp only [Matrix.star_apply]

/-- The base case n = 1 of Lemma 5.9: "the only possibility is V = ±1", whose
√2-denominator exponent 0 is even, so by Lemma 5.7 V has no odd one. -/
lemma no_odd_SI_one (V : Matrix (Fin 1) (Fin 1) ℂ) (hV : V ∈ unitaryGroup (Fin 1) ℂ) {q : ℕ}
    (hq : Odd q) (hden : IsDenomExpSI V q) : False := by
  obtain ⟨z, hz⟩ := hden 0 0
  have hz' : (z : ℂ) = s2 ^ q * V 0 0 := hz
  have ha : V 0 0 = (z : ℂ) / s2 ^ q := by
    rw [eq_div_iff (pow_ne_zero _ sqrt2_ne_zero), mul_comm, hz']
  have hreal : star (V 0 0) = V 0 0 := by
    rw [ha, star_div₀, star_intCast, star_pow, star_s2]
  have hsq : V 0 0 * V 0 0 = 1 := by
    have h := col_unit hV 0
    simp only [dotProduct, Fin.sum_univ_one, Pi.star_apply, hreal] at h
    exact h
  have hpm : V 0 0 = 1 ∨ V 0 0 = -1 := mul_self_eq_one_iff.1 hsq
  have hV0 : V ≠ 0 := fun h => by
    have h00 : V 0 0 = 0 := by rw [h]; rfl
    rcases hpm with h1 | h1 <;> rw [h1] at h00 <;> norm_num at h00
  have h0 : IsDenomExpSI V 0 := fun i j => by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, pow_zero, one_mul]
    rcases hpm with h1 | h1
    · exact ⟨1, by rw [h1]; simp⟩
    · exact ⟨-1, by rw [h1]; simp⟩
  have := lemma_5_7 V hV0 h0 hden
  obtain ⟨k, rfl⟩ := hq
  omega

/-- The induction step n = m + 2 of Lemma 5.9. Step 1 and Step 3 are the paper's. Step 2
fills the gap in the paper's "it can then be observed from the unit condition on u₁ and u₂,
that they each have one additional ±(1/√2) entry": the unit condition alone does not give
this, so Lemma 5.4 is applied on the right to √2 times the rest of the first row. -/
lemma no_odd_SI_step {m : ℕ}
    (ih : ∀ V : Matrix (Fin m) (Fin m) ℂ, V ∈ unitaryGroup (Fin m) ℂ → ∀ {q : ℕ}, Odd q →
      IsDenomExpSI V q → False)
    (V : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℂ)
    (hV : V ∈ unitaryGroup (Fin (m + 1 + 1)) ℂ) {q : ℕ} (hq : Odd q)
    (hden : IsDenomExpSI V q) : False := by
  obtain ⟨t, rfl⟩ := hq
  have hstar_inv : star (1 / s2) = 1 / s2 := by rw [star_div₀, star_one, star_s2]
  have hhalf : 1 / s2 * (1 / s2) = 1 / 2 := by rw [div_mul_div_comm, one_mul, s2_mul_self]
  /- Step 1 (the paper's): by Lemma 5.8, G V has first column (1, 1, 0, …, 0)/√2. -/
  have hV' : ∀ i j, ∃ z : ℤ, (z : ℂ) = s2 ^ (2 * t + 1) * V i j := hden
  choose W hW using hV'
  have hv : (fun i => V i 0) = (1 / s2) ^ (2 * t + 1) • fun i => (W i 0 : ℂ) := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, hW, ← mul_assoc, ← mul_pow, one_div_mul_cancel sqrt2_ne_zero,
      one_pow, one_mul]
  obtain ⟨Gs, hGs, hGv⟩ := lemma_5_8_D (fun i => V i 0) (col_unit hV 0) ⟨t, rfl⟩
    (fun i => W i 0) hv
  obtain ⟨A, hA⟩ : ∃ A, A = Gs.prod * V := ⟨_, rfl⟩
  have hAu : A ∈ unitaryGroup (Fin (m + 1 + 1)) ℂ := by
    rw [hA]
    exact Submonoid.mul_mem _ (list_prod_unitary hGs) hV
  obtain ⟨r1, hAd⟩ := SI_mul_left (list_prod_D hGs) hden
  rw [← hA] at hAd
  have hA0 : ∀ i, A i 0 = if (i : ℕ) < 2 then 1 / s2 else 0 := fun i => by
    have h := congrFun hGv i
    rw [hA, Matrix.mul_apply]
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h
    exact h
  have hA00 : A 0 0 = 1 / s2 := by
    rw [hA0]
    split_ifs with h
    · rfl
    · simp at h
  have hA10 : A (Fin.succ 0) 0 = 1 / s2 := by
    rw [hA0]
    split_ifs with h
    · rfl
    · simp at h
  have hAk0 : ∀ k : Fin m, A k.succ.succ 0 = 0 := fun k => by
    rw [hA0]
    split_ifs with h
    · simp only [Fin.val_succ] at h
      omega
    · rfl
  /- Step 2 (our repair): √2 times the rest of the first row of G V is a unit vector over D,
  so by Lemma 5.4 a product K of generators on the last n − 1 indices turns it into the
  first basis vector. Then G V K† has first row (1, 1, 0, …, 0)/√2 too. -/
  have hxD : ∀ j : Fin (m + 1), s2 * A 0 j.succ ∈ D := fun j => by
    obtain ⟨z, hz⟩ := hAd 0 j.succ
    have hz' : (z : ℂ) = s2 ^ (2 * t + 1 + 2 * r1) * A 0 j.succ := hz
    have hpow : s2 ^ (2 * t + 1 + 2 * r1) = s2 * 2 ^ (t + r1) := by
      rw [show 2 * t + 1 + 2 * r1 = 2 * (t + r1) + 1 by ring, pow_succ, pow_mul, sq, s2_mul_self]
      ring
    refine ⟨z, t + r1, ?_⟩
    rw [hz', hpow, div_eq_iff (pow_ne_zero _ two_ne_zero)]
    ring
  have hrow := row_unit hAu 0
  rw [Fin.sum_univ_succ, hA00, hstar_inv] at hrow
  have hxunit : star (fun j : Fin (m + 1) => s2 * A 0 j.succ) ⬝ᵥ
      (fun j : Fin (m + 1) => s2 * A 0 j.succ) = 1 := by
    have e : star (fun j : Fin (m + 1) => s2 * A 0 j.succ) ⬝ᵥ
        (fun j : Fin (m + 1) => s2 * A 0 j.succ) =
          2 * ∑ j : Fin (m + 1), A 0 j.succ * star (A 0 j.succ) := by
      simp only [dotProduct, Pi.star_apply, star_mul', star_s2]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      linear_combination (A 0 j.succ * star (A 0 j.succ)) * s2_mul_self
    rw [e]
    linear_combination 2 * hrow - 2 * hhalf
  obtain ⟨Ks, hKs, hKx⟩ := lemma_5_4 (0 : Fin (m + 1)) _ hxD hxunit
  obtain ⟨K, hK⟩ : ∃ K, K = multiLevel Ks.prod (Fin.succEmb (m + 1)) := ⟨_, rfl⟩
  have hKu : K ∈ unitaryGroup (Fin (m + 1 + 1)) ℂ := by
    rw [hK]
    exact mL_unitary (list_prod_unitary hKs) _
  have hKD : MatD K := by
    rw [hK]
    exact MatD_mL (list_prod_D hKs) _
  have hKsu : star K ∈ unitaryGroup (Fin (m + 1 + 1)) ℂ := by
    rw [mem_unitaryGroup_iff', star_star]
    exact (mem_unitaryGroup_iff).1 hKu
  have hKsD : MatD (star K) := fun i j => by
    rw [Matrix.star_apply, D_star (hKD j i)]
    exact hKD j i
  obtain ⟨B, hB⟩ : ∃ B, B = A * star K := ⟨_, rfl⟩
  have hBu : B ∈ unitaryGroup (Fin (m + 1 + 1)) ℂ := by
    rw [hB]
    exact Submonoid.mul_mem _ hAu hKsu
  obtain ⟨r2, hBd⟩ := SI_mul_right hKsD hAd
  rw [← hB] at hBd
  -- K does not touch the first index, so B has the same first column as A
  have h0range : (0 : Fin (m + 1 + 1)) ∉ Set.range (Fin.succEmb (m + 1)) := by
    rintro ⟨i, hi⟩
    exact Fin.succ_ne_zero i hi
  have hK0 : ∀ l, K 0 l = (1 : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℂ) 0 l := fun l => by
    rw [hK]
    exact mL_apply_left _ _ h0range l
  have hKs0 : ∀ l, (star K) l 0 = (1 : Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) ℂ) l 0 :=
    fun l => by rw [Matrix.star_apply, hK0, ← Matrix.star_apply, star_one]
  have hBcol : ∀ i, B i 0 = A i 0 := fun i => by
    rw [hB, Matrix.mul_apply]
    simp_rw [hKs0]
    rw [← Matrix.mul_apply, Matrix.mul_one]
  -- the first row of B is (1, 1, 0, …, 0)/√2
  have hB0k : ∀ k : Fin m, B 0 k.succ.succ = 0 := fun k => by
    have e1 : B 0 k.succ.succ = (K *ᵥ fun l => A 0 l) k.succ.succ := by
      rw [hB, Matrix.mul_apply]
      simp only [mulVec, dotProduct, Matrix.star_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [D_star (hKD _ _), mul_comm]
    have e2 : (K *ᵥ fun l => A 0 l) k.succ.succ =
        (Ks.prod *ᵥ ((fun l => A 0 l) ∘ Fin.succEmb (m + 1))) k.succ := by
      rw [hK]
      exact mL_mulVec_emb Ks.prod (Fin.succEmb (m + 1)) (fun l => A 0 l) k.succ
    have e3 : (fun l => A 0 l) ∘ Fin.succEmb (m + 1) =
        (1 / s2) • fun j : Fin (m + 1) => s2 * A 0 j.succ := by
      funext l
      change A 0 l.succ = 1 / s2 * (s2 * A 0 l.succ)
      rw [← mul_assoc, one_div_mul_cancel sqrt2_ne_zero, one_mul]
    rw [e1, e2, e3, mulVec_smul, hKx, Pi.smul_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero k),
      smul_zero]
  /- Step 3 (the paper's): the first column of B is orthogonal to the others, so the second
  row is 0 after its first two entries, like the first row. Then the lower right block V″ of
  B is unitary, odd-dimensional and of the form W″/√2^{q″} with q″ odd, which contradicts
  the induction hypothesis. -/
  have hBu' := (mem_unitaryGroup_iff').1 hBu
  have hB1k : ∀ k : Fin m, B (Fin.succ 0) k.succ.succ = 0 := fun k => by
    have h := congrFun (congrFun hBu' 0) k.succ.succ
    rw [Matrix.mul_apply, Matrix.one_apply_ne (Fin.succ_ne_zero _).symm, Fin.sum_univ_succ,
      Fin.sum_univ_succ] at h
    simp only [Matrix.star_apply, hBcol, hA00, hA10, hAk0, hB0k, hstar_inv, star_zero, zero_mul,
      mul_zero, Finset.sum_const_zero, add_zero, zero_add] at h
    exact (mul_eq_zero.1 h).resolve_left (one_div_ne_zero sqrt2_ne_zero)
  have hV''u : B.submatrix (fun k : Fin m => k.succ.succ) (fun k => k.succ.succ) ∈
      unitaryGroup (Fin m) ℂ := by
    rw [mem_unitaryGroup_iff']
    ext k l
    have h := congrFun (congrFun hBu' k.succ.succ) l.succ.succ
    rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    simp only [Matrix.star_apply, hB0k, hB1k, star_zero, zero_mul, zero_add] at h
    rw [Matrix.mul_apply]
    simp only [Matrix.star_apply, Matrix.submatrix_apply]
    rw [h, Matrix.one_apply, Matrix.one_apply]
    simp
  exact ih _ hV''u (q := 2 * t + 1 + 2 * r1 + 2 * r2) ⟨t + r1 + r2, by ring⟩
    (fun k l => hBd _ _)

lemma no_odd_SI (n : ℕ) : Odd n → ∀ V : Matrix (Fin n) (Fin n) ℂ,
    V ∈ unitaryGroup (Fin n) ℂ → ∀ {q : ℕ}, Odd q → IsDenomExpSI V q → False := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn V hV q hq hden
    rcases n with _ | _ | m
    · obtain ⟨k, hk⟩ := hn
      omega
    · exact no_odd_SI_one V hV hq hden
    · have hm : Odd m := by
        obtain ⟨k, hk⟩ := hn
        exact ⟨k - 1, by omega⟩
      exact no_odd_SI_step
        (fun V' hV' q' hq' hden' => ih m (by omega) hm V' hV' (q := q') hq' hden') V hV hq hden

/-- Lemma 5.9 (p. 11), by induction on n as in the paper (`no_odd_SI`). -/
theorem lemma_5_9 {n : ℕ} (hn : Odd n) (V : Matrix (Fin n) (Fin n) ℂ)
    (hV : V ∈ unitaryGroup (Fin n) ℂ) {q : ℕ} (hq : Odd q) (W : Matrix (Fin n) (Fin n) ℂ)
    (hW : ∀ i j, W i j ∈ Zint) (hVW : V = (1 / s2 ^ q) • W) : False := by
  have hden : IsDenomExpSI V q := fun i j => by
    rw [hVW, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
      mul_one_div_cancel (pow_ne_zero _ sqrt2_ne_zero), one_mul]
    exact hW i j
  exact no_odd_SI n hn V hV hq hden

/-! ## The two cases of the proof of Theorem 5.10 -/

/-- "If q is even": then V = W/√2^{2k} = W/2^k has entries in D. -/
lemma superIntegral_even {n k : ℕ} {V W : Matrix (Fin n) (Fin n) ℂ} (hW : ∀ i j, W i j ∈ Zint)
    (hV : V = (1 / s2 ^ (2 * k)) • W) : ∀ i j, V i j ∈ D := fun i j => by
  obtain ⟨z, hz⟩ := hW i j
  have hz' : (z : ℂ) = W i j := hz
  have h2 : s2 ^ (2 * k) = 2 ^ k := by rw [pow_mul, sq, s2_mul_self]
  refine ⟨z, k, ?_⟩
  rw [hV, Matrix.smul_apply, smul_eq_mul, h2, ← hz']
  ring

/-- The entries of I_m ⊗ H are integers divided by √2. -/
lemma IHalfH_apply (m : ℕ) (i j : Fin (m * 2)) : ∃ z : ℤ, IHalfH m i j = z / s2 := by
  simp only [IHalfH, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    H_apply]
  by_cases h : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
  · exact ⟨σ (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2,
      by rw [h, Matrix.one_apply_eq, one_mul]⟩
  · exact ⟨0, by rw [Matrix.one_apply_ne h, zero_mul]; simp⟩

/-- "If q is odd, … (I_{n/2} ⊗ H)V is a matrix with entries in D". -/
lemma superIntegral_odd {m k : ℕ} {V W : Matrix (Fin (m * 2)) (Fin (m * 2)) ℂ}
    (hW : ∀ i j, W i j ∈ Zint) (hV : V = (1 / s2 ^ (2 * k + 1)) • W) :
    ∀ i j, (IHalfH m * V) i j ∈ D := fun i j => by
  have hW' : ∀ i j, ∃ z : ℤ, (z : ℂ) = W i j := hW
  choose w hw using hW'
  choose c hc using IHalfH_apply m
  have h0 : s2 ≠ 0 := sqrt2_ne_zero
  have hs : s2 * s2 ^ (2 * k + 1) = 2 ^ (k + 1) := by
    rw [← pow_succ', show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul, sq, s2_mul_self]
  refine ⟨∑ l, c i l * w l j, k + 1, ?_⟩
  push_cast
  rw [Matrix.mul_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hc, hV, Matrix.smul_apply, smul_eq_mul, ← hw, ← hs]
  field_simp

lemma IHalfH_unitary (m : ℕ) : IHalfH m ∈ unitaryGroup (Fin (m * 2)) ℂ := by
  have hH : Hᴴ * H = 1 := by
    rw [← star_eq_conjTranspose]
    exact (mem_unitaryGroup_iff').1 H_unitary
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, IHalfH, reindex_apply,
    conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker, ← mul_kronecker_mul,
    hH, conjTranspose_one, one_mul, one_kronecker_one, submatrix_one_equiv]

/-- I_{n/2} ⊗ H is in the generator set (5) when n = m · 2. -/
lemma IHalfH_mem (m : ℕ) : IHalfH m ∈ generatorsSuperIntegral (m * 2) :=
  Or.inr ⟨m, rfl, by ext i j; simp⟩

end Sol
