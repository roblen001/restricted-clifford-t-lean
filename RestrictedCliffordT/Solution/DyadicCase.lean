import RestrictedCliffordT.Solution.Gates
import RestrictedCliffordT.Solution.Denominators
import RestrictedCliffordT.Solution.Framework

/-!
# §5.1: the D case (machine-checked)

Lemmas 5.1–5.4 of the paper and the helpers their proofs need.
-/

open Matrix
open scoped Kronecker

namespace Sol

/-- Reduction of `±e_{j'}` to `e_j` (the base case in the proofs of Lemmas 5.1 and 5.4). -/
lemma base_case {n : ℕ} (j : Fin n) (v : Fin n → ℂ) (hD : ∀ i, v i ∈ D)
    (hunit : star v ⬝ᵥ v = 1) (h0 : lde v = 0) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ), (∀ G ∈ Gs, G ∈ generatorsDyadicRing n) ∧
      Gs.prod *ᵥ v = Pi.single j 1 := by
  obtain ⟨u, hu⟩ := exists_int_repr hD
  have hsq := sum_sq_eq hD hunit hu
  rw [h0] at hsq hu
  obtain ⟨j', s, hs, hu'⟩ := int_unit_vec u (by simpa using hsq)
  have hv : v = Pi.single j' (s : ℂ) := by
    funext i
    have h := hu i
    rw [pow_zero, one_mul] at h
    rw [h, hu']
    by_cases hi : i = j'
    · subst hi
      simp
    · simp [Pi.single_eq_of_ne hi]
  have hneg : multiLevel negOne (pt j') *ᵥ Pi.single j' (-1 : ℂ) = Pi.single j' 1 := by
    rw [negOne_at_mulVec]
    funext i
    by_cases hi : i = j'
    · subst hi
      simp
    · simp [Function.update_of_ne hi, Pi.single_eq_of_ne hi]
  by_cases hjj : j' = j
  · subst hjj
    rcases hs with rfl | rfl
    · refine ⟨[], by simp, ?_⟩
      rw [List.prod_nil, one_mulVec, hv]
      simp
    · refine ⟨[multiLevel negOne (pt j')], ?_, ?_⟩
      · intro G hG
        rw [List.mem_singleton.1 hG]
        exact Or.inl (Or.inl ⟨pt j', rfl⟩)
      · rw [List.prod_singleton, hv]
        push_cast
        exact hneg
  · have hX : multiLevel X (pair j j' (Ne.symm hjj)) *ᵥ Pi.single j' (1 : ℂ) =
        Pi.single j 1 := by
      funext i
      by_cases hi : i = j
      · subst hi
        rw [X_pair_fst]
        simp
      · by_cases hi' : i = j'
        · subst hi'
          rw [X_pair_snd]
          simp [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne (Ne.symm hjj)]
        · rw [X_pair_other _ _ _ _ hi hi']
          simp [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi']
    have hXgen : multiLevel X (pair j j' (Ne.symm hjj)) ∈ generatorsDyadicRing n :=
      Or.inl (Or.inr ⟨_, rfl⟩)
    rcases hs with rfl | rfl
    · refine ⟨[multiLevel X (pair j j' (Ne.symm hjj))], ?_, ?_⟩
      · intro G hG
        rw [List.mem_singleton.1 hG]
        exact hXgen
      · rw [List.prod_singleton, hv]
        push_cast
        exact hX
    · refine ⟨[multiLevel X (pair j j' (Ne.symm hjj)), multiLevel negOne (pt j')], ?_, ?_⟩
      · intro G hG
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
        rcases hG with rfl | rfl
        · exact hXgen
        · exact Or.inl (Or.inl ⟨pt j', rfl⟩)
      · rw [List.prod_cons, List.prod_singleton, ← mulVec_mulVec, hv]
        push_cast
        rw [hneg, hX]

/-! ## Lemma 5.1 -/

/-- Lemma 5.1 (p. 9). -/
theorem lemma_5_1 {n : ℕ} (hn : n < 4) (j : Fin n) (v : Fin n → ℂ) (hD : ∀ i, v i ∈ D)
    (hunit : star v ⬝ᵥ v = 1) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ), (∀ G ∈ Gs, G ∈ generatorsDyadicRing n) ∧
      Gs.prod *ᵥ v = Pi.single j 1 := by
  apply base_case j v hD hunit
  by_contra hne
  obtain ⟨u, hu⟩ := exists_int_repr hD
  have hcount := odd_count_mod_four hD hunit (Nat.pos_of_ne_zero hne) hu
  have hle : (Finset.univ.filter (fun i => Odd (u i))).card ≤ n :=
    (Finset.card_filter_le _ _).trans (by simp)
  have hzero : (Finset.univ.filter (fun i => Odd (u i))).card = 0 := by omega
  have heven : ∀ i, Even (u i) := fun i => by
    by_contra hi
    have : i ∈ Finset.univ.filter (fun i => Odd (u i)) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Int.not_even_iff_odd.1 hi⟩
    rw [Finset.card_eq_zero.1 hzero] at this
    simp at this
  obtain ⟨q, hq⟩ : ∃ q, lde v = q + 1 := ⟨lde v - 1, by omega⟩
  have hden : IsDenomExp v q := fun i => by
    obtain ⟨t, ht⟩ := heven i
    refine ⟨t, ?_⟩
    have h := hu i
    rw [hq, ht] at h
    push_cast at h
    linear_combination (1 / 2 : ℂ) * h
  have := lde_le hden
  omega

/-! ## Lemma 5.2 -/

/-- Lemma 5.2 (p. 10). -/
theorem lemma_5_2 (u : Fin 4 → ℤ) (hu : ∀ i, u i ^ 2 ≡ 1 [ZMOD 4]) :
    ∃ m : Fin 4 → ℕ, ∃ u' : Fin 4 → ℤ, (∀ i, u' i ≡ 0 [ZMOD 2]) ∧
      (HH * multiLevel negOne (pt 0) ^ m 0 * multiLevel negOne (pt 1) ^ m 1 *
        multiLevel negOne (pt 2) ^ m 2 * multiLevel negOne (pt 3) ^ m 3) *ᵥ
          (fun i => (u i : ℂ)) = fun i => (u' i : ℂ) := by
  have hmod : ∀ i, u i % 4 = 1 ∨ u i % 4 = 3 := fun i => by
    have h := hu i
    unfold Int.ModEq at h
    have h1 : u i ^ 2 % 4 = (u i % 4) ^ 2 % 4 := by rw [pow_two, pow_two, Int.mul_emod]
    have h2 := Int.emod_nonneg (u i) (by norm_num : (4 : ℤ) ≠ 0)
    have h3 := Int.emod_lt_of_pos (u i) (by norm_num : (0 : ℤ) < 4)
    generalize u i % 4 = r at *
    interval_cases r <;> simp_all
  obtain ⟨m, hm⟩ : ∃ m : Fin 4 → ℕ, ∀ i, ((-1) ^ m i * u i) % 4 = 1 := by
    refine ⟨fun i => if u i % 4 = 1 then 0 else 1, fun i => ?_⟩
    rcases hmod i with h | h
    · simp [h]
    · simp only [h]
      norm_num
      omega
  have hk : ∀ i, (-1) ^ m i * u i = 4 * ((-1) ^ m i * u i / 4) + 1 := fun i => by
    have := Int.emod_add_mul_ediv ((-1) ^ m i * u i) 4
    rw [hm i] at this
    linarith
  set k : Fin 4 → ℤ := fun i => (-1) ^ m i * u i / 4 with hkdef
  have hC : ∀ i, (-1 : ℂ) ^ m i * (u i : ℂ) = 4 * (k i : ℂ) + 1 := fun i => by
    have := hk i
    exact_mod_cast this
  refine ⟨m, ![2 * (k 0 + k 1 + k 2 + k 3 + 1), 2 * (k 0 - k 1 + k 2 - k 3),
    2 * (k 0 + k 1 - k 2 - k 3), 2 * (k 0 - k 1 - k 2 + k 3)], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [Int.ModEq]
  · simp only [← mulVec_mulVec, negOne_at_pow_mulVec]
    rw [HH_eq]
    funext i
    have h0 := hC 0
    have h1 := hC 1
    have h2 := hC 2
    have h3 := hC 3
    fin_cases i <;>
      simp [mulVec, dotProduct, Fin.sum_univ_four, Function.update] <;>
      [linear_combination (1 / 2 : ℂ) * (h0 + h1 + h2 + h3);
       linear_combination (1 / 2 : ℂ) * (h0 - h1 + h2 - h3);
       linear_combination (1 / 2 : ℂ) * (h0 + h1 - h2 - h3);
       linear_combination (1 / 2 : ℂ) * (h0 - h1 - h2 + h3)]

/-! ## Lemma 5.3 -/

/-- The matrix `(H ⊗ H)(−1)^{m₁}_[1](−1)^{m₂}_[2](−1)^{m₃}_[3](−1)^{m₄}_[4]` of Lemma 5.2. -/
noncomputable def gadget (m : Fin 4 → ℕ) : Matrix (Fin 4) (Fin 4) ℂ :=
  HH * multiLevel negOne (pt 0) ^ m 0 * multiLevel negOne (pt 1) ^ m 1 *
    multiLevel negOne (pt 2) ^ m 2 * multiLevel negOne (pt 3) ^ m 3

lemma gadget_lift {n : ℕ} (m : Fin 4 → ℕ) (a : Fin 4 ↪ Fin n) :
    ∃ L : List (Matrix (Fin n) (Fin n) ℂ), (∀ G ∈ L, G ∈ generatorsDyadicRing n) ∧
      L.prod = multiLevel (gadget m) a := by
  refine ⟨[multiLevel HH a] ++ List.replicate (m 0) (multiLevel negOne (pt (a 0))) ++
    List.replicate (m 1) (multiLevel negOne (pt (a 1))) ++
    List.replicate (m 2) (multiLevel negOne (pt (a 2))) ++
    List.replicate (m 3) (multiLevel negOne (pt (a 3))), ?_, ?_⟩
  · intro G hG
    simp only [List.mem_append, List.mem_singleton] at hG
    rcases hG with ((((rfl | h) | h) | h) | h)
    · exact Or.inr ⟨a, rfl⟩
    all_goals
      rw [List.eq_of_mem_replicate h]
      exact Or.inl (Or.inl ⟨_, rfl⟩)
  · have hpt : ∀ i, (pt i).trans a = pt (a i) := fun i =>
      Function.Embedding.ext fun _ => rfl
    have hN : ∀ i (e : ℕ), multiLevel (multiLevel negOne (pt i) ^ e) a =
        multiLevel negOne (pt (a i)) ^ e := fun i e => by
      rw [mL_pow, mL_comp, hpt]
    simp only [gadget, ← mL_mul, hN, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
      List.prod_replicate]

lemma group_reduce {n : ℕ} (k : ℕ) : ∀ u : Fin n → ℤ,
    (Finset.univ.filter (fun i => Odd (u i))).card = 4 * k →
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ), (∀ G ∈ Gs, G ∈ generatorsDyadicRing n) ∧
      ∃ w : Fin n → ℤ, (∀ i, Even (w i)) ∧
        Gs.prod *ᵥ (fun i => (u i : ℂ)) = fun i => (w i : ℂ) := by
  induction k with
  | zero =>
    intro u hu
    have h0 : Finset.univ.filter (fun i => Odd (u i)) = ∅ := Finset.card_eq_zero.1 (by omega)
    refine ⟨[], by simp, u, fun i => ?_, by simp⟩
    by_contra hne
    have : i ∈ Finset.univ.filter (fun i => Odd (u i)) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Int.not_even_iff_odd.1 hne⟩
    rw [h0] at this
    simp at this
  | succ k ih =>
    intro u hu
    obtain ⟨t, htS, ht⟩ := Finset.exists_subset_card_eq
      (show 4 ≤ (Finset.univ.filter (fun i => Odd (u i))).card by omega)
    let a : Fin 4 ↪ Fin n := (t.orderEmbOfFin ht).toEmbedding
    have ha_mem : ∀ i, a i ∈ t := fun i => t.orderEmbOfFin_mem ht i
    have ha_range : Set.range a = t := t.range_orderEmbOfFin ht
    have hodd : ∀ i, Odd (u (a i)) := fun i => (Finset.mem_filter.1 (htS (ha_mem i))).2
    obtain ⟨m, u', heven, hgad⟩ := lemma_5_2 (u ∘ a) (fun i => by
      unfold Int.ModEq
      rw [Function.comp_apply, Int.sq_emod_four_eq_one_of_odd (hodd i)]
      rfl)
    have heven' : ∀ i, Even (u' i) := fun i =>
      Int.even_iff.2 (by simpa [Int.ModEq] using heven i)
    obtain ⟨L, hLgen, hL⟩ := gadget_lift m a
    let u'' : Fin n → ℤ := fun j =>
      if h : j ∈ Set.range a then u' (a.invOfMemRange ⟨j, h⟩) else u j
    have hstep : L.prod *ᵥ (fun i => (u i : ℂ)) = fun j => (u'' j : ℂ) := by
      rw [hL]
      funext j
      by_cases hj : j ∈ Set.range a
      · obtain ⟨i, rfl⟩ := hj
        rw [mL_mulVec_emb]
        have := congrFun hgad i
        simp only [u'', dite_eq_left_of_eq_true (eq_true (Set.mem_range_self i)),
          Function.Embedding.right_inv_of_invOfMemRange]
        exact this
      · rw [mL_mulVec_of_not_mem _ _ _ hj]
        simp only [u'', dite_eq_right_of_eq_false (eq_false hj)]
    have hodd'' : ∀ j, Odd (u'' j) ↔ j ∈ Finset.univ.filter (fun i => Odd (u i)) \ t := by
      intro j
      by_cases hj : j ∈ Set.range a
      · obtain ⟨i, rfl⟩ := hj
        simp only [u'', dite_eq_left_of_eq_true (eq_true (Set.mem_range_self i)),
          Function.Embedding.right_inv_of_invOfMemRange]
        simp only [Finset.mem_sdiff, ha_mem i, not_true, and_false, iff_false]
        exact Int.not_odd_iff_even.2 (heven' i)
      · simp only [u'', dite_eq_right_of_eq_false (eq_false hj)]
        have : j ∉ t := fun h => hj (by rw [ha_range]; exact h)
        simp [this]
    have hcard : (Finset.univ.filter (fun i => Odd (u'' i))).card = 4 * k := by
      have hset : Finset.univ.filter (fun i => Odd (u'' i)) =
          Finset.univ.filter (fun i => Odd (u i)) \ t := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hodd'' j
      rw [hset, Finset.card_sdiff, Finset.inter_eq_left.2 htS, hu, ht]
      omega
    obtain ⟨Gs, hGs, w, hw, hGsw⟩ := ih u'' hcard
    refine ⟨Gs ++ L, ?_, w, hw, ?_⟩
    · intro G hG
      rcases List.mem_append.1 hG with h | h
      · exact hGs G h
      · exact hLgen G h
    · rw [List.prod_append, ← mulVec_mulVec, hstep, hGsw]

/-- Lemma 5.3 (p. 10). -/
theorem lemma_5_3 {n : ℕ} (_hn : 4 ≤ n) (v : Fin n → ℂ) (hD : ∀ i, v i ∈ D)
    (hunit : star v ⬝ᵥ v = 1) (hlde : 0 < lde v) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ), (∀ G ∈ Gs, G ∈ generatorsDyadicRing n) ∧
      ∃ v' : Fin n → ℂ, Gs.prod *ᵥ v = v' ∧ lde v' < lde v := by
  obtain ⟨u, hu⟩ := exists_int_repr hD
  have hcount := odd_count_mod_four hD hunit hlde hu
  obtain ⟨k, hk⟩ : ∃ k, (Finset.univ.filter (fun i => Odd (u i))).card = 4 * k :=
    ⟨(Finset.univ.filter (fun i => Odd (u i))).card / 4, by omega⟩
  obtain ⟨Gs, hGs, w, hw, hGsw⟩ := group_reduce k u hk
  refine ⟨Gs, hGs, Gs.prod *ᵥ v, rfl, ?_⟩
  have hU : (2 : ℂ) ^ lde v • v = fun i => (u i : ℂ) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    exact hu i
  have hW : (2 : ℂ) ^ lde v • (Gs.prod *ᵥ v) = fun i => (w i : ℂ) := by
    rw [← mulVec_smul, hU, hGsw]
  obtain ⟨q, hq⟩ : ∃ q, lde v = q + 1 := ⟨lde v - 1, by omega⟩
  have hden : IsDenomExp (Gs.prod *ᵥ v) q := fun i => by
    obtain ⟨t, ht⟩ := hw i
    refine ⟨t, ?_⟩
    have h := congrFun hW i
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [hq, ht] at h
    push_cast at h
    linear_combination (1 / 2 : ℂ) * h
  have := lde_le hden
  omega

/-! ## Lemma 5.4 -/

/-- Lemma 5.4 (p. 10). -/
theorem lemma_5_4 {n : ℕ} (j : Fin n) (v : Fin n → ℂ) (hD : ∀ i, v i ∈ D)
    (hunit : star v ⬝ᵥ v = 1) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ), (∀ G ∈ Gs, G ∈ generatorsDyadicRing n) ∧
      Gs.prod *ᵥ v = Pi.single j 1 := by
  by_cases hn : n < 4
  · exact lemma_5_1 hn j v hD hunit
  replace hn : 4 ≤ n := Nat.not_lt.1 hn
  suffices H : ∀ q, ∀ v : Fin n → ℂ, (∀ i, v i ∈ D) → star v ⬝ᵥ v = 1 → lde v = q →
      ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ), (∀ G ∈ Gs, G ∈ generatorsDyadicRing n) ∧
        Gs.prod *ᵥ v = Pi.single j 1 from H _ v hD hunit rfl
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro v hD hunit hq
    rcases Nat.eq_zero_or_pos q with h0 | hpos
    · exact base_case j v hD hunit (hq.trans h0)
    · obtain ⟨Gs, hGs, v', hv', hlt⟩ := lemma_5_3 hn v hD hunit (hq ▸ hpos)
      have hD' : ∀ i, v' i ∈ D := by
        rw [← hv']
        exact mulVec_D (list_prod_D hGs) hD
      have hunit' : star v' ⬝ᵥ v' = 1 := by
        rw [← hv', unit_preserved (list_prod_unitary hGs), hunit]
      obtain ⟨Gs', hGs', hfin⟩ := ih (lde v') (by omega) v' hD' hunit' rfl
      refine ⟨Gs' ++ Gs, ?_, ?_⟩
      · intro G hG
        rcases List.mem_append.1 hG with h | h
        · exact hGs' G h
        · exact hGs G h
      · rw [List.prod_append, ← mulVec_mulVec, hv', hfin]

/-! ## The generator set (2) in the framework -/

lemma generatorsDyadicRing_genFamily : GenFamily Dring generatorsDyadicRing :=
  ((levelSet_genFamily negOne_unitary (fun i j => negOne_D i j)).union
    (levelSet_genFamily X_unitary (fun i j => X_D i j))).union
    (levelSet_genFamily HH_unitary (fun i j => HH_D i j))

/-- Lemma 5.4 with j the first index is the column lemma for the generator set (2). -/
lemma generatorsDyadicRing_column : ColumnLemma Dring generatorsDyadicRing :=
  fun _ v hv hunit => lemma_5_4 0 v hv hunit

end Sol
