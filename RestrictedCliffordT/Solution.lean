import RestrictedCliffordT.Solution.DyadicCase

/-!
# Solution (machine-checked)

Proofs of the theorems stated in `Spec/Challenge.lean`. Each one is restated here
under the same name with the same statement. `lake comparator` checks that the
statements match.

The lemmas are in `Solution/`, one file per part of the paper. Results the paper numbers
have a short docstring naming them. Every other lemma is a helper that the paper does not
state.

The file ends with `#print axioms` for each main theorem.
-/

open Matrix
open scoped Kronecker

/-! ## Theorem 5.5 -/

open Sol in
/-- Theorem 5.5 (p. 10). -/
theorem thm_5_5 (n : ℕ) (V : Matrix (Fin n) (Fin n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) (hD : ∀ i j, V i j ∈ D) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ),
      (∀ G ∈ Gs, G ∈ generatorsDyadicRing n) ∧ Gs.prod * V = 1 := by
  induction n with
  | zero => exact ⟨[], by simp, by ext i; exact i.elim0⟩
  | succ n ih =>
    have hcol : star (fun i => V i 0) ⬝ᵥ (fun i => V i 0) = 1 := by
      have := congrFun (congrFun ((mem_unitaryGroup_iff').1 hV) 0) 0
      simpa [star_eq_conjTranspose, Matrix.mul_apply, dotProduct] using this
    obtain ⟨Gs₁, hGs₁, hcol₁⟩ := lemma_5_4 0 (fun i => V i 0) (fun i => hD i 0) hcol
    obtain ⟨W, hW⟩ : ∃ W, W = Gs₁.prod * V := ⟨_, rfl⟩
    have hWU : W ∈ unitaryGroup (Fin (n + 1)) ℂ := by
      rw [hW]
      exact Submonoid.mul_mem _ (list_prod_unitary hGs₁) hV
    have hWD : MatD W := by
      rw [hW]
      exact MatD_mul (list_prod_D hGs₁) hD
    have hW0 : ∀ i, W i 0 = (Pi.single 0 (1 : ℂ) : Fin (n + 1) → ℂ) i := fun i => by
      rw [hW, ← hcol₁]
      simp only [Matrix.mul_apply, mulVec, dotProduct]
    have hW0' : ∀ k, W 0 k = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) 0 k := fun k => by
      have h := congrFun (congrFun ((mem_unitaryGroup_iff').1 hWU) 0) k
      rw [star_eq_conjTranspose, Matrix.mul_apply] at h
      simp only [conjTranspose_apply, hW0] at h
      rw [Finset.sum_eq_single 0] at h
      · simpa using h
      · intro b _ hb
        simp [Pi.single_eq_of_ne hb]
      · simp
    have h0 : (0 : Fin (n + 1)) ∉ Set.range (Fin.succEmb n) := by
      rintro ⟨i, hi⟩
      exact Fin.succ_ne_zero i hi
    let W' : Matrix (Fin n) (Fin n) ℂ := W.submatrix Fin.succ Fin.succ
    have hblock : W = multiLevel W' (Fin.succEmb n) := by
      ext i k
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · rw [hW0', mL_apply_left _ _ h0]
      · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
        · rw [hW0, mL_apply_right _ _ _ h0, Matrix.one_apply_ne (Fin.succ_ne_zero i)]
          simp
        · change W i.succ k.succ = multiLevel W' (Fin.succEmb n) (Fin.succEmb n i) (Fin.succEmb n k)
          rw [mL_apply_emb]
          rfl
    have hW'U : W' ∈ unitaryGroup (Fin n) ℂ := by
      have h := (mem_unitaryGroup_iff').1 hWU
      rw [hblock, star_eq_conjTranspose, mL_conjTranspose, mL_mul] at h
      rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
      ext i k
      have := congrFun (congrFun h (Fin.succEmb n i)) (Fin.succEmb n k)
      rw [mL_apply_emb] at this
      rw [this]
      simp [Matrix.one_apply]
    obtain ⟨Gs', hGs', hfin⟩ := ih W' hW'U (fun i k => hWD _ _)
    refine ⟨Gs'.map (fun G => multiLevel G (Fin.succEmb n)) ++ Gs₁, ?_, ?_⟩
    · intro G hG
      rcases List.mem_append.1 hG with h | h
      · obtain ⟨G', hG', rfl⟩ := List.mem_map.1 h
        exact gen_lift (hGs' G' hG') _
      · exact hGs₁ G h
    · rw [List.prod_append, mul_assoc, ← hW, hblock, ← mL_list_prod, mL_mul, hfin, mL_one]

#print axioms thm_5_5
