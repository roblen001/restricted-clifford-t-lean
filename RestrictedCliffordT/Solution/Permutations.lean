import RestrictedCliffordT.Solution.Gates

/-!
# Permutation matrices (machine-checked)

E1, the result of [GS13] used in the proof of Proposition 4.1: every permutation matrix is
a product of two-level X matrices. The theorem itself (`gs13_permutations`) is in
`RestrictedCliffordT/Solution.lean`.

[GS13] obtains it by running its decomposition algorithm on a permutation matrix. Here it
is proved directly: a permutation is a product of transpositions, and the transposition of
j and ℓ has matrix X_[j,ℓ].
-/

open Matrix

namespace Sol

/-- `X_[a,b]` swaps the entries a and b of a vector. -/
lemma X_pair_mulVec {n : ℕ} (a b : Fin n) (hab : a ≠ b) (x : Fin n → ℂ) :
    multiLevel X (pair a b hab) *ᵥ x = x ∘ Equiv.swap a b := by
  funext i
  by_cases hia : i = a
  · subst hia
    rw [X_pair_fst, Function.comp_apply, Equiv.swap_apply_left]
  · by_cases hib : i = b
    · subst hib
      rw [X_pair_snd, Function.comp_apply, Equiv.swap_apply_right]
    · rw [X_pair_other _ _ _ _ hia hib, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne hia hib]

/-- Every permutation σ of the indices is a product of two-level X matrices, as an action
on vectors: the product sends x to x ∘ σ. -/
lemma exists_X_pairs_mulVec {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    ∃ Gs : List (Matrix (Fin N) (Fin N) ℂ),
      (∀ G ∈ Gs, G ∈ Set.range (fun a : Fin 2 ↪ Fin N => multiLevel X a)) ∧
      ∀ x : Fin N → ℂ, Gs.prod *ᵥ x = x ∘ σ := by
  refine Equiv.Perm.swap_induction_on σ ?_ ?_
  · -- the identity permutation is the empty product
    exact ⟨[], by simp, fun x => by simp⟩
  · -- swap a b * f: append X_[a,b], which acts first
    rintro f a b hab ⟨Gs, hGs, hf⟩
    refine ⟨Gs ++ [multiLevel X (pair a b hab)], ?_, fun x => ?_⟩
    · intro G hG
      rcases List.mem_append.1 hG with h | h
      · exact hGs G h
      · rw [List.mem_singleton.1 h]
        exact ⟨pair a b hab, rfl⟩
    · rw [List.prod_append, List.prod_singleton, ← mulVec_mulVec, X_pair_mulVec, hf]
      simp only [Equiv.Perm.coe_mul, Function.comp_assoc]

end Sol
