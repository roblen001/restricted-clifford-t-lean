import RestrictedCliffordT.Spec.Defs

/-!
# Challenge (human-reviewed)

The main results of the paper, stated with `sorry` as proofs. This is the challenge
file for `lake comparator` (see `comparator.json`). `RestrictedCliffordT/Solution.lean`
restates each theorem under the same name and proves it.
-/

/- "If V is an n-dimensional unitary matrix with entries in D, then there exist
    generators G₁, …, G_ℓ from (2) such that G₁ ⋯ G_ℓ V = I."
-/
theorem thm_5_5 (n : ℕ) (V : Matrix (Fin n) (Fin n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) (hD : ∀ i j, V i j ∈ D) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ),
      (∀ G ∈ Gs, G ∈ generatorsDyadicRing n) ∧ Gs.prod * V = 1 := by
  sorry

/- "If V = W/√2^q is an n-dimensional unitary matrix such that W is an integer matrix,
    then there exist generators G₁, …, G_ℓ from (5) such that G₁ ⋯ G_ℓ V = I."
-/
theorem thm_5_10 (n : ℕ) (V : Matrix (Fin n) (Fin n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hW : ∃ (q : ℕ) (W : Matrix (Fin n) (Fin n) ℂ),
      (∀ i j, W i j ∈ Zint) ∧ V = (1 / (Real.sqrt 2 : ℂ) ^ q) • W) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ),
      (∀ G ∈ Gs, G ∈ generatorsSuperIntegral n) ∧ Gs.prod * V = 1 := by
  sorry

/- "If V is an n-dimensional unitary matrix with entries in D[√2], then there exist
    generators G₁, …, G_ℓ from (7) such that G₁ ⋯ G_ℓ V = I."
-/
theorem thm_5_15 (n : ℕ) (V : Matrix (Fin n) (Fin n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) (hD : ∀ i j, V i j ∈ DSqrt2) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ),
      (∀ G ∈ Gs, G ∈ generatorsDSqrt2 n) ∧ Gs.prod * V = 1 := by
  sorry

/- "If V is an n-dimensional unitary matrix with entries in D[i√2], then there exist
    generators G₁, …, G_ℓ from (9) such that G₁ ⋯ G_ℓ V = I."
-/
theorem thm_5_20 (n : ℕ) (V : Matrix (Fin n) (Fin n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) (hD : ∀ i j, V i j ∈ DISqrt2) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ),
      (∀ G ∈ Gs, G ∈ generatorsDISqrt2 n) ∧ Gs.prod * V = 1 := by
  sorry

/- "If V is an n-dimensional unitary matrix with entries in D[i], then there exist
    generators G₁, …, G_ℓ from (10) such that G₁ ⋯ G_ℓ V = I."
-/
theorem thm_5_26 (n : ℕ) (V : Matrix (Fin n) (Fin n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) (hD : ∀ i j, V i j ∈ DI) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ),
      (∀ G ∈ Gs, G ∈ generatorsDI n) ∧ Gs.prod * V = 1 := by
  sorry

/- "If V = W/√2^q is an n-dimensional unitary matrix such that W is a matrix over ℤ[i],
    then there exist generators G₁, …, G_ℓ from (13) such that G₁ ⋯ G_ℓ V = I."
-/
theorem thm_5_30 (n : ℕ) (V : Matrix (Fin n) (Fin n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hW : ∃ (q : ℕ) (W : Matrix (Fin n) (Fin n) ℂ),
      (∀ i j, W i j ∈ ZI) ∧ V = (1 / (Real.sqrt 2 : ℂ) ^ q) • W) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ),
      (∀ G ∈ Gs, G ∈ generatorsSuperGaussian n) ∧ Gs.prod * V = 1 := by
  sorry

/- E1, the result of [GS13] used in the proof of Proposition 4.1 (stated and quoted in
   `Spec/Assumptions.lean`). It is proved, not assumed.
-/
theorem gs13_permutations : GS13Permutations := by
  sorry
