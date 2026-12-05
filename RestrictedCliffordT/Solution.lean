import RestrictedCliffordT.Solution.DyadicCase
import RestrictedCliffordT.Solution.DSqrt2Case
import RestrictedCliffordT.Solution.DISqrt2Case
import RestrictedCliffordT.Solution.DICase
import RestrictedCliffordT.Solution.SuperGaussian
import RestrictedCliffordT.Solution.SuperIntegral
import RestrictedCliffordT.Solution.Permutations
import RestrictedCliffordT.Solution.Prop44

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
      (∀ G ∈ Gs, G ∈ generatorsDyadicRing n) ∧ Gs.prod * V = 1 :=
  -- "By iteratively applying Lemma 5.4 to the columns of V": the column recursion of
  -- `Solution/Framework.lean`, with the column lemma given by Lemma 5.4.
  exact_synthesis generatorsDyadicRing_genFamily generatorsDyadicRing_column n V hV hD

#print axioms thm_5_5

/-! ## Theorem 5.10 -/

open Sol in
/-- Theorem 5.10 (p. 12). -/
theorem thm_5_10 (n : ℕ) (V : Matrix (Fin n) (Fin n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hW : ∃ (q : ℕ) (W : Matrix (Fin n) (Fin n) ℂ),
      (∀ i j, W i j ∈ Zint) ∧ V = (1 / (Real.sqrt 2 : ℂ) ^ q) • W) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ),
      (∀ G ∈ Gs, G ∈ generatorsSuperIntegral n) ∧ Gs.prod * V = 1 := by
  obtain ⟨q, W, hWZ, hVW⟩ := hW
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' q
  · -- "If q is even, the result follows from Theorem 5.5."
    obtain ⟨Gs, hGs, hprod⟩ := thm_5_5 n V hV (superIntegral_even hWZ hVW)
    exact ⟨Gs, fun G hG => dyadic_sub_superIntegral (hGs G hG), hprod⟩
  · -- "If q is odd, then by Lemma 5.9 n must be even, and so (I_{n/2} ⊗ H)V is a matrix with
    -- entries in D. Hence the result follows by applying Theorem 5.5 to (I_{n/2} ⊗ H)V."
    obtain ⟨m, rfl⟩ : ∃ m, n = m * 2 := by
      rcases Nat.even_or_odd n with ⟨m, hm⟩ | hn
      · exact ⟨m, by omega⟩
      · exact (lemma_5_9 hn V hV ⟨k, rfl⟩ W hWZ hVW).elim
    obtain ⟨Gs, hGs, hprod⟩ := thm_5_5 (m * 2) (IHalfH m * V)
      (Submonoid.mul_mem _ (IHalfH_unitary m) hV) (superIntegral_odd hWZ hVW)
    refine ⟨Gs ++ [IHalfH m], ?_, ?_⟩
    · intro G hG
      rcases List.mem_append.1 hG with h | h
      · exact dyadic_sub_superIntegral (hGs G h)
      · rw [List.mem_singleton.1 h]
        exact IHalfH_mem m
    · rw [List.prod_append, List.prod_singleton, mul_assoc, hprod]

#print axioms thm_5_10

/-! ## Theorem 5.15 -/

open Sol in
/-- Theorem 5.15 (p. 13). -/
theorem thm_5_15 (n : ℕ) (V : Matrix (Fin n) (Fin n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) (hD : ∀ i j, V i j ∈ DSqrt2) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ),
      (∀ G ∈ Gs, G ∈ generatorsDSqrt2 n) ∧ Gs.prod * V = 1 :=
  -- The paper omits the proof ("established like the corresponding ones in the previous
  -- section"): the column recursion of `Solution/Framework.lean`, with Lemma 5.14.
  exact_synthesis generatorsDSqrt2_genFamily generatorsDSqrt2_column n V hV hD

#print axioms thm_5_15

/-! ## Theorem 5.20 -/

open Sol in
/-- Theorem 5.20 (p. 14). -/
theorem thm_5_20 (n : ℕ) (V : Matrix (Fin n) (Fin n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) (hD : ∀ i j, V i j ∈ DISqrt2) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ),
      (∀ G ∈ Gs, G ∈ generatorsDISqrt2 n) ∧ Gs.prod * V = 1 :=
  -- The paper omits the proof: the column recursion of `Solution/Framework.lean`, with
  -- Lemma 5.19.
  exact_synthesis generatorsDISqrt2_genFamily generatorsDISqrt2_column n V hV hD

#print axioms thm_5_20

/-! ## Theorem 5.26 -/

open Sol in
/-- Theorem 5.26 (p. 15). -/
theorem thm_5_26 (n : ℕ) (V : Matrix (Fin n) (Fin n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) (hD : ∀ i j, V i j ∈ DI) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ),
      (∀ G ∈ Gs, G ∈ generatorsDI n) ∧ Gs.prod * V = 1 :=
  -- The paper omits the proof ("We reason as in the previous cases"): the column recursion
  -- of `Solution/Framework.lean`, with Lemma 5.25.
  exact_synthesis generatorsDI_genFamily generatorsDI_column n V hV hD

#print axioms thm_5_26

/-! ## Theorem 5.30 -/

open Sol in
/-- Theorem 5.30 (p. 16). -/
theorem thm_5_30 (n : ℕ) (V : Matrix (Fin n) (Fin n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hW : ∃ (q : ℕ) (W : Matrix (Fin n) (Fin n) ℂ),
      (∀ i j, W i j ∈ ZI) ∧ V = (1 / (Real.sqrt 2 : ℂ) ^ q) • W) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ),
      (∀ G ∈ Gs, G ∈ generatorsSuperGaussian n) ∧ Gs.prod * V = 1 := by
  obtain ⟨q, W, hWZ, hVW⟩ := hW
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' q
  · -- "If q is even, the result follows from Theorem 5.26."
    obtain ⟨Gs, hGs, hprod⟩ := thm_5_26 n V hV (superGaussian_even hWZ hVW)
    exact ⟨Gs, fun G hG => generatorsDI_sub_superGaussian (hGs G hG), hprod⟩
  · -- "If q is odd, then (ωI_n)V is a matrix with entries in D[i]. Hence the result follows
    -- by applying Theorem 5.26 to (ωI_n)V."
    obtain ⟨Gs, hGs, hprod⟩ := thm_5_26 n (omegaI n * V)
      (Submonoid.mul_mem _ (omegaI_unitary n) hV) (superGaussian_odd hWZ hVW)
    refine ⟨Gs ++ [omegaI n], ?_, ?_⟩
    · intro G hG
      rcases List.mem_append.1 hG with h | h
      · exact generatorsDI_sub_superGaussian (hGs G h)
      · rw [List.mem_singleton.1 h]
        exact omegaI_mem_superGaussian n
    · rw [List.prod_append, List.prod_singleton, mul_assoc, hprod]

#print axioms thm_5_30

/-! ## E1: permutation matrices ([GS13]) -/

open Sol in
/-- E1: the result of [GS13] used in the proof of Proposition 4.1 (p. 7), restricted to
permutation matrices. -/
theorem gs13_permutations : GS13Permutations := by
  intro n σ
  obtain ⟨Gs, hGs, hσ⟩ := exists_X_pairs_mulVec σ
  refine ⟨Gs, hGs, ext_mulVec fun x => ?_⟩
  rw [Matrix.permMatrix_mulVec, hσ]

#print axioms gs13_permutations
