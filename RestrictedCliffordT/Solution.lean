import RestrictedCliffordT.Solution.DyadicCase
import RestrictedCliffordT.Solution.DSqrt2Case
import RestrictedCliffordT.Solution.DISqrt2Case
import RestrictedCliffordT.Solution.DICase
import RestrictedCliffordT.Solution.SuperGaussian
import RestrictedCliffordT.Solution.SuperIntegral
import RestrictedCliffordT.Solution.Permutations
import RestrictedCliffordT.Solution.Characterizations
import RestrictedCliffordT.Solution.BBC95
import RestrictedCliffordT.Solution.GrayCode
import RestrictedCliffordT.Solution.AncillaFreeChar
import RestrictedCliffordT.Solution.CliffordT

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

/-! ## E2: two-level X gates from Gray codes ([NC, Sec. 4.5.2]) -/

open Sol in
/-- E2: the Gray code construction ([NC, Sec. 4.5.2]) used in the proof of Proposition 4.1
(p. 7). See `Solution/GrayCode.lean`. -/
theorem gray_code : GrayCode := multiLevel_X_mem_gray

#print axioms gray_code

/-! ## E3: CᵏX with one dirty ancilla ([BBC95]) -/

open Sol in
/-- E3: the result of [BBC95] used in the proof of Proposition 4.1 (p. 7). Proved by repeated
use of [BBC95], Lemma 7.3 (see `Solution/BBC95.lean`). -/
theorem bbc95 : BBC95 := representsDirty_ctrlX

#print axioms bbc95

/-! ## Circuit characterizations (§5 corollaries and §1) -/

open Sol in
/-- Corollary 5.6 (p. 10). The paper gives no proof (see `Solution/Characterizations.lean`).
The single-ancilla part has n ≥ 1, and the case n = 0 of the "if" direction uses two clean
ancillas (FINDINGS.md, I10). -/
theorem cor_5_6 (n : ℕ)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨2, HH⟩} n m V) ↔
      V ∈ unitaryOver D n) ∧
    (1 ≤ n → (∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨2, HH⟩} n m V) →
      RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨2, HH⟩} n 1 V) := by
  -- "only if": the gates have entries in D
  have honly : ∀ m, RepresentsClean gatesHH n m V → V ∈ unitaryOver D n := fun m h =>
    unitaryOver_of_represents (R := Dring) (fun g hg => by
      simp only [gatesHH, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl | rfl
      exacts [MatIn_X, MatIn_CX, MatIn_CCX, fun i j => HH_D i j]) h
  -- "if", n ≥ 1: Theorem 5.5 and Proposition 4.4, with one clean ancilla
  have hif : 1 ≤ n → V ∈ unitaryOver D n → RepresentsClean gatesHH n 1 V := fun hn hV =>
    representsClean_of_generators
      (fun g hg => by
        obtain ⟨k, hk, hR⟩ := prop_4_4 gray_code bbc95 n hn hg
        exact cleanCirc_of_represents hk hR)
      (fun _ hg => generatorsDyadicRing_order hg) hV.1 (thm_5_5 _ V hV.1 hV.2)
  refine ⟨⟨fun ⟨m, h⟩ => honly m h, fun hV => ?_⟩, fun hn ⟨m, h⟩ => hif hn (honly m h)⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- n = 0: Theorem 5.5 and the two-ancilla circuit for [−1] (FINDINGS.md, I10)
    refine ⟨2, representsClean_of_generators (fun g hg => ?_)
      (fun _ hg => generatorsDyadicRing_order hg) hV.1
      (thm_5_5 _ V hV.1 hV.2)⟩
    rcases hg with (⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩
    · beta_reduce
      rw [mL_negOne_zero]
      exact negOne_two_ancillas
    · exact absurd (Fintype.card_le_of_embedding a) (by simp)
    · exact absurd (Fintype.card_le_of_embedding a) (by simp)
  · exact ⟨1, hif hn hV⟩

#print axioms cor_5_6

open Sol in
/-- Corollary 5.11 (p. 12). The paper gives no proof: Theorem 5.10 and Corollary 4.5. -/
theorem cor_5_11 (n : ℕ)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩} n m V) ↔
      (V ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ ∧
        ∃ (q : ℕ) (W : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
          (∀ i j, W i j ∈ Zint) ∧ V = (1 / (Real.sqrt 2 : ℂ) ^ q) • W)) ∧
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩} n m V) →
      RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩} n 1 V) := by
  refine charac_of (fun m h => sqrt2Denom_of_represents (R := Zring) (fun g hg => ?_) h)
    (fun ⟨hV, hW⟩ => representsClean_of_generators
      (fun g hg => by
        obtain ⟨k, hk, hR⟩ := cor_4_5 gray_code bbc95 n hg
        exact cleanCirc_of_represents hk hR)
      (fun _ hg => generatorsSuperIntegral_order hg) hV (thm_5_10 _ V hV hW))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl
  exacts [ScaledIn.of_matIn MatIn_X, ScaledIn.of_matIn MatIn_CX, ScaledIn.of_matIn MatIn_CCX,
    scaledIn_H]

#print axioms cor_5_11

open Sol in
/-- Corollary 5.16 (p. 13). The paper gives no proof: Theorem 5.15 and Proposition 4.8. -/
theorem cor_5_16 (n : ℕ)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩, ⟨2, CH⟩} n m V) ↔
      V ∈ unitaryOver DSqrt2 n) ∧
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩, ⟨2, CH⟩} n m V) →
      RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩, ⟨2, CH⟩} n 1 V) := by
  refine charac_of (fun m h => unitaryOver_of_represents (R := DSqrt2ring) (fun g hg => ?_) h)
    (fun hV => representsClean_of_generators
      (fun g hg => by
        obtain ⟨k, hk, hR⟩ := prop_4_8 gray_code bbc95 n hg
        exact cleanCirc_of_represents hk hR)
      (fun _ hg => generatorsDSqrt2_order hg) hV.1 (thm_5_15 _ V hV.1 hV.2))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl
  exacts [MatIn_X, MatIn_CX, MatIn_CCX, H_DSqrt2, MatIn_directSum MatIn_one H_DSqrt2]

#print axioms cor_5_16

open Sol in
/-- Corollary 5.21 (p. 14). The paper gives no proof: Theorem 5.20 and Proposition 4.9. -/
theorem cor_5_21 (n : ℕ)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, F⟩} n m V) ↔
      V ∈ unitaryOver DISqrt2 n) ∧
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, F⟩} n m V) →
      RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, F⟩} n 1 V) := by
  refine charac_of (fun m h => unitaryOver_of_represents (R := DISqrt2ring) (fun g hg => ?_) h)
    (fun hV => representsClean_of_generators
      (fun g hg => by
        obtain ⟨k, hk, hR⟩ := prop_4_9 gray_code bbc95 n hg
        exact cleanCirc_of_represents hk hR)
      (fun _ hg => generatorsDISqrt2_order hg) hV.1 (thm_5_20 _ V hV.1 hV.2))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl
  exacts [MatIn_X, MatIn_CX, MatIn_CCX, F_DISqrt2]

#print axioms cor_5_21

open Sol in
/-- Corollary 5.22 (p. 14). "Only if" as in the paper; "if" reuses Theorem 5.20 and the
Appendix A.1 circuits (FINDINGS.md, D4). -/
theorem cor_5_22 (n : ℕ) (hn : 4 ≤ n)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hV : V ∈ unitaryOver DISqrt2 n) :
    RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, F⟩} n 0 V ↔ V.det = 1 :=
  cor_5_22_sol n hn V hV

#print axioms cor_5_22

open Sol in
/-- Corollary 5.27 (p. 16). The paper gives no proof: Theorem 5.26 and Proposition 4.6. -/
theorem cor_5_27 (n : ℕ)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, omegaH⟩, ⟨1, S⟩} n m V) ↔
      V ∈ unitaryOver DI n) ∧
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, omegaH⟩, ⟨1, S⟩} n m V) →
      RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, omegaH⟩, ⟨1, S⟩} n 1 V) := by
  refine charac_of (fun m h => unitaryOver_of_represents (R := DIring) (fun g hg => ?_) h)
    (fun hV => representsClean_of_generators
      (fun g hg => by
        obtain ⟨k, hk, hR⟩ := prop_4_6 gray_code bbc95 n hg
        exact cleanCirc_of_represents hk hR)
      (fun _ hg => generatorsDI_order hg) hV.1 (thm_5_26 _ V hV.1 hV.2))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl
  exacts [MatIn_X, MatIn_CX, MatIn_CCX, omegaH_DI, MatIn_S_DI]

#print axioms cor_5_27

open Sol in
/-- Corollary 5.28 (p. 16). "Only if" as in the paper; "if" reuses Theorem 5.26 and the
Appendix A.2 circuits (FINDINGS.md, D4). -/
theorem cor_5_28 (n : ℕ) (hn : 4 ≤ n)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hV : V ∈ unitaryOver DI n) :
    RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, omegaH⟩, ⟨1, S⟩} n 0 V ↔ V.det = 1 :=
  cor_5_28_sol n hn V hV

#print axioms cor_5_28

open Sol in
/-- Corollary 5.31 (p. 16). The paper gives no proof: Theorem 5.30 and Corollary 4.7. -/
theorem cor_5_31 (n : ℕ)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩, ⟨1, S⟩} n m V) ↔
      (V ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ ∧
        ∃ (q : ℕ) (W : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
          (∀ i j, W i j ∈ ZI) ∧ V = (1 / (Real.sqrt 2 : ℂ) ^ q) • W)) ∧
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩, ⟨1, S⟩} n m V) →
      RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩, ⟨1, S⟩} n 1 V) := by
  refine charac_of (fun m h => sqrt2Denom_of_represents (R := ZIring) (fun g hg => ?_) h)
    (fun ⟨hV, hW⟩ => representsClean_of_generators
      (fun g hg => by
        obtain ⟨k, hk, hR⟩ := cor_4_7 gray_code bbc95 n hg
        exact cleanCirc_of_represents hk hR)
      (fun _ hg => generatorsSuperGaussian_order hg) hV (thm_5_30 _ V hV hW))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl
  exacts [ScaledIn.of_matIn MatIn_X, ScaledIn.of_matIn MatIn_CX, ScaledIn.of_matIn MatIn_CCX,
    scaledIn_H, ScaledIn.of_matIn MatIn_S_ZI]

#print axioms cor_5_31

set_option linter.unusedVariables false in
open Sol in
/-- §1, Theorem (p. 2), item (i): Corollary 5.6, with ℤ[1/2] = D. -/
theorem thm_intro_i (n : ℕ)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨2, HH⟩} n m V) ↔
      V ∈ unitaryOver Zhalf n) ∧
    (1 ≤ n → (∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨2, HH⟩} n m V) →
      RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨2, HH⟩} n 1 V) := by
  rw [Zhalf_eq]
  exact cor_5_6 n V

#print axioms thm_intro_i

set_option linter.unusedVariables false in
open Sol in
/-- §1, Theorem (p. 2), item (ii): Corollary 5.16, with ℤ[1/√2] = D[√2]. -/
theorem thm_intro_ii (n : ℕ)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩, ⟨2, CH⟩} n m V) ↔
      V ∈ unitaryOver ZinvSqrt2 n) ∧
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩, ⟨2, CH⟩} n m V) →
      RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩, ⟨2, CH⟩} n 1 V) := by
  rw [ZinvSqrt2_eq]
  exact cor_5_16 n V

#print axioms thm_intro_ii

set_option linter.unusedVariables false in
open Sol in
/-- §1, Theorem (p. 2), item (iii): Corollary 5.21, with ℤ[1/i√2] = D[i√2]. -/
theorem thm_intro_iii (n : ℕ)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, F⟩} n m V) ↔
      V ∈ unitaryOver ZinvISqrt2 n) ∧
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, F⟩} n m V) →
      RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, F⟩} n 1 V) := by
  rw [ZinvISqrt2_eq]
  exact cor_5_21 n V

#print axioms thm_intro_iii

set_option linter.unusedVariables false in
open Sol in
/-- §1, Theorem (p. 2), item (iv): Corollary 5.27, with ℤ[1/2, i] = D[i]. -/
theorem thm_intro_iv (n : ℕ)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, omegaH⟩, ⟨1, S⟩} n m V) ↔
      V ∈ unitaryOver ZhalfI n) ∧
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, omegaH⟩, ⟨1, S⟩} n m V) →
      RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, omegaH⟩, ⟨1, S⟩} n 1 V) := by
  rw [ZhalfI_eq]
  exact cor_5_27 n V

#print axioms thm_intro_iv

open Sol in
/-- §1, Corollary (p. 2), item (i): Corollary 5.11. -/
theorem cor_intro_i (n : ℕ)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩} n m V) ↔
      ∃ (q : ℕ) (W : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
        (∀ i j, W i j ∈ Zint) ∧ V = (1 / (Real.sqrt 2 : ℂ) ^ q) • W) ∧
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩} n m V) →
      RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩} n 1 V) := by
  obtain ⟨hiff, hone⟩ := cor_5_11 n V
  exact ⟨⟨fun h => (hiff.1 h).2, fun h => hiff.2 ⟨hV, h⟩⟩, hone⟩

#print axioms cor_intro_i

open Sol in
/-- §1, Corollary (p. 2), item (ii): Corollary 5.31. -/
theorem cor_intro_ii (n : ℕ)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩, ⟨1, S⟩} n m V) ↔
      ∃ (q : ℕ) (W : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
        (∀ i j, W i j ∈ ZI) ∧ V = (1 / (Real.sqrt 2 : ℂ) ^ q) • W) ∧
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩, ⟨1, S⟩} n m V) →
      RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩, ⟨1, S⟩} n 1 V) := by
  obtain ⟨hiff, hone⟩ := cor_5_31 n V
  exact ⟨⟨fun h => (hiff.1 h).2, fun h => hiff.2 ⟨hV, h⟩⟩, hone⟩

#print axioms cor_intro_ii

open Sol in
/-- §1, Corollary (p. 2), ancilla-free, item (i) for n ≥ 4: Corollary 5.22, with
ℤ[1/i√2] = D[i√2]. -/
theorem cor_intro_anc_free_i (n : ℕ) (hn : 4 ≤ n)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, F⟩} n 0 V ↔
      V ∈ unitaryOver ZinvISqrt2 n ∧ V.det = 1 :=
  cor_intro_anc_free_i_sol n hn V hV

#print axioms cor_intro_anc_free_i

open Sol in
/-- §1, Corollary (p. 2), ancilla-free, item (ii) for n ≥ 4: Corollary 5.28, with
ℤ[1/2, i] = D[i]. -/
theorem cor_intro_anc_free_ii (n : ℕ) (hn : 4 ≤ n)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, omegaH⟩, ⟨1, S⟩} n 0 V ↔
      V ∈ unitaryOver ZhalfI n ∧ V.det = 1 :=
  cor_intro_anc_free_ii_sol n hn V hV

#print axioms cor_intro_anc_free_ii

open Sol in
/-- §1, Corollary (p. 2), last sentence, item (i) with 1 ≤ n ≤ 3. The paper gives no proof. -/
theorem cor_intro_anc_free_i_small (n : ℕ) (hn1 : 1 ≤ n) (hn : n < 4)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, F⟩} n 0 V ↔
      V ∈ unitaryOver ZinvISqrt2 n :=
  cor_intro_anc_free_i_small_sol n hn1 hn V hV

#print axioms cor_intro_anc_free_i_small

open Sol in
/-- §1, Corollary (p. 2), last sentence, item (ii) with n = 1. The paper gives no proof. -/
theorem cor_intro_anc_free_ii_one (n : ℕ) (hn : n = 1)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, omegaH⟩, ⟨1, S⟩} n 0 V ↔
      V ∈ unitaryOver ZhalfI n :=
  cor_intro_anc_free_ii_one_sol n hn V hV

#print axioms cor_intro_anc_free_ii_one

open Sol in
/-- §1, Corollary (p. 2), last sentence: false for item (ii) with n = 2 and n = 3. -/
theorem cor_intro_anc_free_ii_counter (n : ℕ) (hn : n = 2 ∨ n = 3) :
    Matrix.diagonal (fun j : Fin (2 ^ n) => if (j : ℕ) = 0 then Complex.I else 1) ∈
        unitaryOver ZhalfI n ∧
      ¬ RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, omegaH⟩, ⟨1, S⟩} n 0
        (Matrix.diagonal (fun j : Fin (2 ^ n) => if (j : ℕ) = 0 then Complex.I else 1)) :=
  cor_intro_anc_free_ii_counter_sol n hn

#print axioms cor_intro_anc_free_ii_counter

/-! ## Further statements of the paper

These are not restated in `Spec/Challenge.lean`. They cover the paper's other claims:
the definitions and examples of §2–§3, the remark after Lemma 5.8, the forms (6), (8) and
(11), Lemmas A.1, A.2, A.5 and A.6, and the small-n cases of Propositions A.3, A.4 and A.9. The
proofs are in `Solution/Background.lean` and `Solution/CliffordT.lean`. -/

#print axioms Sol.prop_3_4_a
#print axioms Sol.prop_3_4_b
#print axioms Sol.prop_3_4_c
#print axioms Sol.prop_3_4_d
#print axioms Sol.representsClean_of_representsDirty
#print axioms Sol.Z_mod_four
#print axioms Sol.odd_iff_sq_mod_four
#print axioms Sol.add_sub_cong_zero_ring
#print axioms Sol.ldeR_spec_of_exists
#print axioms Sol.HasForm.ldeR_spec
#print axioms Sol.H_strictly_outside
#print axioms Sol.DI_slightly_smaller
#print axioms Sol.remark_5_8_counterexample
#print axioms Sol.remark_5_8
#print axioms Sol.form_6
#print axioms Sol.form_8
#print axioms Sol.form_11
#print axioms Sol.lemma_A_1
#print axioms Sol.lemma_A_2
#print axioms Sol.lemma_A_5
#print axioms Sol.lemma_A_6
#print axioms Sol.prop_A_3_one
#print axioms Sol.prop_A_4_two
#print axioms Sol.prop_A_9_two
#print axioms Sol.prop_A_9_two_not_without_CS
#print axioms Sol.rings_lattice
#print axioms Sol.Domega_form
#print axioms Sol.rings_overview
#print axioms Sol.F_eq_SHT
#print axioms Sol.cliffordT_only_if
