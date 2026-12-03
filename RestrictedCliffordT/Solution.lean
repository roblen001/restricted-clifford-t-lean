import RestrictedCliffordT.Solution.DyadicCase
import RestrictedCliffordT.Solution.DSqrt2Case
import RestrictedCliffordT.Solution.DISqrt2Case
import RestrictedCliffordT.Solution.DICase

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
