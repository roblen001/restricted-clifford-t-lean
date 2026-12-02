import RestrictedCliffordT.Spec.MultiLevel
import RestrictedCliffordT.Spec.Gates

/-!
# Generator sets (human-reviewed)

The generator sets of §5 of the paper.
-/

/- "every unitary over D can be expressed as a product of the following generators
      { (−1)_[a], X_[a,b], (H ⊗ H)_[a,b,c,d] },        (2)
    where a, b, c, and d are distinct elements of [n]."
-/
noncomputable def generatorsDyadicRing (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  -- (−1)_[a]
  Set.range (fun a : Fin 1 ↪ Fin n => multiLevel negOne a) ∪
  -- X_[a,b], a ≠ b
  Set.range (fun a : Fin 2 ↪ Fin n => multiLevel X a) ∪
  -- (H ⊗ H)_[a,b,c,d], all distinct
  Set.range (fun a : Fin 4 ↪ Fin n => multiLevel HH a)
