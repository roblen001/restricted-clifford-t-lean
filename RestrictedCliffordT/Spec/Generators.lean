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

/- "Thus the relevant generators are now
      { (−1)_[a], X_[a,b], (H ⊗ H)_[a,b,c,d], I_{n/2} ⊗ H }        (5)
    where a, b, c, and d are distinct elements of [n], and I_{n/2} ⊗ H is only
    well-defined when n is even."
-/
noncomputable def generatorsSuperIntegral (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  -- (−1)_[a]
  Set.range (fun a : Fin 1 ↪ Fin n => multiLevel negOne a) ∪
  -- X_[a,b], a ≠ b
  Set.range (fun a : Fin 2 ↪ Fin n => multiLevel X a) ∪
  -- (H ⊗ H)_[a,b,c,d], all distinct
  Set.range (fun a : Fin 4 ↪ Fin n => multiLevel HH a) ∪
  -- I_{n/2} ⊗ H, only when n = m · 2 for some m.
  -- finCongr h is the relabelling Fin (m * 2) → Fin n that sends index k to index k.
  -- It changes only the type label, not the number,
  -- e.g. index 3 of type Fin (2 * 2) becomes index 3 of type Fin 4.
  -- Matrix.reindex applies that relabelling to the rows (first argument) and to the
  -- columns (second argument).
  { G | ∃ (m : ℕ) (h : m * 2 = n), G = Matrix.reindex (finCongr h) (finCongr h) (IHalfH m) }

/- "We now use √2-denominator exponents and the relevant generators are
      { (−1)_[a], X_[a,b], H_[a,b] }        (7)
    where a and b are distinct elements of [n]."
-/
noncomputable def generatorsDSqrt2 (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  -- (−1)_[a]
  Set.range (fun a : Fin 1 ↪ Fin n => multiLevel negOne a) ∪
  -- X_[a,b], a ≠ b
  Set.range (fun a : Fin 2 ↪ Fin n => multiLevel X a) ∪
  -- H_[a,b], a ≠ b -- since sqrt 2 is allowed in Dsqrt two we can now use H gate instead of H ⊗ H
  Set.range (fun a : Fin 2 ↪ Fin n => multiLevel H a)

/- "We now use i√2-denominator exponents and the relevant generators are
      { (−1)_[a], X_[a,b], F_[a,b] }        (9)
    where a and b are distinct elements of [n]."
-/
noncomputable def generatorsDISqrt2 (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  -- (−1)_[a]
  Set.range (fun a : Fin 1 ↪ Fin n => multiLevel negOne a) ∪
  -- X_[a,b], a ≠ b
  Set.range (fun a : Fin 2 ↪ Fin n => multiLevel X a) ∪
  -- F_[a,b], a ≠ b
  Set.range (fun a : Fin 2 ↪ Fin n => multiLevel F a)

/- "The relevant set of generators is
      { i_[a], X_[a,b], ωH_[a,b] }        (10)
    where a and b are distinct elements of [n]."
-/
noncomputable def generatorsDI (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  -- i_[a]
  Set.range (fun a : Fin 1 ↪ Fin n => multiLevel iGate a) ∪
  -- X_[a,b], a ≠ b
  Set.range (fun a : Fin 2 ↪ Fin n => multiLevel X a) ∪
  -- ωH_[a,b], a ≠ b
  Set.range (fun a : Fin 2 ↪ Fin n => multiLevel omegaH a)

/- "The relevant generators are now
      { i_[a], X_[a,b], ωH_[a,b], ωI_n }.        (13)"
-/
noncomputable def generatorsSuperGaussian (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  -- i_[a]
  Set.range (fun a : Fin 1 ↪ Fin n => multiLevel iGate a) ∪
  -- X_[a,b], a ≠ b
  Set.range (fun a : Fin 2 ↪ Fin n => multiLevel X a) ∪
  -- ωH_[a,b], a ≠ b
  Set.range (fun a : Fin 2 ↪ Fin n => multiLevel omegaH a) ∪
  -- ωI_n
  {omegaI n}
