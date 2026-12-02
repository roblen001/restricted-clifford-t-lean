import Mathlib

/-!
# Rings (human-reviewed)

The rings of §3.1 of the paper, as subsets of ℂ.
-/

/- "The ring of dyadic fractions D is defined as
             D = { u / 2^q | u ∈ ℤ, q ∈ ℕ }."
-/
def D : Set ℂ :=
  -- all complex numbers u / 2^q with u ∈ ℤ and q ∈ ℕ; (u : ℂ) views the integer u in ℂ,
  -- so the division is ordinary division in ℂ, not integer division
  { (u : ℂ) / 2 ^ q | (u : ℤ) (q : ℕ) }

/- "Let
      • D[√2] = { x₀ + x₁√2 | x₀, x₁ ∈ D },
      …"
-/
def DSqrt2 : Set ℂ :=
  -- all x₀ + x₁√2 with x₀ ∈ D and x₁ ∈ D; √2 is Real.sqrt 2 (the positive root) viewed in ℂ
  { x₀ + x₁ * (Real.sqrt 2 : ℂ) | (x₀ ∈ D) (x₁ ∈ D) }
