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
