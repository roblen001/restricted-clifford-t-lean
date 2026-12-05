import Mathlib

/-!
# Rings (human-reviewed)

The rings of §3.1 of the paper, and the rings of §1's Theorem, as subsets of ℂ.
-/

/- "We use ℤ to denote the ring of integers" -/
def Zint : Set ℂ :=
  -- the integers, viewed in ℂ
  Set.range (fun x : ℤ => (x : ℂ))

/- "Let
      …
      • ℤ[i] = { x₀ + x₁i | x₀, x₁ ∈ ℤ }, and
      …"
-/
def ZI : Set ℂ :=
  -- all x₀ + x₁i with x₀, x₁ integers viewed in ℂ, where i is Complex.I
  { (x₀ : ℂ) + x₁ * Complex.I | (x₀ : ℤ) (x₁ : ℤ) }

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

/- "…
      • D[i√2] = { x₀ + x₁i√2 | x₀, x₁ ∈ D },
      …"
-/
def DISqrt2 : Set ℂ :=
  -- all x₀ + x₁·i√2 with x₀ ∈ D and x₁ ∈ D; i is Complex.I, √2 is Real.sqrt 2 viewed in ℂ
  { x₀ + x₁ * (Complex.I * (Real.sqrt 2 : ℂ)) | (x₀ ∈ D) (x₁ ∈ D) }

/- "We define ω as ω = e^{iπ/4} = (1+i)/√2. Note that i is a 4-th root of unity and that
    ω is an 8-th root of unity."
-/
noncomputable def omega : ℂ :=
  -- e^{iπ/4}, with i = Complex.I and π = Real.pi
  -- The equality with (1+i)/√2 will be proved as a lemma in Solution.
  Complex.exp (Complex.I * Real.pi / 4)

/- "…
      • D[i] = { x₀ + x₁i | x₀, x₁ ∈ D }, and
      …"
-/
def DI : Set ℂ :=
  -- all x₀ + x₁i with x₀ ∈ D and x₁ ∈ D, where i is Complex.I
  { x₀ + x₁ * Complex.I | (x₀ ∈ D) (x₁ ∈ D) }

/- "we study circuits corresponding to unitary matrices over proper subrings of ℤ[1/√2, i],
    focusing on ℤ[1/2], ℤ[1/√2], ℤ[1/i√2], and ℤ[1/2, i]." (§1)
-/
-- The paper does not define the notation ℤ[…]. As usual, ℤ[x] (or ℤ[x, y]) is the smallest
-- subring of ℂ containing x (or x and y); every subring contains ℤ. Subring.closure s is the
-- smallest subring of ℂ containing the set s. These are the rings of §1's Theorem.
noncomputable def Zhalf : Set ℂ :=
  -- ℤ[1/2]
  Subring.closure {(1 / 2 : ℂ)}
noncomputable def ZinvSqrt2 : Set ℂ :=
  -- ℤ[1/√2], with √2 = Real.sqrt 2 viewed in ℂ
  Subring.closure {1 / (Real.sqrt 2 : ℂ)}
noncomputable def ZinvISqrt2 : Set ℂ :=
  -- ℤ[1/i√2], with i = Complex.I
  Subring.closure {1 / (Complex.I * (Real.sqrt 2 : ℂ))}
noncomputable def ZhalfI : Set ℂ :=
  -- ℤ[1/2, i]
  Subring.closure {(1 / 2 : ℂ), Complex.I}
