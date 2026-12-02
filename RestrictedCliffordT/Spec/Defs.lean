import Mathlib

/-!
# Definitions (human-reviewed)

Only the definitions needed to *state* the results in `Challenge.lean`.
-/

/- "The ring of dyadic fractions D is defined as
             D = { u / 2^q | u ∈ ℤ, q ∈ ℕ }."
-/
def D : Set ℂ :=
  -- all complex numbers u / 2^q with u ∈ ℤ and q ∈ ℕ; (u : ℂ) views the integer u in ℂ,
  -- so the division is ordinary division in ℂ, not integer division
  { (u : ℂ) / 2 ^ q | (u : ℤ) (q : ℕ) }

/- "Let W be an n × n unitary matrix, let n ≤ n', and let a₁, …, a_n ∈ [n']. The
    n-level matrix of type W is the n' × n' unitary matrix W_[a₁,…,a_n] defined by

      (W_[a₁,…,a_n])_{j,k} = W_{j',k'}   if j = a_{j'} and k = a_{k'}
                             I_{j,k}     otherwise."
-/
-- The hypothesis "W is unitary" is dropped. The formula never uses it, and the
-- definition is only applied to the unitary gates −1, X and H ⊗ H.
-- a is injective (a₁, …, a_n distinct), which also gives n ≤ n'.
def multiLevel {n n' : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (a : Fin n ↪ Fin n') :
    Matrix (Fin n') (Fin n') ℂ :=
  fun j k =>
    -- if j = a_{j'} and k = a_{k'} for some j', k'
    if h : j ∈ Set.range a ∧ k ∈ Set.range a then
      -- then W_{j',k'}, where j' is the index with a_{j'} = j (and likewise k')
      W (a.invOfMemRange ⟨j, h.1⟩) (a.invOfMemRange ⟨k, h.2⟩)
    else
      -- otherwise I_{j,k}
      (1 : Matrix (Fin n') (Fin n') ℂ) j k

/- "Let ζ be an m-th root of unity. We sometimes call ζ a global phase of order m. We
    think of these global phases as gates acting on 0 qubits and in what follows we
    will be especially interested in the global phases of order 2, 4, and 8, which we
    denote −1, i, and ω, respectively."
-/
def negOne : Matrix (Fin 1) (Fin 1) ℂ := !![-1] -- !! is notation to construct matrix explicitly

/- "we will also use the single-qubit gates H and X defined by
      H = (1/√2) [ 1  1 ;  1 −1 ]   and   X = [ 0 1 ; 1 0 ]."
-/
noncomputable def H : Matrix (Fin 2) (Fin 2) ℂ :=
  -- the scalar 1/√2 (Real.sqrt 2, the positive real root, viewed in ℂ) times [1 1; 1 −1]
  (1 / (Real.sqrt 2 : ℂ)) • !![1, 1; 1, -1]
def X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

open scoped Kronecker

/- "We will also make use of the two-qubit H ⊗ H gate" -/
noncomputable def HH : Matrix (Fin 4) (Fin 4) ℂ :=
  -- Relabels the row and column indices of H ⊗ H from Fin 2 × Fin 2 to Fin 4.
  Matrix.reindex finProdFinEquiv finProdFinEquiv (H ⊗ₖ H)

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
