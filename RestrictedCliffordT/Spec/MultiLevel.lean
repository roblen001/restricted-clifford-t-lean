import Mathlib

/-!
# Multi-level matrices (human-reviewed)

Definition 3.7 of the paper (§3.2).
-/

/- "Let W be an n × n unitary matrix, let n ≤ n', and let a₁, …, a_n ∈ [n']. The
    n-level matrix of type W is the n' × n' unitary matrix W_[a₁,…,a_n] defined by

      (W_[a₁,…,a_n])_{j,k} = W_{j',k'}   if j = a_{j'} and k = a_{k'}
                             I_{j,k}     otherwise."
-/
-- The hypothesis "W is unitary" is dropped. The formula never uses it, and W_[a] is unitary
-- whenever W is (`mL_unitary` in Solution/MultiLevel.lean).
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
