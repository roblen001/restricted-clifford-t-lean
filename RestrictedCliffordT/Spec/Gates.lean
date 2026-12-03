import RestrictedCliffordT.Spec.Rings

/-!
# Gates (human-reviewed)

The gates of §4 of the paper.
-/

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

/- "The last single-qubit gate we will use is the F gate defined below.
      F = (1/2) [ 1 + i√2  1 ;  1  −1 + i√2 ]."
-/
noncomputable def F : Matrix (Fin 2) (Fin 2) ℂ :=
  -- the scalar 1/2 times [1 + i√2, 1; 1, −1 + i√2], with i = Complex.I
  (1 / 2 : ℂ) • !![1 + Complex.I * (Real.sqrt 2 : ℂ), 1; 1, -1 + Complex.I * (Real.sqrt 2 : ℂ)]

open scoped Kronecker

/- "We will also make use of the two-qubit H ⊗ H gate" -/
noncomputable def HH : Matrix (Fin 4) (Fin 4) ℂ :=
  -- Relabels the row and column indices of H ⊗ H from Fin 2 × Fin 2 to Fin 4.
  Matrix.reindex finProdFinEquiv finProdFinEquiv (H ⊗ₖ H)

/- "… in what follows we will be especially interested in the global phases of order 2, 4,
    and 8, which we denote −1, i, and ω, respectively."
-/
def iGate : Matrix (Fin 1) (Fin 1) ℂ := !![Complex.I] -- the global phase i as a 1 × 1 matrix

/- "the characterization of Gaussian Clifford+T circuits as unitaries over D[i] requires the
    unusual ωH gate as a generator."
-/
noncomputable def omegaH : Matrix (Fin 2) (Fin 2) ℂ :=
  -- the global phase ω times H
  omega • H

/- "The relevant generators are now
      { i_[a], X_[a,b], ωH_[a,b], ωI_n }."
-/
noncomputable def omegaI (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  -- the global phase ω times the n × n identity matrix
  omega • (1 : Matrix (Fin n) (Fin n) ℂ)

/- "We extend the set of generators from (2) with a matrix of the form I ⊗ H. …
    I_{n/2} ⊗ H is only well-defined when n is even."
-/
noncomputable def IHalfH (m : ℕ) : Matrix (Fin (m * 2)) (Fin (m * 2)) ℂ :=
  -- I_m ⊗ H, of size m·2 = n; relabels the indices from Fin m × Fin 2 to Fin (m * 2),
  -- (a, b) ↦ 2a + b, so it is block-diagonal with m copies of H.
  -- finProdFinEquiv is a relabelling that changes the names of the indices,
  -- e.g. (0, 0) ↦ 0, (0, 1) ↦ 1, (1, 0) ↦ 2, (1, 1) ↦ 3.
  Matrix.reindex finProdFinEquiv finProdFinEquiv ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ H)
