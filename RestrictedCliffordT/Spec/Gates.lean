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

/- "The single-qubit phase gate of order m is defined as
      P_ζ = [ 1 0 ; 0 ζ ].
    We will be particularly interested in phase gates of order 2, 4, and 8 which we call the
    Z, S, and T gates, respectively. Hence
      … S = [ 1 0 ; 0 i ] …"
-/
-- S directly; P_ζ, Z and T are not needed by any statement.
def S : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, Complex.I]

/- The direct sum A ⊕ B (used by the paper in "CH = I₂ ⊕ H" below): the block-diagonal
   matrix [ A 0 ; 0 B ]. -/
def directSum {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℂ) (B : Matrix (Fin b) (Fin b) ℂ) :
    Matrix (Fin (a + b)) (Fin (a + b)) ℂ :=
  -- fromBlocks builds [ A 0 ; 0 B ] with indices Fin a ⊕ Fin b; finSumFinEquiv relabels them
  -- to Fin (a + b), the indices of A first, e.g. for a = b = 2: inl 1 ↦ 1, inr 0 ↦ 2.
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)

/- "We will also make use of the two-qubit H ⊗ H gate as well as the controlled gates
    defined below.
      CH = I₂ ⊕ H,   CX = I₂ ⊕ X,   and   CCX = I₆ ⊕ X.
    We will refer to these gates as the controlled-H gate, controlled-X or CNOT gate, and
    the doubly-controlled-X or Toffoli gate, respectively."
-/
-- As circuit symbols (● = control, wire 0 on top); each is [ I 0 ; 0 G ], so G acts only
-- when all controls are 1:
--
--     CH:  ──●──        CX:  ──●──        CCX:  ──●──
--            │                 │                  │
--          ──[H]─            ──[X]─             ──●──
--                                                 │
--                                               ──[X]─
noncomputable def CH : Matrix (Fin 4) (Fin 4) ℂ := directSum (1 : Matrix (Fin 2) (Fin 2) ℂ) H
def CX : Matrix (Fin 4) (Fin 4) ℂ := directSum (1 : Matrix (Fin 2) (Fin 2) ℂ) X
def CCX : Matrix (Fin 8) (Fin 8) ℂ := directSum (1 : Matrix (Fin 6) (Fin 6) ℂ) X

/- "In general, if G is a gate, then we write CⁿG for the n-control-G gate." -/
-- Not defined further in the paper. For a gate G on m qubits we take
-- CⁿG = I_{2^(n+m) − 2^m} ⊕ G, with the n controls on the first wires; this gives back
-- CX = C¹X, CCX = C²X and CH = C¹H above.
--
--     wire 0      ──●──
--      …            │        n controls
--     wire n − 1  ──●──
--                   │
--     m wires     ──[G]──    the gate G, applied when all n controls are 1
def ctrl (n : ℕ) {m : ℕ} (G : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    Matrix (Fin (2 ^ (n + m))) (Fin (2 ^ (n + m))) ℂ :=
  -- the size of I ⊕ G is (2^(n+m) − 2^m) + 2^m, which equals 2^(n+m)
  have h : 2 ^ (n + m) - 2 ^ m + 2 ^ m = 2 ^ (n + m) :=
    Nat.sub_add_cancel (Nat.pow_le_pow_right (by norm_num) (by omega))
  -- finCongr h relabels index k of Fin ((2^(n+m) − 2^m) + 2^m) as index k of Fin (2^(n+m))
  Matrix.reindex (finCongr h) (finCongr h)
    (directSum (1 : Matrix (Fin (2 ^ (n + m) - 2 ^ m)) (Fin (2 ^ (n + m) - 2 ^ m)) ℂ) G)
