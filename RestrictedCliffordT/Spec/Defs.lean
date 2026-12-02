import Mathlib

/-!
# Definitions (human-reviewed)

Only the definitions needed to *state* the results in `Challenge.lean`.
Each definition cites the place in the paper it comes from.

Paper: M. Amy, A. N. Glaudell, N. J. Ross, *Number-Theoretic Characterizations
of Some Restricted Clifford+T Circuits*, Quantum (2020), arXiv:1908.06076v3.
-/

/-
STATUS: definitions are stated in comments only. No Lean code has been written yet.

Each entry has:
  * Source: where the definition comes from.
  * Paper text: the paper's wording, copied from the arXiv v3 LaTeX source with the
    LaTeX turned into Unicode.
  * Meaning: the same content spelled out, adding nothing.

The paper uses some notions without defining them. For those, the definition is
taken from the reference the paper itself cites for quantum circuits, Nielsen &
Chuang (reference [31]), and the entry is marked "not defined in the paper".

The definitions in this file are exactly the notions needed to state Theorem 5.5,
plus the notions those depend on:

  "If V is an n-dimensional unitary matrix with entries in D, then there exist
   generators G₁, …, G_ℓ from (2) such that G₁ ⋯ G_ℓ V = I."      (Thm 5.5, §5.1)

What turns into Lean code. Each section repeats its tag on the line under the heading.

  Section                               Lean
  1. Notation (ℕ, ℤ, [n], ℂ)            NONE: notation to confirm (Lean/Mathlib already has it)
  2. Dyadic fractions D                 NEW DEFINITION
  3. Matrices, I, product, M†           NONE: notation to confirm (Mathlib already has it)
  4. Unitary                            NONE: Mathlib definition, to be checked against the paper
  5. Multi-level matrices W_[a]         NEW DEFINITION
  6. Gates −1, X, H                     NEW DEFINITION (three concrete matrices)
  7. ⊗ and H ⊗ H                        ⊗: NONE (Mathlib). H ⊗ H: NEW DEFINITION
  8. Generator set (2)                  NEW DEFINITION
-/

/- ## 1. Basic notation  (§3.1)

Lean: NONE. This is notation for you to confirm. Lean and Mathlib already provide ℕ,
ℤ and ℂ. [n] becomes the index type of the matrices, and how to encode it is
decided when we write the Lean code.

Paper text (§3.1): "We write ℕ for the set of nonnegative integers and if n ∈ ℕ we
write [n] for the set {1, …, n}. We use ℤ to denote the ring of integers and i to
denote the imaginary unit."

Meaning:
  * ℕ = {0, 1, 2, …}.
  * [n] = {1, …, n}. Indices start at 1, and [0] is empty.
  * ℤ is the ring of integers.
  * The paper never names its ambient number system, but all of its rings live
    inside ℂ: §3.1 defines ω = e^{iπ/4}, and Def 3.3 builds D[ω] ⊇ D. Unitarity is
    defined with the conjugate transpose (see 3). So matrix entries are complex
    numbers, and D is a subset of ℂ.
-/

/- ## 2. Dyadic fractions D  (Definition 3.2)

Lean: NEW DEFINITION.

Paper text: "The ring of dyadic fractions D is defined as
             D = { u / 2^q | u ∈ ℤ, q ∈ ℕ }."

Meaning: a number z is in D exactly when z = u / 2^q for some integer u and some
natural number q (q = 0 is allowed).

Phrases in the statement built from this:
  * "with entries in D" (Thm 5.5) and "a matrix over D" (§5.1) both mean that every
    entry of the matrix is in D.
-/

/- ## 3. Matrices, identity, product, conjugate transpose  (§3.2 and standard notions)

Lean: NONE. This is notation for you to confirm. Mathlib provides matrices
(`Matrix`), the identity (`1`), the matrix product (`*`) and the conjugate transpose
(`Matrix.conjTranspose`, written `ᴴ`).

Paper text (§3.2): "We write e_j for the j-th standard basis vector and M† for the
conjugate transpose of the matrix M. If R is a ring, we sometimes write R^{n×n'}
for the collection of n × n' matrices over R."

Meaning:
  * An "n-dimensional matrix" (Thm 5.5) is an n × n square matrix whose rows and
    columns are indexed by [n]. The paper uses the phrase this way in §3.2, where
    "a 2-dimensional unitary matrix" is written out as a 2 × 2 matrix.
  * M† is the conjugate transpose: (M†)_{j,k} = conj(M_{k,j}).
  * I is the n × n identity matrix: I_{j,k} = 1 if j = k, and 0 otherwise. The paper
    uses it in Def 3.7 and Thm 5.5 without defining it.
  * Products are ordinary matrix products, and G₁ ⋯ G_ℓ V multiplies in the order
    written. Also standard and not defined in the paper.
-/

/- ## 4. Unitary matrix  (not defined in the paper)

Lean: NONE. We use Mathlib's definition (`Matrix.unitaryGroup`), which still needs to
be checked against the definition below before we rely on it.

The paper uses "unitary" without defining it. For quantum circuits it sends the
reader to Nielsen & Chuang [31]: "A more detailed discussion of quantum circuits can
be found in Chapter 4 of [31]" (§4).

Definition (Nielsen & Chuang, *Quantum Computation and Quantum Information*, §2.1.6,
paraphrased): a matrix U is unitary if U†U = I.

Meaning: an n × n complex matrix U is unitary when U†U = I. For square matrices,
U†U = I is equivalent to UU† = I, since a one-sided inverse of a square matrix is
two-sided. So "U†U = I" and "U†U = UU† = I" describe exactly the same matrices.
-/

/- ## 5. Multi-level matrices  (Definition 3.7)

Lean: NEW DEFINITION.

Paper text: "Let W be an n × n unitary matrix, let n ≤ n', and let
a₁, …, a_n ∈ [n']. The n-level matrix of type W is the n' × n' unitary matrix
W_[a₁,…,a_n] defined by

    (W_[a₁,…,a_n])_{j,k} = W_{j',k'}   if j = a_{j'} and k = a_{k'}
                           I_{j,k}     otherwise."

Example from the paper (§3.2): if V is a 2 × 2 unitary, then in 3 dimensions
    V_[1,3] = [ v₁₁  0  v₁₂ ;
                 0   1   0  ;
                v₂₁  0  v₂₂ ].

Meaning: W_[a₁,…,a_n] is the n' × n' matrix that holds W's entries in rows and
columns a₁, …, a_n, in that order, and matches the identity everywhere else.

Notation: Def 3.7 calls the small size n and the large size n'. In (2) and Thm 5.5,
n is the large size, and the generators have small sizes 1, 2 and 4.
-/

/- ## 6. The gates −1, X, H  (§4)

Lean: NEW DEFINITION, one concrete matrix for each of the three gates.

Paper text (§4): "Let ζ be an m-th root of unity. We sometimes call ζ a global phase
of order m. We think of these global phases as gates acting on 0 qubits and in what
follows we will be especially interested in the global phases of order 2, 4, and 8,
which we denote −1, i, and ω, respectively."

Paper text (§4): "we will also use the single-qubit gates H and X defined by
     H = (1/√2) [ 1  1 ;  1 −1 ]   and   X = [ 0 1 ; 1 0 ]."

Meaning:
  * −1 is a gate on 0 qubits, so it is a 2⁰ × 2⁰ = 1 × 1 matrix: the gate −1 is the
    1 × 1 matrix [ −1 ]. This agrees with (2): (−1)_[a] has a single index, so by
    Def 3.7 its type is a 1 × 1 matrix.
  * X = [ 0 1 ; 1 0 ], a 2 × 2 matrix.
  * H = (1/√2) [ 1 1 ; 1 −1 ], a 2 × 2 matrix. √2 is the positive real square root.
-/

/- ## 7. Tensor product and H ⊗ H  (§4; ⊗ is not defined in the paper)

Lean: ⊗ needs no new code, because Mathlib provides it (`Matrix.kronecker`), but it
still has to be checked against the definition below. H ⊗ H is a NEW DEFINITION.

Paper text (§4): "We will also make use of the two-qubit H ⊗ H gate".

The paper does not define ⊗. Standard definition (Nielsen & Chuang §2.1.7,
paraphrased): if A is m × n and B is p × q, then A ⊗ B is the (mp) × (nq) block
matrix whose (j,k) block is A_{j,k} B. This is the Kronecker product.

Meaning, using (1/√2)(1/√2) = 1/2:
     H ⊗ H = (1/2) [ 1  1  1  1 ;
                     1 −1  1 −1 ;
                     1  1 −1 −1 ;
                     1 −1 −1  1 ]
-/

/- ## 8. The generator set (2)  (§5.1, equation (2))

Lean: NEW DEFINITION.

Paper text (§5.1): "every unitary over D can be expressed as a product of the
following generators
      { (−1)_[a], X_[a,b], (H ⊗ H)_[a,b,c,d] },                (2)
where a, b, c, and d are distinct elements of [n]."

Meaning: an n × n matrix G is a generator from (2) when it is one of
  * (−1)_[a]            for some a ∈ [n]                          (1-level, Def 3.7)
  * X_[a,b]             for some distinct a, b ∈ [n]              (2-level, Def 3.7)
  * (H ⊗ H)_[a,b,c,d]   for some pairwise distinct a, b, c, d ∈ [n] (4-level, Def 3.7)
-/

/- ## Not in this file

The paper defines these, but stating Thm 5.5 does not need them. They will be added
in `Solution.lean` once a proof needs them:
  * e_j (§3.2), used in Lemmas 5.1 and 5.4.
  * the forms (1) and (3), V = W / 2^q, and Def 3.8 (least denominator exponent),
    used in Lemmas 5.1–5.4.
  * "unit vector", used in Lemmas 5.1–5.4 and not defined in the paper.
  * ω, Defs 3.1 and 3.3, and the gates P_ζ, Z, S, T, F, CH, CX, …, which only other
    parts of the paper use.
-/
