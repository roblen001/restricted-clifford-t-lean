import RestrictedCliffordT.Spec.MultiLevel
import RestrictedCliffordT.Spec.Circuits

/-!
# Assumptions (human-reviewed)

Results from other papers that the paper cites without proof. Each one is a `def … : Prop`.

All three are proved: `Challenge.lean` states each one as a theorem (`gs13_permutations`,
`gray_code`, `bbc95`), so `lake comparator` checks the statements.

* E1 ([GS13], permutations) is used inside the proof of Proposition 4.1.
* E2 (Gray code) and E3 ([BBC95]) are used inside the proofs of Propositions 4.1 and 4.2, on
  which the §5 corollaries build. The statements in `Challenge.lean` do not take them as
  hypotheses.

The quotes keep the paper's reference numbers: [17] is [GS13] (Giles–Selinger), [31] is [NC]
(Nielsen–Chuang) and [9] is [BBC95] (Barenco et al.).
-/

/- E1. From the proof of Proposition 4.1: "By the Giles-Selinger algorithm [17] restricted
    to permutation matrices, V can be represented by a circuit over two-level X gates."
    Here V is "Any 2ⁿ × 2ⁿ permutation matrix" (statement of Proposition 4.1).

    [GS13], Section "Decomposition into two-level matrices": "If U = [ a b ; c d ] is a
    2 × 2-matrix and j ≠ ℓ, we write U_[j,ℓ] for the two-level n × n-matrix defined by
    [the identity, except for entries a, b, c, d in rows and columns j and ℓ] and we say that
    U_[j,ℓ] is a two-level matrix of type U."

    [GS13], Lemma 6 (Matrix decomposition): "Let U be a unitary n × n-matrix with entries in
    D[ω]. Then there exists a sequence U₁, …, U_h of one- and two-level unitary matrices of
    types X, H, T, and ω such that U = U₁ ⋯ U_h."
-/
-- Every 2ⁿ × 2ⁿ permutation matrix is a product of two-level X matrices X_[j,ℓ] (j ≠ ℓ).
-- A permutation matrix is σ.permMatrix ℂ for a permutation σ of the indices.
-- X_[j,ℓ] is multiLevel X a with a = (j, ℓ) injective, the same matrix as [GS13]'s
-- two-level matrix of type X.
def GS13Permutations : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin (2 ^ n))),
    ∃ Gs : List (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
      (∀ G ∈ Gs, G ∈ Set.range (fun a : Fin 2 ↪ Fin (2 ^ n) => multiLevel X a)) ∧
      σ.permMatrix ℂ = Gs.prod

/- E2. From the proof of Proposition 4.1: "each two-level X gate can be implemented over
    fully-controlled X and single-qubit gates by using a Gray code
    (see, e.g., [31, Sec. 4.5.2])."
-/
-- On w = k + 1 qubits: every two-level X gate X_[a,b] (a ≠ b) is the matrix of a circuit,
-- without ancillas, over X (the only single-qubit gate of Proposition 4.1's gate set) and
-- the fully-controlled X gate CᵏX, both placed on any wires in any order.
def GrayCode : Prop :=
  ∀ (k : ℕ) (a : Fin 2 ↪ Fin (2 ^ (k + 1))),
    multiLevel X a ∈ circuitMatrices {⟨1, X⟩, ⟨k + 1, ctrl k (m := 1) X⟩} (k + 1)

/- E3. From the proof of Proposition 4.1: "Each fully-controlled X gate can be implemented with
    one dirty ancilla by [9]"
-/
-- On w = k + 1 qubits: the fully-controlled X gate CᵏX is exactly represented over
-- {X, CX, CCX} (the gate set of Proposition 4.1) using 1 dirty ancilla.
def BBC95 : Prop :=
  ∀ k : ℕ, RepresentsDirty {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩} (k + 1) 1 (ctrl k (m := 1) X)
