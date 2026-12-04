import RestrictedCliffordT.Spec.Gates

/-!
# Circuits (human-reviewed)

Circuits, ancillas (§4 of the paper) and U_{2ⁿ}(R) (§1).

Conventions (decision Q3): a gate may act on any wires, in any order; wire 0 (the paper's
wire 1) is the most significant bit of a basis index; the ancillas are the wires after the
n data wires.

How a circuit diagram translates into Lean (wires are numbered from 0, as in Lean):

    wire 0 ──[H]───●───     wire    = a qubit = one bit of a basis index
                   │        gate    = a 2^k × 2^k matrix on k of the wires   (`Gate`)
    wire 1 ───────[X]──     circuit = the product of its gates, each placed on its wires

    matrix = placed CX [0, 1] * placed H [0]     (right to left: the first gate is rightmost)

The rows and columns of a circuit's matrix are the 2^w basis states, not the wires:

    index   0      1      2      3
    state  |00⟩   |01⟩   |10⟩   |11⟩      (first bit = wire 0, second bit = wire 1)
-/

-- for the notation M *ᵥ v (a matrix times a vector, Matrix.mulVec)
open scoped Matrix

/- "We think of these global phases as gates acting on 0 qubits" -/
-- A gate on k qubits is a 2^k × 2^k matrix, e.g. ⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩.
-- A global phase is a gate on k = 0 qubits, a 1 × 1 matrix such as negOne.
abbrev Gate : Type := Σ k : ℕ, Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ

-- The bits of a basis index on w wires, wire 0 first (most significant),
-- e.g. for w = 3 the index 6 = 110 in binary has bits (1, 1, 0).
-- finFunctionFinEquiv writes a number by its binary digits, least significant first;
-- Fin.revPerm reverses the order of the wires, so the most significant digit comes first.
def bits {w : ℕ} : Fin (2 ^ w) ≃ (Fin w → Fin 2) :=
  finFunctionFinEquiv.symm.trans (Equiv.arrowCongr Fin.revPerm (Equiv.refl (Fin 2)))

/- "As usual, circuits are built from gates through composition and tensor product." -/
-- One gate g of a circuit, sitting on the wires a (a 0 is g's first wire, a 1 its second, …),
-- with plain wire (the identity) on all other wires (decision Q3).
-- Entry (i, j) is 0 unless i and j have the same bits on the other wires; then it is the
-- entry of g at the bits of i and j on the wires a.
--
--   placed X [1]:                    placed X [0]:
--     wire 0 ───────                   wire 0 ──[X]──
--     wire 1 ──[X]──                   wire 1 ───────
--
--     [ 0 1 0 0 ]                      [ 0 0 1 0 ]
--     [ 1 0 0 0 ]  = I ⊗ X             [ 0 0 0 1 ]  = X ⊗ I
--     [ 0 0 0 1 ]  (X as a block,      [ 1 0 0 0 ]  (X's entries spread out:
--     [ 0 0 1 0 ]   twice)             [ 0 1 0 0 ]   |0b⟩ ↔ |1b⟩)
--
--   placed CX [1, 0]: wire 1 is CX's first wire (control), wire 0 its second (target).
--     wire 0 ──[X]──
--               │
--     wire 1 ───●───
def placed {k w : ℕ} (g : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) (a : Fin k ↪ Fin w) :
    Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ :=
  fun i j =>
    if ∀ t, t ∉ Set.range a → bits i t = bits j t then
      g (bits.symm (bits i ∘ a)) (bits.symm (bits j ∘ a))
    else 0

-- The gates of G placed on w wires, on any wires in any order.
def placedGates (G : Set Gate) (w : ℕ) : Set (Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ) :=
  { M | ∃ g ∈ G, ∃ a : Fin g.1 ↪ Fin w, M = placed g.2 a }

-- The matrices of the circuits on w wires over the gate set G: products of placed gates.
--
--   composition (one gate after another):      tensor product (gates side by side):
--     wire 0 ──[H]───●───                        wire 0 ──[H]──
--                    │                           wire 1 ──[X]──
--     wire 1 ───────[X]──
--     = placed CX [0, 1] * placed H [0]          = H ⊗ X = placed H [0] * placed X [1]
def circuitMatrices (G : Set Gate) (w : ℕ) : Set (Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ) :=
  { D | ∃ Gs : List (Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ),
      (∀ M ∈ Gs, M ∈ placedGates G w) ∧ D = Gs.prod }

-- An N-dimensional state: a unit vector (an n-qubit state has N = 2ⁿ).
def IsState {N : ℕ} (ψ : Fin N → ℂ) : Prop := star ψ ⬝ᵥ ψ = 1

-- |ψ⟩|φ⟩: the first n wires carry ψ and the last m wires carry φ.
-- Entry i is ψ at the bits of i on the first n wires times φ at the bits on the last m,
-- e.g. for n = m = 1: |1⟩|0⟩ = |10⟩, the basis vector at index 2.
def kronVec {n m : ℕ} (ψ : Fin (2 ^ n) → ℂ) (φ : Fin (2 ^ m) → ℂ) : Fin (2 ^ (n + m)) → ℂ :=
  fun i => ψ (bits.symm fun t => bits i (Fin.castAdd m t)) *
    φ (bits.symm fun t => bits i (Fin.natAdd n t))

-- |0⟩^{⊗m}: the first basis vector of ℂ^(2^m), i.e. 1 at index 0 and 0 elsewhere.
def zeroState (m : ℕ) : Fin (2 ^ m) → ℂ := Pi.single ⟨0, by positivity⟩ 1

/- "An ancilla is a qubit used locally within a circuit but on which the global action of
    the circuit is trivial. We say that a 2ⁿ × 2ⁿ unitary matrix W is exactly represented
    by a circuit D using m clean ancillas if for any n-qubit state |ψ⟩,
      D|ψ⟩|0⟩^{⊗m} = (W|ψ⟩)|0⟩^{⊗m}."
-/
-- The circuit D is on n + m wires over the gate set G:
--
--     n data wires     |ψ⟩ ──┤   ├── W|ψ⟩        wires 0 … n − 1
--                            │ D │
--     m ancilla wires  |0⟩ ──┤   ├── |0⟩         wires n … n + m − 1
def RepresentsClean (G : Set Gate) (n m : ℕ) (W : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Prop :=
  W ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ ∧
  ∃ D ∈ circuitMatrices G (n + m), ∀ ψ : Fin (2 ^ n) → ℂ, IsState ψ →
    D *ᵥ kronVec ψ (zeroState m) = kronVec (W *ᵥ ψ) (zeroState m)

/- "If the circuit is independent of the initial state of the ancilla, it is said to accept
    a dirty ancilla. In particular, we say that a 2ⁿ × 2ⁿ unitary matrix W is exactly
    represented by a circuit D using m dirty ancillas if for any n-qubit state |ψ⟩ and any
    m-qubit state |φ⟩,
      D|ψ⟩|φ⟩ = (W|ψ⟩)|φ⟩."
-/
-- The ancillas may start in any state |φ⟩, and D must give it back unchanged:
--
--     n data wires     |ψ⟩ ──┤   ├── W|ψ⟩
--                            │ D │
--     m ancilla wires  |φ⟩ ──┤   ├── |φ⟩
def RepresentsDirty (G : Set Gate) (n m : ℕ) (W : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Prop :=
  W ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ ∧
  ∃ D ∈ circuitMatrices G (n + m), ∀ (ψ : Fin (2 ^ n) → ℂ) (φ : Fin (2 ^ m) → ℂ),
    IsState ψ → IsState φ → D *ᵥ kronVec ψ φ = kronVec (W *ᵥ ψ) φ

/- "Writing U_{2ⁿ}(R) for the group of 2ⁿ × 2ⁿ unitary matrices over a ring R" -/
-- As a set: the 2ⁿ × 2ⁿ unitary matrices with every entry in R.
def unitaryOver (R : Set ℂ) (n : ℕ) : Set (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :=
  { V | V ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ ∧ ∀ i j, V i j ∈ R }
