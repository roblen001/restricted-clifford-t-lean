import RestrictedCliffordT.Solution.Prop49
import RestrictedCliffordT.Solution.DyadicCase
import RestrictedCliffordT.Solution.DSqrt2Case
import RestrictedCliffordT.Solution.DISqrt2Case
import RestrictedCliffordT.Solution.DICase
import RestrictedCliffordT.Solution.SuperGaussian
import RestrictedCliffordT.Solution.SuperIntegral

/-!
# §5 corollaries and §1: the two directions (machine-checked)

The paper gives no proofs of Corollaries 5.6, 5.11, 5.16, 5.21, 5.27 and 5.31. Before
Theorem 5.5 it says that Theorem 5.5 "together with Proposition 4.4 establishes our
characterization". The two directions:
* **only if.** Every gate of the gate set has entries in the ring R (or is c^q times such a
  matrix, with c = 1/√2 for Corollaries 5.11 and 5.31). Placing gates on wires and multiplying
  them keeps this form, and the matrix a circuit represents is a block of the circuit's matrix.
* **if.** Theorem 5.x gives generators with G₁ ⋯ G_ℓ V = I. Each generator has finite order, so
  its inverse is a power of itself, and V = G_ℓ⁻¹ ⋯ G₁⁻¹ is a product of generators. Each
  generator has a circuit with one clean ancilla (Propositions 4.4–4.9, Corollaries 4.5 and
  4.7), and since the ancilla is returned to |0⟩ the circuits can be composed.
For Corollary 5.6 on 0 qubits, [−1] uses two clean ancillas (FINDINGS.md, I10).

For §1, the rings ℤ[1/2], ℤ[1/√2], ℤ[1/i√2] and ℤ[1/2, i] equal D, D[√2], D[i√2] and D[i].
-/

open Matrix

namespace Sol

/-! ## Only if: the entries of a circuit -/

section OnlyIf

variable {R : Subring ℂ}

/-- M = c^q • W for some q and some W with entries in R. -/
def ScaledIn (R : Subring ℂ) (c : ℂ) {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∃ (q : ℕ) (W : Matrix (Fin N) (Fin N) ℂ), MatIn R W ∧ M = c ^ q • W

lemma ScaledIn.of_matIn {c : ℂ} {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} (h : MatIn R M) :
    ScaledIn R c M :=
  ⟨0, M, h, by rw [pow_zero, one_smul]⟩

lemma ScaledIn.mul {c : ℂ} {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ} (hA : ScaledIn R c A)
    (hB : ScaledIn R c B) : ScaledIn R c (A * B) := by
  obtain ⟨p, U, hU, rfl⟩ := hA
  obtain ⟨q, W, hW, rfl⟩ := hB
  exact ⟨p + q, U * W, MatIn_mul hU hW, by rw [smul_mul_smul_comm, pow_add]⟩

lemma MatIn_placed {k w : ℕ} {g : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ} (hg : MatIn R g)
    (a : Fin k ↪ Fin w) : MatIn R (placed g a) := fun i j => by
  unfold placed
  split_ifs
  · exact hg _ _
  · exact R.zero_mem

lemma ScaledIn.place {c : ℂ} {k w : ℕ} {g : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ}
    (hg : ScaledIn R c g) (a : Fin k ↪ Fin w) : ScaledIn R c (placed g a) := by
  obtain ⟨q, W, hW, rfl⟩ := hg
  exact ⟨q, placed W a, MatIn_placed hW a, placed_smul _ _ _⟩

/-- If every gate of G is of the form c^q • W over R, so is every circuit over G. -/
lemma ScaledIn.circuit {c : ℂ} {G : Set Gate} (hG : ∀ g ∈ G, ScaledIn R c g.2) {w : ℕ}
    {M : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ} (hM : M ∈ circuitMatrices G w) :
    ScaledIn R c M := by
  obtain ⟨L, hL, rfl⟩ := hM
  induction L with
  | nil => exact ScaledIn.of_matIn MatIn_one
  | cons M L ih =>
    rw [List.prod_cons]
    obtain ⟨g, hg, a, rfl⟩ := hL M List.mem_cons_self
    exact (ScaledIn.place (hG g hg) a).mul (ih fun M hM => hL M (List.mem_cons_of_mem _ hM))

/-- A matrix represented by a circuit over G, with clean ancillas, has the same form. -/
lemma ScaledIn.of_represents {c : ℂ} {G : Set Gate} (hG : ∀ g ∈ G, ScaledIn R c g.2)
    {n m : ℕ} {V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (h : RepresentsClean G n m V) :
    ScaledIn R c V := by
  obtain ⟨D, hD, hV⟩ := entries_of_representsClean h
  obtain ⟨q, W, hW, rfl⟩ := ScaledIn.circuit hG hD
  refine ⟨q, W.submatrix (fun i => joinIdx i ⟨0, by positivity⟩)
    (fun j => joinIdx j ⟨0, by positivity⟩), fun i j => hW _ _, ?_⟩
  ext i j
  rw [hV i j]
  rfl

lemma matIn_of_scaledIn_one {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} (h : ScaledIn R 1 M) :
    MatIn R M := by
  obtain ⟨q, W, hW, rfl⟩ := h
  rwa [one_pow, one_smul]

lemma MatIn_directSum {a b : ℕ} {A : Matrix (Fin a) (Fin a) ℂ} {B : Matrix (Fin b) (Fin b) ℂ}
    (hA : MatIn R A) (hB : MatIn R B) : MatIn R (directSum A B) := fun i j => by
  simp only [directSum, reindex_apply, submatrix_apply]
  generalize finSumFinEquiv.symm i = x
  generalize finSumFinEquiv.symm j = y
  rcases x with x | x <;> rcases y with y | y
  · exact hA x y
  · exact R.zero_mem
  · exact R.zero_mem
  · exact hB x y

lemma MatIn_X : MatIn R X := fun i j => by
  fin_cases i <;> fin_cases j <;> simp [X, R.zero_mem, R.one_mem]

lemma MatIn_CX : MatIn R CX := MatIn_directSum MatIn_one MatIn_X

lemma MatIn_CCX : MatIn R CCX := MatIn_directSum MatIn_one MatIn_X

end OnlyIf

/-! ## If: from generators to a circuit with clean ancillas -/

section If

variable {G : Set Gate} {n m : ℕ}

/-- The matrices implemented by a circuit over G on n + m wires with m clean ancillas. -/
def CleanCirc (G : Set Gate) (n m : ℕ) : Set (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :=
  { M | ∃ D ∈ circuitMatrices G (n + m), CleanFor D M }

lemma cleanCirc_one : (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ∈ CleanCirc G n m :=
  ⟨1, one_mem_circuitMatrices G _, cleanFor_one⟩

lemma cleanCirc_mul {A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hA : A ∈ CleanCirc G n m)
    (hB : B ∈ CleanCirc G n m) : A * B ∈ CleanCirc G n m := by
  obtain ⟨D₁, hD₁, h₁⟩ := hA
  obtain ⟨D₂, hD₂, h₂⟩ := hB
  exact ⟨D₁ * D₂, mul_mem_circuitMatrices hD₁ hD₂, h₁.mul h₂⟩

lemma cleanCirc_pow {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hA : A ∈ CleanCirc G n m)
    (e : ℕ) : A ^ e ∈ CleanCirc G n m := by
  induction e with
  | zero => rw [pow_zero]; exact cleanCirc_one
  | succ e ih => rw [pow_succ]; exact cleanCirc_mul ih hA

lemma joinIdx_zero (i : Fin (2 ^ n)) : joinIdx (m := 0) i ⟨0, by positivity⟩ = i := by
  apply bits.injective
  funext t
  exact bits_joinIdx_castAdd i _ t

/-- A matrix represented with at most one clean ancilla has a circuit with exactly one. -/
lemma cleanCirc_of_represents {k : ℕ} (hk : k ≤ 1) {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (h : RepresentsClean G n k M) : M ∈ CleanCirc G n 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
  · obtain ⟨D, hD, hM⟩ := entries_of_representsClean h
    have hDM : D = M := by
      ext i j
      rw [hM i j, joinIdx_zero, joinIdx_zero]
    rw [← hDM]
    exact ⟨placed D (Fin.castAddEmb 1), placed_mem_of_mem hD _, cleanFor_placed D⟩
  · obtain ⟨-, D, hD, hDM⟩ := h
    refine ⟨D, hD, cleanFor_of_basis (B := placed M (Fin.castAddEmb 1)) (fun i => ?_)
      (cleanFor_placed M)⟩
    rw [hDM _ (isState_single i), cleanFor_placed M]

/-- If V⁻¹ is a product of generators, each of finite order and each implemented with m
clean ancillas, then V is implemented with m clean ancillas. -/
theorem representsClean_of_generators {gens : Set (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)}
    (hgen : ∀ g ∈ gens, g ∈ CleanCirc G n m) (hord : ∀ g ∈ gens, ∃ e, g ^ (e + 1) = 1)
    {V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hV : V ∈ unitaryGroup (Fin (2 ^ n)) ℂ)
    (hsyn : ∃ Gs : List (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
      (∀ g ∈ Gs, g ∈ gens) ∧ Gs.prod * V = 1) :
    RepresentsClean G n m V := by
  obtain ⟨Gs, hGs, hprod⟩ := hsyn
  have key : ∀ Gs : List (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ), (∀ g ∈ Gs, g ∈ gens) →
      Gs.prod * V ∈ CleanCirc G n m → V ∈ CleanCirc G n m := by
    intro Gs
    induction Gs with
    | nil => intro _ h; simpa using h
    | cons g L ih =>
      intro hL h
      obtain ⟨e, he⟩ := hord g (hL g List.mem_cons_self)
      apply ih (fun g' hg' => hL g' (List.mem_cons_of_mem _ hg'))
      have h' := cleanCirc_mul (cleanCirc_pow (hgen g (hL g List.mem_cons_self)) e) h
      rwa [List.prod_cons, mul_assoc, ← mul_assoc (g ^ e), ← pow_succ, he, one_mul] at h'
  obtain ⟨D, hD, hDV⟩ := key Gs hGs (by rw [hprod]; exact cleanCirc_one)
  exact representsClean_of_cleanFor hV hD hDV

end If

/-! ## Orders of the gates (each inverse is a power) -/

lemma mL_pow_eq_one {k N : ℕ} {W : Matrix (Fin k) (Fin k) ℂ} {e : ℕ} (h : W ^ e = 1)
    (a : Fin k ↪ Fin N) : multiLevel W a ^ e = 1 := by
  rw [← mL_pow, h, mL_one]

lemma X_mul_X : X * X = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_two]

lemma negOne_mul_negOne : negOne * negOne = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [negOne, Matrix.mul_apply]

lemma iGate_pow_four : iGate ^ 4 = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [iGate, pow_succ, Matrix.mul_apply, Complex.I_mul_I]

lemma omegaH_pow_eight : omegaH ^ 8 = 1 := by
  rw [pow_succ, omegaH_pow_seven_mul]

lemma F_pow_24 : F ^ 24 = 1 := by
  rw [show 24 = 6 * 4 from rfl, pow_mul, F_pow_six, smul_pow,
    show H ^ 4 = 1 by rw [show 4 = 2 * 2 from rfl, pow_mul, sq H, H_mul_H_eq_one, one_pow]]
  rw [show (-Complex.I) ^ 4 = 1 by
    rw [show 4 = 2 * 2 from rfl, pow_mul, neg_sq, Complex.I_sq]; norm_num, one_smul]

lemma IHalfH_mul_self (m : ℕ) : IHalfH m * IHalfH m = 1 := by
  rw [IHalfH, reindex_apply, submatrix_mul_equiv, ← mul_kronecker_mul, one_mul,
    H_mul_H_eq_one, one_kronecker_one, submatrix_one_equiv]

lemma omegaI_pow_eight (N : ℕ) : omegaI N ^ 8 = 1 := by
  rw [omegaI, smul_pow, one_pow, show 8 = 2 * 4 from rfl, pow_mul, sq, omega_mul_self,
    show Complex.I ^ 4 = 1 from Complex.I_pow_four, one_smul]

/-! ## The rings ℤ and ℤ[i] -/

/-- ℤ as a subring of ℂ (carrier `Zint`). -/
def Zring : Subring ℂ where
  carrier := Zint
  mul_mem' := Zint_mul
  one_mem' := ⟨1, by simp⟩
  add_mem' := Zint_add
  zero_mem' := Zint_zero
  neg_mem' := by
    rintro _ ⟨z, rfl⟩
    exact ⟨-z, by simp⟩

/-- ℤ[i] as a subring of ℂ (carrier `ZI`). -/
def ZIring : Subring ℂ where
  carrier := ZI
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    refine ⟨a * c - b * d, a * d + b * c, ?_⟩
    push_cast
    linear_combination (-(b : ℂ) * d) * Complex.I_sq
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by push_cast; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨-a, -b, by push_cast; ring⟩

lemma I_mem_ZIring : Complex.I ∈ ZIring := ⟨0, 1, by simp⟩

lemma I_mem_DIring : Complex.I ∈ DIring := ⟨0, D_zero, 1, D_one, by simp⟩

/-! ## Entries of the gates -/

lemma MatIn_S_ZI : MatIn ZIring S := fun i j => by
  fin_cases i <;> fin_cases j <;> simp [S, ZIring.zero_mem, ZIring.one_mem, I_mem_ZIring]

lemma MatIn_S_DI : MatIn DIring S := fun i j => by
  fin_cases i <;> fin_cases j <;> simp [S, DIring.zero_mem, DIring.one_mem, I_mem_DIring]

/-- H = (1/√2)¹ • [1 1; 1 −1], with integer entries. -/
lemma scaledIn_H {R : Subring ℂ} : ScaledIn R (1 / (Real.sqrt 2 : ℂ)) H := by
  refine ⟨1, !![1, 1; 1, -1], fun i j => ?_, by rw [pow_one]; rfl⟩
  fin_cases i <;> fin_cases j <;> simp [R.one_mem, R.neg_mem]

/-! ## Orders of the generators of each family -/

lemma generatorsDyadicRing_order {N : ℕ} {g : Matrix (Fin N) (Fin N) ℂ}
    (hg : g ∈ generatorsDyadicRing N) : ∃ e, g ^ (e + 1) = 1 := by
  rcases hg with (⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩
  · exact ⟨1, mL_pow_eq_one ((pow_two _).trans negOne_mul_negOne) a⟩
  · exact ⟨1, mL_pow_eq_one ((pow_two _).trans X_mul_X) a⟩
  · exact ⟨1, mL_pow_eq_one ((pow_two _).trans HH_mul_HH) a⟩

lemma generatorsSuperIntegral_order {N : ℕ} {g : Matrix (Fin N) (Fin N) ℂ}
    (hg : g ∈ generatorsSuperIntegral N) : ∃ e, g ^ (e + 1) = 1 := by
  rcases hg with hg | ⟨m, h, rfl⟩
  · exact generatorsDyadicRing_order hg
  · refine ⟨1, ?_⟩
    rw [show 1 + 1 = 2 from rfl, pow_two, reindex_apply, submatrix_mul_equiv, IHalfH_mul_self,
      submatrix_one_equiv]

lemma generatorsDSqrt2_order {N : ℕ} {g : Matrix (Fin N) (Fin N) ℂ}
    (hg : g ∈ generatorsDSqrt2 N) : ∃ e, g ^ (e + 1) = 1 := by
  rcases hg with (⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩
  · exact ⟨1, mL_pow_eq_one ((pow_two _).trans negOne_mul_negOne) a⟩
  · exact ⟨1, mL_pow_eq_one ((pow_two _).trans X_mul_X) a⟩
  · exact ⟨1, mL_pow_eq_one ((pow_two _).trans H_mul_H_eq_one) a⟩

lemma generatorsDISqrt2_order {N : ℕ} {g : Matrix (Fin N) (Fin N) ℂ}
    (hg : g ∈ generatorsDISqrt2 N) : ∃ e, g ^ (e + 1) = 1 := by
  rcases hg with (⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩
  · exact ⟨1, mL_pow_eq_one ((pow_two _).trans negOne_mul_negOne) a⟩
  · exact ⟨1, mL_pow_eq_one ((pow_two _).trans X_mul_X) a⟩
  · exact ⟨23, mL_pow_eq_one F_pow_24 a⟩

lemma generatorsDI_order {N : ℕ} {g : Matrix (Fin N) (Fin N) ℂ}
    (hg : g ∈ generatorsDI N) : ∃ e, g ^ (e + 1) = 1 := by
  rcases hg with (⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩
  · exact ⟨3, mL_pow_eq_one iGate_pow_four a⟩
  · exact ⟨1, mL_pow_eq_one ((pow_two _).trans X_mul_X) a⟩
  · exact ⟨7, mL_pow_eq_one omegaH_pow_eight a⟩

lemma generatorsSuperGaussian_order {N : ℕ} {g : Matrix (Fin N) (Fin N) ℂ}
    (hg : g ∈ generatorsSuperGaussian N) : ∃ e, g ^ (e + 1) = 1 := by
  rcases hg with hg | hg
  · exact generatorsDI_order hg
  · rw [Set.mem_singleton_iff] at hg
    exact ⟨7, hg ▸ omegaI_pow_eight N⟩

/-! ## Corollary 5.6 on 0 qubits: two clean ancillas -/

lemma XZX_mulVec : (X * Zg * X) *ᵥ (Pi.single 0 1 : Fin 2 → ℂ) = -Pi.single 0 1 := by
  funext r
  fin_cases r <;> simp [X, Zg, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two]

lemma kronVec_neg {n m : ℕ} (ψ : Fin (2 ^ n) → ℂ) (φ : Fin (2 ^ m) → ℂ) :
    kronVec (-ψ) φ = -kronVec ψ φ := by
  funext i
  simp [kronVec, neg_mul]

lemma mL_negOne_zero (a : Fin 1 ↪ Fin (2 ^ 0)) :
    multiLevel negOne a = (-1 : ℂ) • (1 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ) := by
  have hall : ∀ i : Fin (2 ^ 0), i = a 0 := fun i => Fin.ext (by
    have h1 := i.isLt
    have h2 := (a 0).isLt
    simp only [pow_zero] at h1 h2
    omega)
  ext i j
  rw [hall i, hall j, mL_apply_emb]
  simp [negOne]

/-- The two-ancilla circuit for [−1] (FINDINGS.md, I10): X₀ (H ⊗ H) X₀ (H ⊗ H) X₀ sends
|00⟩ to −|00⟩. -/
lemma negOne_two_ancillas :
    ((-1 : ℂ) • 1 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ) ∈ CleanCirc gatesHH 0 2 := by
  have key := HH_X_HH (Function.Embedding.refl (Fin 2))
  simp only [Function.Embedding.refl_apply] at key
  set X0 := placed (k := 1) X (pt (0 : Fin 2))
  set HH2 := placed HH (Function.Embedding.refl (Fin 2))
  have hD : X0 * HH2 * X0 * HH2 * X0 =
      placed (k := 1) (X * Zg * X) (Fin.castAddEmb 1 : Fin 1 ↪ Fin (1 + 1)) := by
    rw [castAddEmb_one_one, placed_mul, placed_mul, ← key]
    simp only [mul_assoc]
    rfl
  refine ⟨X0 * HH2 * X0 * HH2 * X0, ?_, ?_⟩
  · have hX : X0 ∈ circuitMatrices gatesHH 2 := X_mem_gatesHH _
    have hH : HH2 ∈ circuitMatrices gatesHH 2 := HH_mem_gatesHH _
    exact mul_mem_circuitMatrices (mul_mem_circuitMatrices (mul_mem_circuitMatrices
      (mul_mem_circuitMatrices hX hH) hX) hH) hX
  · rw [hD]
    refine cleanFor_of_basis (n := 0) (m := 2)
      (B := placed ((-1 : ℂ) • (1 : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ)) (Fin.castAddEmb 2))
      (fun i => ?_) (cleanFor_placed _)
    have hk : kronVec (n := 0) (m := 2) (Pi.single i 1) (zeroState 2) =
        kronVec (n := 1) (m := 1) (Pi.single 0 1) (zeroState 1) := by
      rw [zeroState, zeroState, kronVec_single, kronVec_single]
      congr 1
    rw [placed_smul, placed_one, smul_mulVec, one_mulVec, hk,
      placed_castAdd_mulVec_kronVec, zeroState, XZX_mulVec, kronVec_neg]
    simp

/-! ## Assembly -/

/-- The shape of the §5 corollaries: "only if" for any number of clean ancillas, and "if"
with a single clean ancilla. -/
lemma charac_of {G : Set Gate} {n : ℕ} {V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} {P : Prop}
    (honly : ∀ m, RepresentsClean G n m V → P) (hif : P → RepresentsClean G n 1 V) :
    ((∃ m, RepresentsClean G n m V) ↔ P) ∧
      ((∃ m, RepresentsClean G n m V) → RepresentsClean G n 1 V) :=
  ⟨⟨fun ⟨m, h⟩ => honly m h, fun h => ⟨1, hif h⟩⟩, fun ⟨m, h⟩ => hif (honly m h)⟩

/-- "Only if" over a ring R (c = 1). -/
lemma unitaryOver_of_represents {R : Subring ℂ} {G : Set Gate} (hG : ∀ g ∈ G, MatIn R g.2)
    {n m : ℕ} {V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (h : RepresentsClean G n m V) :
    V ∈ unitaryOver (R : Set ℂ) n :=
  ⟨h.1, matIn_of_scaledIn_one (ScaledIn.of_represents (c := 1)
    (fun g hg => ScaledIn.of_matIn (hG g hg)) h)⟩

/-- "Only if" with √2 denominators. -/
lemma sqrt2Denom_of_represents {R : Subring ℂ} {G : Set Gate}
    (hG : ∀ g ∈ G, ScaledIn R (1 / (Real.sqrt 2 : ℂ)) g.2)
    {n m : ℕ} {V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (h : RepresentsClean G n m V) :
    V ∈ unitaryGroup (Fin (2 ^ n)) ℂ ∧ ∃ (q : ℕ) (W : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
      (∀ i j, W i j ∈ R) ∧ V = (1 / (Real.sqrt 2 : ℂ) ^ q) • W := by
  obtain ⟨q, W, hW, hV⟩ := ScaledIn.of_represents hG h
  exact ⟨h.1, q, W, hW, by rw [hV, _root_.one_div_pow]⟩


/-! ## The rings of §1 -/

lemma half_mem_D : (1 / 2 : ℂ) ∈ D := ⟨1, 1, by norm_num⟩

/-- D lies in every subring containing 1/2. -/
lemma D_sub_of_half {T : Subring ℂ} (h : (1 / 2 : ℂ) ∈ T) {x : ℂ} (hx : x ∈ D) : x ∈ T := by
  obtain ⟨u, q, rfl⟩ := hx
  rw [div_eq_mul_one_div, ← _root_.one_div_pow]
  exact T.mul_mem (intCast_mem T u) (T.pow_mem h q)

lemma closure_sub {s : Set ℂ} {T : Subring ℂ} (h : s ⊆ T) {x : ℂ}
    (hx : x ∈ Subring.closure s) : x ∈ T :=
  (Subring.closure_le.2 h) hx

/-- ℤ[1/2] = D. -/
lemma Zhalf_eq : Zhalf = D := by
  apply Set.Subset.antisymm
  · intro x hx
    exact closure_sub (T := Dring) (Set.singleton_subset_iff.2 half_mem_D) hx
  · intro x hx
    exact D_sub_of_half (T := Subring.closure {(1 / 2 : ℂ)}) (Subring.subset_closure rfl) hx

/-- ℤ[1/√2] = D[√2]. -/
lemma ZinvSqrt2_eq : ZinvSqrt2 = DSqrt2 := by
  set T := Subring.closure {1 / (Real.sqrt 2 : ℂ)}
  have hr : 1 / (Real.sqrt 2 : ℂ) ∈ T := Subring.subset_closure rfl
  apply Set.Subset.antisymm
  · intro x hx
    refine closure_sub (T := DSqrt2ring) (Set.singleton_subset_iff.2 ?_) hx
    refine ⟨0, D_zero, 1 / 2, half_mem_D, ?_⟩
    field_simp
    rw [zero_mul, zero_add, sqrt2_mul_self]
  · rintro _ ⟨x₀, hx₀, x₁, hx₁, rfl⟩
    have hhalf : (1 / 2 : ℂ) ∈ T := by
      have h := T.mul_mem hr hr
      rwa [div_mul_div_comm, one_mul, sqrt2_mul_self] at h
    have hs : (Real.sqrt 2 : ℂ) ∈ T := by
      have e : (Real.sqrt 2 : ℂ) = ((2 : ℤ) : ℂ) * (1 / Real.sqrt 2) := by
        push_cast
        rw [mul_one_div, eq_div_iff sqrt2_ne_zero, sqrt2_mul_self]
      rw [e]
      exact T.mul_mem (intCast_mem T 2) hr
    exact T.add_mem (D_sub_of_half hhalf hx₀) (T.mul_mem (D_sub_of_half hhalf hx₁) hs)

/-- ℤ[1/i√2] = D[i√2]. -/
lemma ZinvISqrt2_eq : ZinvISqrt2 = DISqrt2 := by
  set s : ℂ := (Real.sqrt 2 : ℂ)
  have hne : Complex.I * s ≠ 0 := mul_ne_zero Complex.I_ne_zero sqrt2_ne_zero
  set T := Subring.closure {1 / (Complex.I * s)}
  have hr : 1 / (Complex.I * s) ∈ T := Subring.subset_closure rfl
  apply Set.Subset.antisymm
  · intro x hx
    refine closure_sub (T := DISqrt2ring) (Set.singleton_subset_iff.2 ?_) hx
    refine ⟨0, D_zero, -1 / 2, ⟨-1, 1, by norm_num⟩, ?_⟩
    rw [eq_div_iff hne]
    linear_combination (-(1 / 2) * s ^ 2) * Complex.I_sq + (1 / 2) * sqrt2_sq_c
  · rintro _ ⟨x₀, hx₀, x₁, hx₁, rfl⟩
    have hsq : Complex.I * s * (Complex.I * s) = -2 := by
      linear_combination s ^ 2 * Complex.I_sq - sqrt2_sq_c
    have hhalf : (1 / 2 : ℂ) ∈ T := by
      have h := T.neg_mem (T.mul_mem hr hr)
      rwa [div_mul_div_comm, one_mul, hsq, show -(1 / (-2 : ℂ)) = 1 / 2 by norm_num] at h
    have hs : Complex.I * s ∈ T := by
      have e : Complex.I * s = ((-2 : ℤ) : ℂ) * (1 / (Complex.I * s)) := by
        push_cast
        rw [mul_one_div, eq_div_iff hne, hsq]
      rw [e]
      exact T.mul_mem (intCast_mem T _) hr
    exact T.add_mem (D_sub_of_half hhalf hx₀) (T.mul_mem (D_sub_of_half hhalf hx₁) hs)

/-- ℤ[1/2, i] = D[i]. -/
lemma ZhalfI_eq : ZhalfI = DI := by
  set T := Subring.closure {(1 / 2 : ℂ), Complex.I}
  apply Set.Subset.antisymm
  · intro x hx
    exact closure_sub (T := DIring)
      (Set.insert_subset_iff.2 ⟨DI_of_D half_mem_D, Set.singleton_subset_iff.2 I_mem_DIring⟩) hx
  · rintro _ ⟨x₀, hx₀, x₁, hx₁, rfl⟩
    have hhalf : (1 / 2 : ℂ) ∈ T := Subring.subset_closure (Set.mem_insert _ _)
    have hI : Complex.I ∈ T := Subring.subset_closure (Set.mem_insert_of_mem _ rfl)
    exact T.add_mem (D_sub_of_half hhalf hx₀) (T.mul_mem (D_sub_of_half hhalf hx₁) hI)

end Sol
