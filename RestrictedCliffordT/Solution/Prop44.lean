import RestrictedCliffordT.Solution.Blocks

/-!
# §4: Proposition 4.4 (machine-checked)

The paper's proof: by Corollary 4.3 it suffices to build CZ and C(H⊗H) over
{X, CX, CCX, H⊗H} with at most one dirty ancilla, using the two circuit identities of the
proof. For W_[a] on fewer qubits than Corollary 4.3 needs (FINDINGS.md, I4), the
direct circuits are used.
-/

open Matrix
open scoped Kronecker

namespace Sol

/-! ## Small gates -/

/-- The paper's Z = P₋₁ = diag(1, −1). -/
def Zg : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

lemma bv_one_wire (g : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 1 → Fin 2) :
    bv (w := 1) g u v = g (u 0) (v 0) := by
  have h : ∀ u : Fin 1 → Fin 2, (bits.symm u : Fin (2 ^ 1)) = u 0 := fun u =>
    Fin.ext (by rw [bits_symm_val]; simp)
  simp only [bv, h]

lemma finProdFinEquiv_symm_bits (x : Fin 2 → Fin 2) :
    (finProdFinEquiv (m := 2) (n := 2)).symm (bits.symm x) = (x 0, x 1) := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  rw [bits_symm_val, finProdFinEquiv_apply_val, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one]
  ring

/-- H ⊗ H is H on each of its two wires. -/
lemma HH_eq_placed : HH = placed H (pt (0 : Fin 2)) * placed H (pt (1 : Fin 2)) := by
  apply bv_ext (w := 2)
  intro x y
  rw [bv_placed_mul_placed (k := 1) (l := 1) H H _ _ (fun _ _ => by simp),
    ite_eq_left (fun t h0 h1 => by
    fin_cases t
    · exact absurd ⟨0, rfl⟩ h0
    · exact absurd ⟨0, rfl⟩ h1)]
  rw [bv_one_wire, bv_one_wire]
  change HH (bits.symm x) (bits.symm y) = _
  rw [HH_apply, finProdFinEquiv_symm_bits, finProdFinEquiv_symm_bits]
  rfl

/-- H ⊗ H on the wires b is H on wire b 0 and H on wire b 1. -/
lemma placed_HH {w : ℕ} (b : Fin 2 ↪ Fin w) :
    placed HH b = placed H (pt (b 0)) * placed H (pt (b 1)) := by
  rw [HH_eq_placed, placed_mul, placed_placed, placed_placed]
  rfl

lemma H_mul_H_eq_one : H * H = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, H_mul_H]
  fin_cases i <;> fin_cases j <;> simp [σ] <;> norm_num

lemma H_X_H : H * X * H = Zg := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, X_apply]
  fin_cases i <;> fin_cases j <;> simp [Zg, H_mul_H, σ] <;> norm_num

lemma HH_mul_HH : HH * HH = 1 := by
  rw [HH, reindex_apply, submatrix_mul_equiv, ← mul_kronecker_mul, H_mul_H_eq_one,
    one_kronecker_one, submatrix_one_equiv]

/-- One-wire gates on different wires commute. -/
lemma placed_pt_comm {w : ℕ} {i j : Fin w} (h : i ≠ j) (g g' : Matrix (Fin 2) (Fin 2) ℂ) :
    placed (k := 1) g (pt i) * placed (k := 1) g' (pt j) =
      placed (k := 1) g' (pt j) * placed (k := 1) g (pt i) :=
  placed_comm _ _ _ _ (fun _ _ => h)

/-- (H ⊗ H) X (H ⊗ H) = Z ⊗ I, with X and Z on the first wire of H ⊗ H. -/
lemma HH_X_HH {w : ℕ} (b : Fin 2 ↪ Fin w) :
    placed HH b * placed (k := 1) X (pt (b 0)) * placed HH b =
      placed (k := 1) Zg (pt (b 0)) := by
  have hne : b 0 ≠ b 1 := fun h => absurd (b.injective h) (by decide)
  rw [placed_HH]
  set H0 := placed (k := 1) H (pt (b 0))
  set H1 := placed (k := 1) H (pt (b 1))
  set X0 := placed (k := 1) X (pt (b 0))
  have c1 : H1 * X0 = X0 * H1 := placed_pt_comm hne.symm H X
  have c2 : H1 * H0 = H0 * H1 := placed_pt_comm hne.symm H H
  calc H0 * H1 * X0 * (H0 * H1) = H0 * (H1 * X0) * H0 * H1 := by simp only [mul_assoc]
    _ = H0 * X0 * (H1 * H0) * H1 := by rw [c1]; simp only [mul_assoc]
    _ = H0 * X0 * H0 * (H1 * H1) := by rw [c2]; simp only [mul_assoc]
    _ = placed (k := 1) Zg (pt (b 0)) := by
      simp only [H0, H1, X0]
      rw [← placed_mul, ← placed_mul, ← placed_mul, H_X_H, H_mul_H_eq_one, placed_one, mul_one]

lemma placed_HH_mul_HH {w : ℕ} (b : Fin 2 ↪ Fin w) : placed HH b * placed HH b = 1 := by
  rw [← placed_mul, HH_mul_HH, placed_one]

lemma Zg_unitary : Zg ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Zg, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]

lemma CX_eq_ctrl : CX = ctrl 1 (m := 1) X := by
  ext i j
  rfl

lemma CCX_eq_ctrl_CX : CCX = ctrl 1 (m := 2) CX := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- A CᵏX gate twice is the identity. -/
lemma placed_ctrlX_mul_self {k w : ℕ} (a : Fin (k + 1) ↪ Fin w) :
    placed (ctrl k (m := 1) X) a * placed (ctrl k (m := 1) X) a = 1 := by
  apply bv_ext
  intro x y
  rw [bv_ctrlX_mul, bv_placed_ctrlX, bv_one]
  have h : stepX a x = stepX a y ↔ x = y :=
    ⟨fun h => by rw [← stepX_stepX a x, h, stepX_stepX], fun h => by rw [h]⟩
  by_cases hxy : x = y
  · rw [ite_eq_left (h.2 hxy), ite_eq_left hxy]
  · rw [ite_eq_right (fun h' => hxy (h.1 h')), ite_eq_right hxy]

/-- Relabelling the wires of a placed gate by a permutation τ. -/
lemma bv_placed_comp_perm {k w : ℕ} (g : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)
    (a : Fin k ↪ Fin w) (τ : Equiv.Perm (Fin w)) (x y : Fin w → Fin 2) :
    bv (placed g a) (x ∘ τ) (y ∘ τ) = bv (placed g (a.trans τ.toEmbedding)) x y := by
  have hiff : AgreeOff a (x ∘ τ) (y ∘ τ) ↔ AgreeOff (a.trans τ.toEmbedding) x y := by
    constructor
    · intro h t ht
      have := h (τ.symm t) (fun ⟨s, hs⟩ => ht ⟨s, show τ (a s) = t by rw [hs]; simp⟩)
      simpa using this
    · intro h t ht
      exact h (τ t) (fun ⟨s, hs⟩ => ht ⟨s, τ.injective hs⟩)
  by_cases h : AgreeOff a (x ∘ τ) (y ∘ τ)
  · rw [bv_placed_of_agree _ _ h, bv_placed_of_agree _ _ (hiff.1 h)]
    rfl
  · rw [bv_placed_of_not_agree _ _ h, bv_placed_of_not_agree _ _ (fun h' => h (hiff.2 h'))]

lemma representsDirty_of_placed {G : Set Gate} {n m : ℕ}
    {W : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hW : W ∈ unitaryGroup (Fin (2 ^ n)) ℂ)
    (hD : placed W (Fin.castAddEmb m) ∈ circuitMatrices G (n + m)) :
    RepresentsDirty G n m W :=
  ⟨hW, _, hD, fun ψ φ _ _ => placed_castAdd_mulVec_kronVec W ψ φ⟩

lemma blkEmb_castAddEmb {n k : ℕ} :
    blkEmb (n := n) (Fin.castAddEmb 1 : Fin k ↪ Fin (k + 1)) = Fin.castAddEmb 1 := by
  ext t
  induction t using Fin.addCases with
  | left s => simp
  | right s => simp

/-! ## The gate set {X, CX, CCX, H ⊗ H} -/

/-- The gate set {X, CX, CCX, H ⊗ H} of Proposition 4.4. -/
noncomputable abbrev gatesHH : Set Gate := {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨2, HH⟩}

lemma toffoliGates_sub_gatesHH : toffoliGates ⊆ gatesHH := by
  intro g hg
  simp only [toffoliGates, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl <;> simp [gatesHH]

lemma gatesHH_eq : ({⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩} ∪ {⟨2, HH⟩} : Set Gate) = gatesHH := by
  ext g
  simp only [gatesHH, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

lemma HH_mem_gatesHH {w : ℕ} (b : Fin 2 ↪ Fin w) : placed HH b ∈ circuitMatrices gatesHH w :=
  placed_mem_circuitMatrices (by simp [gatesHH]) b

lemma X_mem_gatesHH {w : ℕ} (b : Fin 1 ↪ Fin w) :
    placed (k := 1) X b ∈ circuitMatrices gatesHH w :=
  placed_mem_circuitMatrices (by simp [gatesHH]) b

lemma CX_mem_gatesHH {w : ℕ} (b : Fin 2 ↪ Fin w) : placed CX b ∈ circuitMatrices gatesHH w :=
  placed_mem_circuitMatrices (by simp [gatesHH]) b

lemma CCX_mem_gatesHH {w : ℕ} (b : Fin 3 ↪ Fin w) : placed CCX b ∈ circuitMatrices gatesHH w :=
  placed_mem_circuitMatrices (by simp [gatesHH]) b

/-! ## CZ with a dirty ancilla -/

lemma castAddEmb_one_one : (Fin.castAddEmb 1 : Fin 1 ↪ Fin 2) = pt 0 := by
  ext t
  fin_cases t
  rfl

/-- The paper's first identity: CZ = (I ⊗ (H ⊗ H)) (CX ⊗ I) (I ⊗ (H ⊗ H)), where wire 2 is
the dirty ancilla. -/
lemma cz_circuit :
    placed HH ((Function.Embedding.refl (Fin 2)).trans (Fin.natAddEmb 1)) *
      placed CX (blkEmb (n := 1) (Fin.castAddEmb 1 : Fin 1 ↪ Fin 2)) *
      placed HH ((Function.Embedding.refl (Fin 2)).trans (Fin.natAddEmb 1)) =
    placed (ctrl 1 Zg) (Fin.castAddEmb 1 : Fin (1 + 1) ↪ Fin (1 + 1 + 1)) := by
  have key := HH_X_HH (Function.Embedding.refl (Fin 2))
  simp only [Function.Embedding.refl_apply, placed_refl] at key
  have h1 := isBlk_placed_natAdd (n := 1) HH (Function.Embedding.refl (Fin 2))
  have h2 := isBlk_placed_ctrl (n := 1) X (Fin.castAddEmb 1 : Fin 1 ↪ Fin 2)
  have h3 := isBlk_placed_ctrl (n := 1) Zg (Fin.castAddEmb 1 : Fin 1 ↪ Fin 2)
  rw [← CX_eq_ctrl] at h2
  rw [← blkEmb_castAddEmb]
  refine ((h1.mul h2).mul h1).eq (h3.congr fun c => ?_)
  simp only [placed_refl, castAddEmb_one_one]
  by_cases hc : ∀ t, c t = 1
  · rw [ite_eq_left hc, ite_eq_left hc, key]
  · rw [ite_eq_right hc, ite_eq_right hc, mul_one, HH_mul_HH]

theorem cz_dirty : RepresentsDirty gatesHH (1 + 1) 1 (ctrl 1 Zg) := by
  refine representsDirty_of_placed (ctrl_mem_unitaryGroup 1 Zg_unitary) ?_
  rw [← cz_circuit]
  exact mul_mem_circuitMatrices (mul_mem_circuitMatrices (HH_mem_gatesHH _) (CX_mem_gatesHH _))
    (HH_mem_gatesHH _)

/-! ## C(H ⊗ H) with a dirty ancilla -/

section CHH

/-- On the three wires 1, 2, 3 (here 0, 1, 2): CX with control 1 and target 0. -/
def e10 : Fin 2 ↪ Fin 3 := pair 1 0 (by decide)
/-- CX with control 0 and target 1 (the CCX with its first control removed). -/
def e01 : Fin 2 ↪ Fin 3 := pair 0 1 (by decide)
/-- The wires of the H ⊗ H gates. -/
def e12 : Fin 2 ↪ Fin 3 := pair 1 2 (by decide)

lemma stepX_e10 (p : Fin 3 → Fin 2) :
    stepX e10 p = if p 1 = 1 then Function.update p 0 (p 0 + 1) else p := by
  unfold stepX
  simp [Fin.forall_fin_one, e10]

lemma stepX_e01 (p : Fin 3 → Fin 2) :
    stepX e01 p = if p 0 = 1 then Function.update p 1 (p 1 + 1) else p := by
  unfold stepX
  simp [Fin.forall_fin_one, e01]

/-- Three CX gates swap the wires 0 and 1. -/
lemma swap_steps (y : Fin 3 → Fin 2) :
    stepX e10 (stepX e01 (stepX e10 y)) = y ∘ Equiv.swap 0 1 := by
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, y = ![a, b, c] :=
    ⟨y 0, y 1, y 2, by funext i; fin_cases i <;> rfl⟩
  simp only [stepX_e10, stepX_e01]
  fin_cases a <;> fin_cases b <;> funext i <;> fin_cases i <;>
    simp [Equiv.swap_apply_def]

/-- Conjugating by the three CX gates swaps the wires 0 and 1. -/
lemma bv_swap_conj (M : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℂ) (x y : Fin 3 → Fin 2) :
    bv (placed CX e10 * placed CX e01 * placed CX e10 * M * placed CX e10 *
        placed CX e01 * placed CX e10) x y =
      bv M (x ∘ Equiv.swap 0 1) (y ∘ Equiv.swap 0 1) := by
  rw [CX_eq_ctrl]
  simp only [mul_assoc]
  rw [bv_ctrlX_mul, bv_ctrlX_mul, bv_ctrlX_mul, ← mul_assoc, ← mul_assoc, bv_mul_ctrlX,
    bv_mul_ctrlX, bv_mul_ctrlX, swap_steps, swap_steps]

lemma swap_conj_HH :
    placed CX e10 * placed CX e01 * placed CX e10 * placed HH e12 * placed CX e10 *
        placed CX e01 * placed CX e10 = placed HH (pair 0 2 (by decide)) := by
  apply bv_ext
  intro x y
  rw [bv_swap_conj, bv_placed_comp_perm]
  congr 2
  ext t
  fin_cases t <;> rfl

lemma HH02_mul_HH12 :
    placed HH (pair (0 : Fin 3) 2 (by decide)) * placed HH e12 =
      placed HH (Fin.castAddEmb 1 : Fin 2 ↪ Fin 3) := by
  rw [placed_HH, placed_HH, placed_HH]
  have h0 : (pair (0 : Fin 3) 2 (by decide)) 0 = 0 := rfl
  have h2 : (pair (0 : Fin 3) 2 (by decide)) 1 = 2 := rfl
  have h1 : e12 0 = 1 := rfl
  have h2' : e12 1 = 2 := rfl
  have c0 : (Fin.castAddEmb 1 : Fin 2 ↪ Fin 3) 0 = 0 := rfl
  have c1 : (Fin.castAddEmb 1 : Fin 2 ↪ Fin 3) 1 = 1 := rfl
  rw [h0, h2, h1, h2', c0, c1]
  have hc : placed (k := 1) H (pt (2 : Fin 3)) * placed (k := 1) H (pt 1) =
      placed (k := 1) H (pt 1) * placed (k := 1) H (pt 2) := placed_pt_comm (by decide) H H
  calc placed (k := 1) H (pt (0 : Fin 3)) * placed (k := 1) H (pt 2) *
        (placed (k := 1) H (pt 1) * placed (k := 1) H (pt 2))
      = placed (k := 1) H (pt (0 : Fin 3)) *
          (placed (k := 1) H (pt 2) * placed (k := 1) H (pt 1)) * placed (k := 1) H (pt 2) := by
        simp only [mul_assoc]
    _ = placed (k := 1) H (pt (0 : Fin 3)) * placed (k := 1) H (pt 1) *
          (placed (k := 1) H (pt 2) * placed (k := 1) H (pt 2)) := by
        rw [hc]
        simp only [mul_assoc]
    _ = _ := by rw [← placed_mul, H_mul_H_eq_one, placed_one, mul_one]

/-- The paper's second identity: C(H ⊗ H) on the wires 0, 1, 2, with wire 3 the dirty
ancilla, as the circuit of eight gates (in time order H ⊗ H, CX, CCX, CX, H ⊗ H, CX, CCX, CX). -/
lemma chh_circuit :
    placed CX (e10.trans (Fin.natAddEmb 1)) * placed CCX (blkEmb (n := 1) e01) *
      placed CX (e10.trans (Fin.natAddEmb 1)) * placed HH (e12.trans (Fin.natAddEmb 1)) *
      placed CX (e10.trans (Fin.natAddEmb 1)) * placed CCX (blkEmb (n := 1) e01) *
      placed CX (e10.trans (Fin.natAddEmb 1)) * placed HH (e12.trans (Fin.natAddEmb 1)) =
    placed (ctrl 1 HH) (Fin.castAddEmb 1 : Fin (1 + 2) ↪ Fin (1 + 2 + 1)) := by
  have hc := isBlk_placed_natAdd (n := 1) CX e10
  have hk := isBlk_placed_natAdd (n := 1) HH e12
  have ht := isBlk_placed_ctrl (n := 1) CX e01
  have hw := isBlk_placed_ctrl (n := 1) HH (Fin.castAddEmb 1 : Fin 2 ↪ Fin 3)
  rw [← CCX_eq_ctrl_CX] at ht
  rw [← blkEmb_castAddEmb]
  refine (((((((hc.mul ht).mul hc).mul hk).mul hc).mul ht).mul hc).mul hk).eq
    (hw.congr fun c => ?_)
  by_cases hcc : ∀ t, c t = 1
  · rw [ite_eq_left hcc, ite_eq_left hcc, swap_conj_HH, HH02_mul_HH12]
  · rw [ite_eq_right hcc, ite_eq_right hcc, mul_one, mul_one]
    have hP : placed CX e10 * placed CX e10 = 1 := by
      rw [CX_eq_ctrl]
      exact placed_ctrlX_mul_self e10
    calc (1 : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℂ)
        = placed HH e12 * placed HH e12 := (placed_HH_mul_HH e12).symm
      _ = (placed CX e10 * placed CX e10) * placed HH e12 *
            (placed CX e10 * placed CX e10) * placed HH e12 := by
          rw [hP, one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]

theorem chh_dirty : RepresentsDirty gatesHH (1 + 2) 1 (ctrl 1 HH) := by
  refine representsDirty_of_placed (ctrl_mem_unitaryGroup 1 HH_unitary) ?_
  rw [← chh_circuit]
  have hc := CX_mem_gatesHH (e10.trans (Fin.natAddEmb 1) : Fin 2 ↪ Fin (1 + 2 + 1))
  have ht := CCX_mem_gatesHH (blkEmb (n := 1) e01 : Fin 3 ↪ Fin (1 + 2 + 1))
  have hk := HH_mem_gatesHH (e12.trans (Fin.natAddEmb 1) : Fin 2 ↪ Fin (1 + 2 + 1))
  repeat' apply mul_mem_circuitMatrices
  all_goals assumption

end CHH

/-! ## W_[a] on n qubits when Corollary 4.3 does not apply -/

lemma ctrl_zero_eq {m : ℕ} (W : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    ctrl 0 W = placed W (finCongr (Nat.zero_add m).symm).toEmbedding := by
  apply bv_ext
  intro x y
  have h : ∀ p : Fin (0 + m) → Fin 2,
      p ∘ Fin.natAdd 0 = p ∘ (finCongr (Nat.zero_add m).symm).toEmbedding :=
    fun p => funext fun t => congrArg p (Fin.ext (by simp))
  rw [bv_ctrl, ite_eq_left ⟨fun t => t.elim0, fun t => t.elim0⟩,
    bv_placed_of_agree _ _ (fun t ht => absurd ⟨finCongr (Nat.zero_add m) t, by simp⟩ ht), h, h]
  rfl

/-- W_[a] on m qubits (Corollary 4.3 with n = 0): if W with one dirty ancilla is a circuit,
then W_[a] has a circuit with one clean ancilla. -/
theorem clean_multiLevel_zero (hGray : GrayCode) (hBBC : BBC95) {G : Set Gate}
    (hG : toffoliGates ⊆ G) {m : ℕ} {W : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    (hW : W ∈ unitaryGroup (Fin (2 ^ m)) ℂ)
    (hD : placed W (Fin.castAddEmb 1) ∈ circuitMatrices G (m + 1))
    (a : Fin (2 ^ m) ↪ Fin (2 ^ (0 + m))) :
    ∃ k ≤ 1, RepresentsClean G (0 + m) k (multiLevel W a) := by
  refine clean_multiLevel_of_cleanFor hGray hBBC hG hW (n := 0)
    (D := placed W ((finCongr (Nat.zero_add m).symm).toEmbedding.trans (Fin.castAddEmb 1)))
    ?_ ?_ a
  · have h := placed_mem_of_mem hD (finCongr (by omega : m + 1 = 0 + m + 1)).toEmbedding
    rw [placed_placed] at h
    convert h using 2
    exact Function.Embedding.ext fun t => Fin.ext (by simp)
  · rw [ctrl_zero_eq, ← placed_placed]
    exact cleanFor_placed _

/-! ## Proposition 4.4 -/

lemma Zg_eq : multiLevel negOne (pt (1 : Fin 2)) = Zg := by
  have h0 : (0 : Fin 2) ∉ Set.range (pt (1 : Fin 2)) := by
    rintro ⟨t, h⟩
    rw [pt_apply] at h
    exact absurd h (by decide)
  have h11 : multiLevel negOne (pt (1 : Fin 2)) 1 1 = -1 := mL_apply_emb negOne (pt 1) 0 0
  have h00 : multiLevel negOne (pt (1 : Fin 2)) 0 0 = 1 := by
    rw [mL_apply_left _ _ h0]
    simp
  have h01 : multiLevel negOne (pt (1 : Fin 2)) 0 1 = 0 := by
    rw [mL_apply_left _ _ h0]
    simp
  have h10 : multiLevel negOne (pt (1 : Fin 2)) 1 0 = 0 := by
    rw [mL_apply_right _ _ _ h0]
    simp
  ext i j
  match i, j with
  | 0, 0 => rw [h00]; simp [Zg]
  | 0, 1 => rw [h01]; simp [Zg]
  | 1, 0 => rw [h10]; simp [Zg]
  | 1, 1 => rw [h11]; simp [Zg]

/-- (−1)_[a] = Z_[b,a] for any b ≠ a. -/
lemma negOne_eq_Zg_mL {N : ℕ} (a : Fin 1 ↪ Fin N) (b : Fin N) (hb : b ≠ a 0) :
    multiLevel negOne a = multiLevel Zg (pair b (a 0) hb) := by
  rw [← Zg_eq, mL_comp]
  congr 1
  ext t
  fin_cases t
  rfl

lemma Zg_dirty_mem :
    placed (k := 1) Zg (Fin.castAddEmb 1) ∈ circuitMatrices gatesHH (1 + 1) := by
  have key := HH_X_HH (Function.Embedding.refl (Fin 2))
  simp only [Function.Embedding.refl_apply, placed_refl] at key
  rw [castAddEmb_one_one, ← key]
  have hHH : HH ∈ circuitMatrices gatesHH 2 := by
    simpa [placed_refl] using HH_mem_gatesHH (Function.Embedding.refl (Fin 2))
  exact mul_mem_circuitMatrices (mul_mem_circuitMatrices hHH (X_mem_gatesHH _)) hHH

/-- Proposition 4.4 (p. 7). The operators {(−1)_[a], X_[a,b], (H ⊗ H)_[a,b,c,d]}, where a, b,
c, d are distinct elements of [2ⁿ], can be exactly represented by quantum circuits over
{X, CX, CCX, H ⊗ H} using at most one clean ancilla. (Here n ≥ 1; see FINDINGS.md, I6. The
paper writes [n] for [2ⁿ]; see FINDINGS.md, I5.) -/
theorem prop_4_4 (hGray : GrayCode) (hBBC : BBC95) (N : ℕ) (hN : 1 ≤ N)
    {M : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ} (hM : M ∈ generatorsDyadicRing (2 ^ N)) :
    ∃ k ≤ 1, RepresentsClean gatesHH N k M := by
  have hG : toffoliGates ⊆ gatesHH := toffoliGates_sub_gatesHH
  -- Corollary 4.3 over {X, CX, CCX} ∪ {H ⊗ H}
  have hcor : ∀ (m : ℕ) (W : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ),
      W ∈ unitaryGroup (Fin (2 ^ m)) ℂ →
      (∃ k ≤ 1, RepresentsDirty gatesHH (1 + m) k (ctrl 1 W)) →
      ∀ (n : ℕ), 1 ≤ n → ∀ a : Fin (2 ^ m) ↪ Fin (2 ^ (n + m)),
      ∃ k ≤ 1, RepresentsClean gatesHH (n + m) k (multiLevel W a) := by
    intro m W hW hCW n hn a
    rw [← gatesHH_eq] at hCW ⊢
    exact cor_4_3 hGray hBBC {⟨2, HH⟩} m W hW hCW n hn a
  rcases hM with (⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩ <;> beta_reduce
  · -- (−1)_[a] = Z_[b,a], from CZ
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    have h2 : 1 < 2 ^ (n + 1) := Nat.one_lt_two_pow (by omega)
    obtain ⟨b, hb⟩ : ∃ b : Fin (2 ^ (n + 1)), b ≠ a 0 := by
      by_cases h : a 0 = ⟨0, by omega⟩
      · exact ⟨⟨1, h2⟩, by rw [h]; simp⟩
      · exact ⟨⟨0, by omega⟩, fun h' => h h'.symm⟩
    rw [negOne_eq_Zg_mL a b hb]
    rcases n with _ | n
    · exact clean_multiLevel_zero hGray hBBC hG Zg_unitary Zg_dirty_mem _
    · exact hcor 1 Zg Zg_unitary ⟨1, le_rfl, cz_dirty⟩ (n + 1) (by omega) _
  · -- X_[a,b], from CX
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    rcases n with _ | n
    · exact clean_multiLevel_zero hGray hBBC hG X_unitary (X_mem_gatesHH _) _
    · refine hcor 1 X X_unitary ⟨0, by omega, ?_⟩ (n + 1) (by omega) _
      refine representsDirty_of_placed (ctrl_mem_unitaryGroup 1 X_unitary) ?_
      rw [← CX_eq_ctrl]
      exact CX_mem_gatesHH _
  · -- (H ⊗ H)_[a,b,c,d], from C(H ⊗ H)
    have h4 := Fintype.card_le_of_embedding a
    simp only [Fintype.card_fin] at h4
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := by
      refine ⟨N - 2, ?_⟩
      by_contra h
      have hN2 : N = 1 := by omega
      subst hN2
      norm_num at h4
    rcases n with _ | n
    · exact clean_multiLevel_zero hGray hBBC hG HH_unitary (HH_mem_gatesHH _) _
    · exact hcor 2 HH HH_unitary ⟨1, le_rfl, chh_dirty⟩ (n + 1) (by omega) _

end Sol
