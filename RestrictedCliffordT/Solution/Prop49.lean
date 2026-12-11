import RestrictedCliffordT.Solution.Prop48
import RestrictedCliffordT.Solution.DISqrt2Case

/-!
# §4: Proposition 4.9 (machine-checked)

The paper's proof: by Corollary 4.3 it suffices to build CZ (for (−1)_[a] = Z_[b,a]) and CF over
{X, CX, CCX, F}. Both are circuits without ancillas:
* CZ = (I ⊗ F⁶) CX (I ⊗ F²), since F² = iH and F⁶ = −iH;
* CF is the paper's circuit of eleven gates, whose Z gates are Z = F⁶XF² (the CZ identity with
  the control set to 1) and whose CZ gate is the circuit above. The circuit is checked directly,
  one 2 × 2 identity for each value of the control.

For the generators on fewer qubits than Corollary 4.3 needs (FINDINGS.md, I4), the
direct circuits are used: on 0 qubits (−1)_[a] = [−1] is −I = ZXZX on the ancilla.
-/

open Matrix

namespace Sol

/-! ## Identities of 2 × 2 matrices -/

lemma sqrt2_sq_c : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [sq]
  exact sqrt2_mul_self

lemma F_pow_six : F ^ 6 = (-Complex.I) • H := by
  have hH3 : H ^ 3 = H := by rw [pow_succ, sq, H_mul_H_eq_one, one_mul]
  rw [show 6 = 2 * 3 from rfl, pow_mul, F_sq, smul_pow, hH3]
  congr 1
  linear_combination Complex.I * Complex.I_sq

/-- Z = F⁶XF². -/
lemma F6XF2 : F ^ 6 * X * F ^ 2 = Zg := by
  rw [F_pow_six, F_sq]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_neg, Complex.I_mul_I,
    neg_neg, one_smul, H_X_H]

lemma F6F2 : F ^ 6 * F ^ 2 = 1 := by
  rw [F_pow_six, F_sq, smul_mul_smul_comm, H_mul_H_eq_one]
  simp only [neg_mul, Complex.I_mul_I, neg_neg, one_smul]

/-- The CF circuit with the control 0. -/
lemma cf_block0 : X * F * X * Zg * F * X * Zg * X = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [X, Zg, F, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp only [Complex.I_sq, sqrt2_sq_c] <;> ring_nf

/-- The CF circuit with the control 1. -/
lemma cf_block1 : X * F * X * Zg * X * F * X * Zg * X * Zg * X = F := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [X, Zg, F, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp only [Complex.I_sq, sqrt2_sq_c] <;> ring_nf

/-! ## The gate set {X, CX, CCX, F} -/

/-- The gate set {X, CX, CCX, F} of Proposition 4.9. -/
noncomputable abbrev gatesF : Set Gate := {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, F⟩}

lemma toffoliGates_sub_gatesF : toffoliGates ⊆ gatesF := by
  intro g hg
  simp only [toffoliGates, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl <;> simp [gatesF]

lemma gatesF_eq : ({⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩} ∪ {⟨1, F⟩} : Set Gate) = gatesF := by
  ext g
  simp only [gatesF, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

lemma X_mem_gatesF {w : ℕ} (b : Fin 1 ↪ Fin w) :
    placed (k := 1) X b ∈ circuitMatrices gatesF w :=
  placed_mem_circuitMatrices (by simp [gatesF]) b

lemma CX_mem_gatesF {w : ℕ} (b : Fin 2 ↪ Fin w) : placed CX b ∈ circuitMatrices gatesF w :=
  placed_mem_circuitMatrices (by simp [gatesF]) b

lemma F_mem_gatesF {w : ℕ} (b : Fin 1 ↪ Fin w) (e : ℕ) :
    placed (k := 1) (F ^ e) b ∈ circuitMatrices gatesF w := by
  rw [placed_pow]
  exact pow_mem_circuitMatrices (placed_mem_circuitMatrices (by simp [gatesF]) b) e

lemma F_mem_gatesF' {w : ℕ} (b : Fin 1 ↪ Fin w) :
    placed (k := 1) F b ∈ circuitMatrices gatesF w := by
  simpa using F_mem_gatesF b 1

lemma Zg_mem_gatesF {w : ℕ} (b : Fin 1 ↪ Fin w) :
    placed (k := 1) Zg b ∈ circuitMatrices gatesF w := by
  rw [← F6XF2, placed_mul, placed_mul]
  exact mul_mem_circuitMatrices (mul_mem_circuitMatrices (F_mem_gatesF b 6) (X_mem_gatesF b))
    (F_mem_gatesF b 2)

lemma blkEmb_refl {n m : ℕ} :
    blkEmb (n := n) (Function.Embedding.refl (Fin m)) = Function.Embedding.refl (Fin (n + m)) := by
  ext t
  induction t using Fin.addCases with
  | left s => simp
  | right s => simp

/-! ## CZ and CF without ancillas -/

/-- The paper's first identity: CZ = (I ⊗ F⁶) CX (I ⊗ F²). -/
lemma czF_circuit :
    placed (k := 1) (F ^ 6) ((Function.Embedding.refl (Fin 1)).trans (Fin.natAddEmb 1)) *
      placed CX (blkEmb (n := 1) (Function.Embedding.refl (Fin 1))) *
      placed (k := 1) (F ^ 2) ((Function.Embedding.refl (Fin 1)).trans (Fin.natAddEmb 1)) =
    ctrl 1 (m := 1) Zg := by
  have hX := isBlk_placed_ctrl (n := 1) X (Function.Embedding.refl (Fin 1))
  rw [← CX_eq_ctrl] at hX
  have h6 := isBlk_placed_natAdd (n := 1) (k := 1) (F ^ 6) (Function.Embedding.refl (Fin 1))
  have h2 := isBlk_placed_natAdd (n := 1) (k := 1) (F ^ 2) (Function.Embedding.refl (Fin 1))
  have ht := isBlk_placed_ctrl (n := 1) Zg (Function.Embedding.refl (Fin 1))
  simp only [blkEmb_refl, placed_refl] at ht
  refine ((h6.mul hX).mul h2).eq (ht.congr fun c => ?_)
  simp only [placed_refl]
  by_cases hc : ∀ t, c t = 1
  · rw [ite_eq_left hc, ite_eq_left hc]
    exact F6XF2.symm
  · rw [ite_eq_right hc, ite_eq_right hc, mul_one]
    exact F6F2.symm

lemma czF_mem : ctrl 1 (m := 1) Zg ∈ circuitMatrices gatesF (1 + 1) := by
  rw [← czF_circuit]
  exact mul_mem_circuitMatrices (mul_mem_circuitMatrices (F_mem_gatesF _ 6) (CX_mem_gatesF _))
    (F_mem_gatesF _ 2)

theorem czF_dirty : RepresentsDirty gatesF (1 + 1) 0 (ctrl 1 Zg) :=
  representsDirty_of_placed (ctrl_mem_unitaryGroup 1 Zg_unitary) (placed_mem_of_mem czF_mem _)

/-- The paper's CF circuit: in time order CX, CZ, X, Z, X, F, CX, Z, X, F, X, on the control
wire 0 and the target wire 1. -/
lemma cfF_circuit :
    placed (k := 1) X ((Function.Embedding.refl (Fin 1)).trans (Fin.natAddEmb 1)) *
      placed (k := 1) F ((Function.Embedding.refl (Fin 1)).trans (Fin.natAddEmb 1)) *
      placed (k := 1) X ((Function.Embedding.refl (Fin 1)).trans (Fin.natAddEmb 1)) *
      placed (k := 1) Zg ((Function.Embedding.refl (Fin 1)).trans (Fin.natAddEmb 1)) *
      placed CX (blkEmb (n := 1) (Function.Embedding.refl (Fin 1))) *
      placed (k := 1) F ((Function.Embedding.refl (Fin 1)).trans (Fin.natAddEmb 1)) *
      placed (k := 1) X ((Function.Embedding.refl (Fin 1)).trans (Fin.natAddEmb 1)) *
      placed (k := 1) Zg ((Function.Embedding.refl (Fin 1)).trans (Fin.natAddEmb 1)) *
      placed (k := 1) X ((Function.Embedding.refl (Fin 1)).trans (Fin.natAddEmb 1)) *
      placed (ctrl 1 (m := 1) Zg) (blkEmb (n := 1) (Function.Embedding.refl (Fin 1))) *
      placed CX (blkEmb (n := 1) (Function.Embedding.refl (Fin 1))) =
    ctrl 1 (m := 1) F := by
  have hX := isBlk_placed_natAdd (n := 1) (k := 1) X (Function.Embedding.refl (Fin 1))
  have hF := isBlk_placed_natAdd (n := 1) (k := 1) F (Function.Embedding.refl (Fin 1))
  have hZ := isBlk_placed_natAdd (n := 1) (k := 1) Zg (Function.Embedding.refl (Fin 1))
  have hCX := isBlk_placed_ctrl (n := 1) X (Function.Embedding.refl (Fin 1))
  rw [← CX_eq_ctrl] at hCX
  have hCZ := isBlk_placed_ctrl (n := 1) Zg (Function.Embedding.refl (Fin 1))
  have ht := isBlk_placed_ctrl (n := 1) F (Function.Embedding.refl (Fin 1))
  simp only [blkEmb_refl, placed_refl] at ht
  refine ((((((((((hX.mul hF).mul hX).mul hZ).mul hCX).mul hF).mul hX).mul hZ).mul hX).mul
    hCZ).mul hCX).eq (ht.congr fun c => ?_)
  simp only [placed_refl]
  by_cases hc : ∀ t, c t = 1
  · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc]
    exact cf_block1.symm
  · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc]
    simp only [mul_one]
    exact cf_block0.symm

lemma cfF_mem : ctrl 1 (m := 1) F ∈ circuitMatrices gatesF (1 + 1) := by
  rw [← cfF_circuit]
  have hCZ : placed (ctrl 1 (m := 1) Zg) (blkEmb (n := 1) (Function.Embedding.refl (Fin 1))) ∈
      circuitMatrices gatesF (1 + 1) := by
    rw [blkEmb_refl, placed_refl]
    exact czF_mem
  have hX := X_mem_gatesF ((Function.Embedding.refl (Fin 1)).trans (Fin.natAddEmb 1))
  have hF := F_mem_gatesF' ((Function.Embedding.refl (Fin 1)).trans (Fin.natAddEmb 1))
  have hZ := Zg_mem_gatesF ((Function.Embedding.refl (Fin 1)).trans (Fin.natAddEmb 1))
  have hCX := CX_mem_gatesF (blkEmb (n := 1) (Function.Embedding.refl (Fin 1)))
  exact mul_mem_circuitMatrices (mul_mem_circuitMatrices (mul_mem_circuitMatrices
    (mul_mem_circuitMatrices (mul_mem_circuitMatrices (mul_mem_circuitMatrices
    (mul_mem_circuitMatrices (mul_mem_circuitMatrices (mul_mem_circuitMatrices
    (mul_mem_circuitMatrices hX hF) hX) hZ) hCX) hF) hX) hZ) hX) hCZ) hCX

theorem cfF_dirty : RepresentsDirty gatesF (1 + 1) 0 (ctrl 1 F) :=
  representsDirty_of_placed (ctrl_mem_unitaryGroup 1 F_unitary) (placed_mem_of_mem cfF_mem _)

/-! ## (−1)_[a] on 0 qubits -/

/-- −I is a circuit over {X, CX, CCX, F}: Z X Z X on one wire, with Z = F⁶XF². -/
lemma negI_mem_F {w : ℕ} (b : Fin 1 ↪ Fin w) :
    ((-1 : ℂ) • 1 : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ) ∈ circuitMatrices gatesF w := by
  rw [← placed_one (k := 1) b, ← placed_smul, ← ZXZX, placed_mul, placed_mul, placed_mul]
  exact mul_mem_circuitMatrices (mul_mem_circuitMatrices
    (mul_mem_circuitMatrices (Zg_mem_gatesF b) (X_mem_gatesF b)) (Zg_mem_gatesF b))
    (X_mem_gatesF b)

lemma negOne_dirty_mem_F :
    placed (k := 0) negOne (Fin.castAddEmb 1) ∈ circuitMatrices gatesF (0 + 1) := by
  rw [placed_negOne]
  exact negI_mem_F (Fin.natAddEmb 0)

/-! ## Proposition 4.9 -/

/-- Proposition 4.9 (p. 9). The operators {(−1)_[a], X_[a,b], F_[a,b]}, where a and b are
distinct elements of [2ⁿ], can be exactly represented by quantum circuits over {X, CX, CCX, F}
using at most one clean ancilla.
(The paper writes [n] for [2ⁿ]; see FINDINGS.md, I5.) -/
theorem prop_4_9 (hGray : GrayCode) (hBBC : BBC95) (N : ℕ)
    {M : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ} (hM : M ∈ generatorsDISqrt2 (2 ^ N)) :
    ∃ k ≤ 1, RepresentsClean gatesF N k M := by
  have hG : toffoliGates ⊆ gatesF := toffoliGates_sub_gatesF
  -- Corollary 4.3 over {X, CX, CCX} ∪ {F}
  have hcor : ∀ (m : ℕ) (W : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ),
      W ∈ unitaryGroup (Fin (2 ^ m)) ℂ →
      (∃ k ≤ 1, RepresentsDirty gatesF (1 + m) k (ctrl 1 W)) →
      ∀ (n : ℕ), 1 ≤ n → ∀ a : Fin (2 ^ m) ↪ Fin (2 ^ (n + m)),
      ∃ k ≤ 1, RepresentsClean gatesF (n + m) k (multiLevel W a) := by
    intro m W hW hCW n hn a
    rw [← gatesF_eq] at hCW ⊢
    exact cor_4_3 hGray hBBC {⟨1, F⟩} m W hW hCW n hn a
  -- the two-level generators need at least one qubit
  have hpos : ∀ a : Fin 2 ↪ Fin (2 ^ N), ∃ n, N = n + 1 := fun a => by
    have h2 := Fintype.card_le_of_embedding a
    simp only [Fintype.card_fin] at h2
    refine ⟨N - 1, ?_⟩
    rcases N with _ | N
    · norm_num at h2
    · omega
  rcases hM with (⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩ <;> beta_reduce
  · -- (−1)_[a] = Z_[b,a], from CZ
    rcases N with _ | N
    · exact clean_multiLevel_zero (m := 0) hGray hBBC hG negOne_unitary negOne_dirty_mem_F a
    · have h2 : 1 < 2 ^ (N + 1) := Nat.one_lt_two_pow (by omega)
      obtain ⟨b, hb⟩ : ∃ b : Fin (2 ^ (N + 1)), b ≠ a 0 := by
        by_cases h : a 0 = ⟨0, by omega⟩
        · exact ⟨⟨1, h2⟩, by rw [h]; simp⟩
        · exact ⟨⟨0, by omega⟩, fun h' => h h'.symm⟩
      rw [negOne_eq_Zg_mL a b hb]
      rcases N with _ | n
      · exact clean_multiLevel_zero hGray hBBC hG Zg_unitary (Zg_mem_gatesF _) _
      · exact hcor 1 Zg Zg_unitary ⟨0, by omega, czF_dirty⟩ (n + 1) (by omega) _
  · -- X_[a,b], from CX
    obtain ⟨n, rfl⟩ := hpos a
    rcases n with _ | n
    · exact clean_multiLevel_zero hGray hBBC hG X_unitary (X_mem_gatesF _) _
    · refine hcor 1 X X_unitary ⟨0, by omega, ?_⟩ (n + 1) (by omega) _
      refine representsDirty_of_placed (ctrl_mem_unitaryGroup 1 X_unitary) ?_
      rw [← CX_eq_ctrl]
      exact CX_mem_gatesF _
  · -- F_[a,b], from CF
    obtain ⟨n, rfl⟩ := hpos a
    rcases n with _ | n
    · exact clean_multiLevel_zero hGray hBBC hG F_unitary (F_mem_gatesF' _) _
    · exact hcor 1 F F_unitary ⟨0, by omega, cfF_dirty⟩ (n + 1) (by omega) _

end Sol
