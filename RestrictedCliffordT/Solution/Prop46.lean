import RestrictedCliffordT.Solution.Cor45
import RestrictedCliffordT.Solution.DICase

/-!
# §4: Proposition 4.6 (machine-checked)

The paper's proof: by Corollary 4.3 it suffices to build CS and C(ωH) over
{X, CX, CCX, ωH, S} with at most one dirty ancilla, using the two circuit identities of the
proof. The CS circuit is used with S and S† swapped: as printed it gives CS† (FINDINGS.md, I7).
S† = S³ and (ωH)† = (ωH)⁷ are circuits over the gate set. For i_[a], X_[a,b] and ωH_[a,b] on
fewer qubits than Corollary 4.3 needs (FINDINGS.md, I4), the direct circuits are used.
-/

open Matrix

namespace Sol

/-! ## Identities of 2 × 2 matrices -/

lemma S_unitary : S ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [S, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]

lemma S_mul_S : S * S = Zg := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [S, Zg, Matrix.mul_apply, Fin.sum_univ_two]

lemma S_pow_three : S ^ 3 = !![1, 0; 0, -Complex.I] := by
  rw [pow_succ, sq, S_mul_S]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [S, Zg, Matrix.mul_apply, Fin.sum_univ_two]

lemma S_pow_three_mul_S : S ^ 3 * S = 1 := by
  rw [S_pow_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]

lemma S_pow_three_mul_Zg : S ^ 3 * Zg = S := by
  rw [S_pow_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [S, Zg, Matrix.mul_apply, Fin.sum_univ_two]

lemma XSXS : X * S * X * S = Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [X, S, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_fin_two]

lemma omega_mul_self : omega * omega = Complex.I := by
  rw [omega_eq_paper, div_mul_div_comm, sqrt2_mul_self]
  linear_combination (1 / 2 : ℂ) * Complex.I_mul_I

lemma omegaH_mul_self : omegaH * omegaH = Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [omegaH, smul_mul_smul_comm, omega_mul_self, H_mul_H_eq_one]

lemma omegaH_pow_seven : omegaH ^ 7 = (-Complex.I) • omegaH := by
  have h6 : omegaH ^ 6 = (-Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [show 6 = 2 * 3 from rfl, pow_mul, sq, omegaH_mul_self, smul_pow, one_pow]
    congr 1
    linear_combination Complex.I * Complex.I_sq
  rw [pow_succ, h6, smul_mul_assoc, one_mul]

lemma omegaH_pow_seven_mul : omegaH ^ 7 * omegaH = 1 := by
  rw [omegaH_pow_seven, smul_mul_assoc, omegaH_mul_self, smul_smul,
    show -Complex.I * Complex.I = 1 by linear_combination (-1 : ℂ) * Complex.I_sq, one_smul]

lemma WXW : omegaH * X * omegaH = Complex.I • Zg := by
  simp only [omegaH, smul_mul_assoc, mul_smul_comm, smul_smul, omega_mul_self, H_X_H]

lemma SWSWS : S * omegaH * S * omegaH * S = Complex.I • omegaH := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, omegaH_apply]
  fin_cases i <;> fin_cases j <;> simp [S, σ] <;> ring_nf <;> simp [Complex.I_sq] <;> ring_nf

lemma cs_block : X * S ^ 3 * omegaH ^ 7 * X * omegaH * X * S =
    Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [omegaH_pow_seven]
  calc X * S ^ 3 * ((-Complex.I) • omegaH) * X * omegaH * X * S
      = (-Complex.I) • (X * S ^ 3 * (omegaH * X * omegaH) * X * S) := by
        simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
    _ = (-Complex.I * Complex.I) • (X * (S ^ 3 * Zg) * X * S) := by
        rw [WXW]
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    _ = Complex.I • 1 := by
        rw [S_pow_three_mul_Zg, XSXS, smul_smul]
        congr 1
        linear_combination (-Complex.I) * Complex.I_sq

lemma cs_block0 : S ^ 3 * omegaH ^ 7 * omegaH * S = 1 := by
  rw [mul_assoc (S ^ 3), omegaH_pow_seven_mul, mul_one, S_pow_three_mul_S]

lemma cw_block : S * omegaH ^ 7 * S * omegaH * S = omegaH := by
  rw [omegaH_pow_seven]
  calc S * ((-Complex.I) • omegaH) * S * omegaH * S
      = (-Complex.I) • (S * omegaH * S * omegaH * S) := by
        simp only [smul_mul_assoc, mul_smul_comm]
    _ = omegaH := by
        rw [SWSWS, smul_smul,
          show -Complex.I * Complex.I = 1 by linear_combination (-1 : ℂ) * Complex.I_sq, one_smul]

/-! ## The gate set {X, CX, CCX, ωH, S} -/

/-- The gate set {X, CX, CCX, ωH, S} of Proposition 4.6. -/
noncomputable abbrev gatesWS : Set Gate := {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, omegaH⟩, ⟨1, S⟩}

lemma toffoliGates_sub_gatesWS : toffoliGates ⊆ gatesWS := by
  intro g hg
  simp only [toffoliGates, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl <;> simp [gatesWS]

lemma gatesWS_eq :
    ({⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩} ∪ {⟨1, omegaH⟩, ⟨1, S⟩} : Set Gate) = gatesWS := by
  ext g
  simp only [gatesWS, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

lemma X_mem_gatesWS {w : ℕ} (b : Fin 1 ↪ Fin w) :
    placed (k := 1) X b ∈ circuitMatrices gatesWS w :=
  placed_mem_circuitMatrices (by simp [gatesWS]) b

lemma CX_mem_gatesWS {w : ℕ} (b : Fin 2 ↪ Fin w) : placed CX b ∈ circuitMatrices gatesWS w :=
  placed_mem_circuitMatrices (by simp [gatesWS]) b

lemma CCX_mem_gatesWS {w : ℕ} (b : Fin 3 ↪ Fin w) : placed CCX b ∈ circuitMatrices gatesWS w :=
  placed_mem_circuitMatrices (by simp [gatesWS]) b

lemma omegaH_mem_gatesWS {w : ℕ} (b : Fin 1 ↪ Fin w) (e : ℕ) :
    placed (k := 1) (omegaH ^ e) b ∈ circuitMatrices gatesWS w := by
  rw [placed_pow]
  exact pow_mem_circuitMatrices (placed_mem_circuitMatrices (by simp [gatesWS]) b) e

lemma S_mem_gatesWS {w : ℕ} (b : Fin 1 ↪ Fin w) (e : ℕ) :
    placed (k := 1) (S ^ e) b ∈ circuitMatrices gatesWS w := by
  rw [placed_pow]
  exact pow_mem_circuitMatrices (placed_mem_circuitMatrices (by simp [gatesWS]) b) e

lemma S_mem_gatesWS' {w : ℕ} (b : Fin 1 ↪ Fin w) :
    placed (k := 1) S b ∈ circuitMatrices gatesWS w := by
  simpa using S_mem_gatesWS b 1

lemma omegaH_mem_gatesWS' {w : ℕ} (b : Fin 1 ↪ Fin w) :
    placed (k := 1) omegaH b ∈ circuitMatrices gatesWS w := by
  simpa using omegaH_mem_gatesWS b 1

/-! ## CS with a dirty ancilla -/

lemma placed_iGate {w : ℕ} (a : Fin 0 ↪ Fin w) :
    placed (k := 0) iGate a = Complex.I • 1 := by
  apply bv_ext
  intro x y
  have hag : AgreeOff a x y ↔ x = y :=
    ⟨fun h => funext fun t => h t (fun ⟨s, _⟩ => s.elim0), fun h t _ => congrFun h t⟩
  have hi : ∀ i j : Fin 1, iGate i j = Complex.I := by
    intro i j
    fin_cases i
    fin_cases j
    rfl
  by_cases hxy : x = y
  · rw [bv_placed_of_agree _ _ (hag.2 hxy), bv_smul, bv_one, ite_eq_left hxy, mul_one]
    exact hi _ _
  · rw [bv_placed_of_not_agree _ _ (fun h => hxy (hag.1 h)), bv_smul, bv_one, ite_eq_right hxy,
      mul_zero]

/-- The paper's first identity, with S and S† swapped (FINDINGS.md, I7): CS ⊗ I as the circuit, in
time order, S, CCX, ωH, CCX, (ωH)†, S†, CCX, the one-wire gates acting on the third wire (the
dirty ancilla). Here CS = C²i on the first two wires. -/
lemma cs_circuit :
    placed CCX (blkEmb (n := 2) (Function.Embedding.refl (Fin 1))) *
      placed (k := 1) (S ^ 3) ((Function.Embedding.refl (Fin 1)).trans (Fin.natAddEmb 2)) *
      placed (k := 1) (omegaH ^ 7) ((Function.Embedding.refl (Fin 1)).trans (Fin.natAddEmb 2)) *
      placed CCX (blkEmb (n := 2) (Function.Embedding.refl (Fin 1))) *
      placed (k := 1) omegaH ((Function.Embedding.refl (Fin 1)).trans (Fin.natAddEmb 2)) *
      placed CCX (blkEmb (n := 2) (Function.Embedding.refl (Fin 1))) *
      placed (k := 1) S ((Function.Embedding.refl (Fin 1)).trans (Fin.natAddEmb 2)) =
    placed (ctrl 2 (m := 0) iGate) (blkEmb (n := 2) (Fin.castAddEmb 1 : Fin 0 ↪ Fin 1)) := by
  have hX := isBlk_placed_ctrl (n := 2) X (Function.Embedding.refl (Fin 1))
  rw [← CCX_eq_ctrl] at hX
  have hS := isBlk_placed_natAdd (n := 2) (k := 1) S (Function.Embedding.refl (Fin 1))
  have hS3 := isBlk_placed_natAdd (n := 2) (k := 1) (S ^ 3) (Function.Embedding.refl (Fin 1))
  have hW := isBlk_placed_natAdd (n := 2) (k := 1) omegaH (Function.Embedding.refl (Fin 1))
  have hW7 := isBlk_placed_natAdd (n := 2) (k := 1) (omegaH ^ 7)
    (Function.Embedding.refl (Fin 1))
  have ht := isBlk_placed_ctrl (n := 2) (k := 0) (m := 1) iGate
    (Fin.castAddEmb 1 : Fin 0 ↪ Fin 1)
  refine ((((((hX.mul hS3).mul hW7).mul hX).mul hW).mul hX).mul hS).eq (ht.congr fun c => ?_)
  simp only [placed_refl, placed_iGate]
  by_cases hc : ∀ t, c t = 1
  · rw [ite_eq_left hc, ite_eq_left hc]
    exact cs_block.symm
  · rw [ite_eq_right hc, ite_eq_right hc]
    simp only [one_mul, mul_one]
    exact cs_block0.symm

/-- CS = C(S) on two wires is C²i. -/
lemma ctrl_S_eq : ctrl 1 (m := 1) S = ctrl 2 (m := 0) iGate := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma cs_mem :
    placed (ctrl 1 (m := 1) S) (Fin.castAddEmb 1 : Fin (1 + 1) ↪ Fin (1 + 1 + 1)) ∈
      circuitMatrices gatesWS (1 + 1 + 1) := by
  have e : placed (ctrl 1 (m := 1) S) (Fin.castAddEmb 1 : Fin (1 + 1) ↪ Fin (1 + 1 + 1)) =
      placed (ctrl 2 (m := 0) iGate) (blkEmb (n := 2) (Fin.castAddEmb 1 : Fin 0 ↪ Fin 1)) := by
    rw [ctrl_S_eq, blkEmb_castAddEmb]
  rw [e, ← cs_circuit]
  have hX := CCX_mem_gatesWS (blkEmb (n := 2) (Function.Embedding.refl (Fin 1)))
  have hS := S_mem_gatesWS ((Function.Embedding.refl (Fin 1)).trans (Fin.natAddEmb 2)) 3
  have hS1 := S_mem_gatesWS' ((Function.Embedding.refl (Fin 1)).trans (Fin.natAddEmb 2))
  have hW := omegaH_mem_gatesWS ((Function.Embedding.refl (Fin 1)).trans (Fin.natAddEmb 2)) 7
  have hW1 := omegaH_mem_gatesWS' ((Function.Embedding.refl (Fin 1)).trans (Fin.natAddEmb 2))
  exact mul_mem_circuitMatrices (mul_mem_circuitMatrices (mul_mem_circuitMatrices
    (mul_mem_circuitMatrices (mul_mem_circuitMatrices (mul_mem_circuitMatrices hX hS) hW) hX)
    hW1) hX) hS1

theorem cs_dirty : RepresentsDirty gatesWS (1 + 1) 1 (ctrl 1 S) :=
  representsDirty_of_placed (ctrl_mem_unitaryGroup 1 S_unitary) cs_mem

/-! ## C(ωH) with a dirty ancilla -/

/-- The paper's second identity: C(ωH) as the circuit, in time order, CS, ωH, CS, (ωH)†, CS,
where each CS uses the third wire as its dirty ancilla. -/
lemma cw_circuit :
    placed (ctrl 1 (m := 1) S) (blkEmb (n := 1) (Fin.castAddEmb 1 : Fin 1 ↪ Fin 2)) *
      placed (k := 1) (omegaH ^ 7) ((Fin.castAddEmb 1 : Fin 1 ↪ Fin 2).trans (Fin.natAddEmb 1)) *
      placed (ctrl 1 (m := 1) S) (blkEmb (n := 1) (Fin.castAddEmb 1 : Fin 1 ↪ Fin 2)) *
      placed (k := 1) omegaH ((Fin.castAddEmb 1 : Fin 1 ↪ Fin 2).trans (Fin.natAddEmb 1)) *
      placed (ctrl 1 (m := 1) S) (blkEmb (n := 1) (Fin.castAddEmb 1 : Fin 1 ↪ Fin 2)) =
    placed (ctrl 1 (m := 1) omegaH) (blkEmb (n := 1) (Fin.castAddEmb 1 : Fin 1 ↪ Fin 2)) := by
  have hC := isBlk_placed_ctrl (n := 1) S (Fin.castAddEmb 1 : Fin 1 ↪ Fin 2)
  have hW := isBlk_placed_natAdd (n := 1) (k := 1) omegaH (Fin.castAddEmb 1 : Fin 1 ↪ Fin 2)
  have hW7 := isBlk_placed_natAdd (n := 1) (k := 1) (omegaH ^ 7)
    (Fin.castAddEmb 1 : Fin 1 ↪ Fin 2)
  have ht := isBlk_placed_ctrl (n := 1) omegaH (Fin.castAddEmb 1 : Fin 1 ↪ Fin 2)
  refine ((((hC.mul hW7).mul hC).mul hW).mul hC).eq (ht.congr fun c => ?_)
  by_cases hc : ∀ t, c t = 1
  · rw [ite_eq_left hc, ite_eq_left hc, ← placed_mul, ← placed_mul, ← placed_mul, ← placed_mul,
      cw_block]
  · rw [ite_eq_right hc, ite_eq_right hc]
    simp only [one_mul, mul_one]
    rw [← placed_mul, omegaH_pow_seven_mul, placed_one]

theorem cw_dirty : RepresentsDirty gatesWS (1 + 1) 1 (ctrl 1 omegaH) := by
  refine representsDirty_of_placed (ctrl_mem_unitaryGroup 1 omegaH_unitary) ?_
  rw [← blkEmb_castAddEmb, ← cw_circuit]
  have hC : placed (ctrl 1 (m := 1) S) (blkEmb (n := 1) (Fin.castAddEmb 1 : Fin 1 ↪ Fin 2)) ∈
      circuitMatrices gatesWS (1 + 2) := by
    rw [blkEmb_castAddEmb]
    exact cs_mem
  have hW := omegaH_mem_gatesWS ((Fin.castAddEmb 1 : Fin 1 ↪ Fin 2).trans (Fin.natAddEmb 1)) 7
  have hW1 := omegaH_mem_gatesWS' ((Fin.castAddEmb 1 : Fin 1 ↪ Fin 2).trans (Fin.natAddEmb 1))
  exact mul_mem_circuitMatrices (mul_mem_circuitMatrices (mul_mem_circuitMatrices
    (mul_mem_circuitMatrices hC hW) hC) hW1) hC

/-! ## i_[a] on 0 qubits and as S_[b,a] -/

/-- i I is a circuit over {X, CX, CCX, ωH, S}: X S X S on one wire. -/
lemma iI_mem {w : ℕ} (b : Fin 1 ↪ Fin w) :
    (Complex.I • 1 : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ) ∈ circuitMatrices gatesWS w := by
  rw [← placed_one (k := 1) b, ← placed_smul, ← XSXS, placed_mul, placed_mul, placed_mul]
  exact mul_mem_circuitMatrices (mul_mem_circuitMatrices
    (mul_mem_circuitMatrices (X_mem_gatesWS b) (S_mem_gatesWS' b)) (X_mem_gatesWS b))
    (S_mem_gatesWS' b)

lemma iGate_dirty_mem :
    placed (k := 0) iGate (Fin.castAddEmb 1) ∈ circuitMatrices gatesWS (0 + 1) := by
  rw [placed_iGate]
  exact iI_mem (Fin.natAddEmb 0)

lemma S_eq_mL : multiLevel iGate (pt (1 : Fin 2)) = S := by
  have h0 : (0 : Fin 2) ∉ Set.range (pt (1 : Fin 2)) := by
    rintro ⟨t, h⟩
    rw [pt_apply] at h
    exact absurd h (by decide)
  have h11 : multiLevel iGate (pt (1 : Fin 2)) 1 1 = Complex.I := mL_apply_emb iGate (pt 1) 0 0
  have h00 : multiLevel iGate (pt (1 : Fin 2)) 0 0 = 1 := by
    rw [mL_apply_left _ _ h0]
    simp
  have h01 : multiLevel iGate (pt (1 : Fin 2)) 0 1 = 0 := by
    rw [mL_apply_left _ _ h0]
    simp
  have h10 : multiLevel iGate (pt (1 : Fin 2)) 1 0 = 0 := by
    rw [mL_apply_right _ _ _ h0]
    simp
  ext i j
  match i, j with
  | 0, 0 => rw [h00]; simp [S]
  | 0, 1 => rw [h01]; simp [S]
  | 1, 0 => rw [h10]; simp [S]
  | 1, 1 => rw [h11]; simp [S]

/-- i_[a] = S_[b,a] for any b ≠ a. -/
lemma iGate_eq_S_mL {N : ℕ} (a : Fin 1 ↪ Fin N) (b : Fin N) (hb : b ≠ a 0) :
    multiLevel iGate a = multiLevel S (pair b (a 0) hb) := by
  rw [← S_eq_mL, mL_comp]
  congr 1
  ext t
  fin_cases t
  rfl

/-! ## Proposition 4.6 -/

/-- Proposition 4.6 (p. 8). The operators {i_[a], X_[a,b], ωH_[a,b]}, where a and b are distinct
elements of [2ⁿ], can be exactly represented by quantum circuits over {X, CX, CCX, ωH, S}
using at most one clean ancilla.
(The paper writes [n] for [2ⁿ]; see FINDINGS.md, I5.) -/
theorem prop_4_6 (hGray : GrayCode) (hBBC : BBC95) (N : ℕ)
    {M : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ} (hM : M ∈ generatorsDI (2 ^ N)) :
    ∃ k ≤ 1, RepresentsClean gatesWS N k M := by
  have hG : toffoliGates ⊆ gatesWS := toffoliGates_sub_gatesWS
  -- Corollary 4.3 over {X, CX, CCX} ∪ {ωH, S}
  have hcor : ∀ (m : ℕ) (W : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ),
      W ∈ unitaryGroup (Fin (2 ^ m)) ℂ →
      (∃ k ≤ 1, RepresentsDirty gatesWS (1 + m) k (ctrl 1 W)) →
      ∀ (n : ℕ), 1 ≤ n → ∀ a : Fin (2 ^ m) ↪ Fin (2 ^ (n + m)),
      ∃ k ≤ 1, RepresentsClean gatesWS (n + m) k (multiLevel W a) := by
    intro m W hW hCW n hn a
    rw [← gatesWS_eq] at hCW ⊢
    exact cor_4_3 hGray hBBC {⟨1, omegaH⟩, ⟨1, S⟩} m W hW hCW n hn a
  -- the two-level generators need at least one qubit
  have hpos : ∀ a : Fin 2 ↪ Fin (2 ^ N), ∃ n, N = n + 1 := fun a => by
    have h2 := Fintype.card_le_of_embedding a
    simp only [Fintype.card_fin] at h2
    refine ⟨N - 1, ?_⟩
    rcases N with _ | N
    · norm_num at h2
    · omega
  rcases hM with (⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩ <;> beta_reduce
  · -- i_[a] = S_[b,a], from CS
    rcases N with _ | N
    · exact clean_multiLevel_zero (m := 0) hGray hBBC hG iGate_unitary iGate_dirty_mem a
    · have h2 : 1 < 2 ^ (N + 1) := Nat.one_lt_two_pow (by omega)
      obtain ⟨b, hb⟩ : ∃ b : Fin (2 ^ (N + 1)), b ≠ a 0 := by
        by_cases h : a 0 = ⟨0, by omega⟩
        · exact ⟨⟨1, h2⟩, by rw [h]; simp⟩
        · exact ⟨⟨0, by omega⟩, fun h' => h h'.symm⟩
      rw [iGate_eq_S_mL a b hb]
      rcases N with _ | n
      · exact clean_multiLevel_zero hGray hBBC hG S_unitary (S_mem_gatesWS' _) _
      · exact hcor 1 S S_unitary ⟨1, le_rfl, cs_dirty⟩ (n + 1) (by omega) _
  · -- X_[a,b], from CX
    obtain ⟨n, rfl⟩ := hpos a
    rcases n with _ | n
    · exact clean_multiLevel_zero hGray hBBC hG X_unitary (X_mem_gatesWS _) _
    · refine hcor 1 X X_unitary ⟨0, by omega, ?_⟩ (n + 1) (by omega) _
      refine representsDirty_of_placed (ctrl_mem_unitaryGroup 1 X_unitary) ?_
      rw [← CX_eq_ctrl]
      exact CX_mem_gatesWS _
  · -- ωH_[a,b], from C(ωH)
    obtain ⟨n, rfl⟩ := hpos a
    rcases n with _ | n
    · exact clean_multiLevel_zero hGray hBBC hG omegaH_unitary (omegaH_mem_gatesWS' _) _
    · exact hcor 1 omegaH omegaH_unitary ⟨1, le_rfl, cw_dirty⟩ (n + 1) (by omega) _

end Sol
