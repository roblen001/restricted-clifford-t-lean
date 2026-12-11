import RestrictedCliffordT.Solution.Prop44
import RestrictedCliffordT.Solution.SuperIntegral

/-!
# §4: Corollary 4.5 (machine-checked)

The paper gives no proof. It follows from Proposition 4.4:
* H ⊗ H is H on each of its two wires, so circuits over {X, CX, CCX, H ⊗ H} are circuits over
  {X, CX, CCX, H};
* I_{2^{n−1}} ⊗ H is the gate H on the last wire.

On 0 qubits, where Proposition 4.4 does not apply (FINDINGS.md, I6), the only generator is
(−1)_[a] = [−1]. It is −I on the ancilla, and −I = Z X Z X with Z = H X H (FINDINGS.md, D3).
-/

open Matrix
open scoped Kronecker

namespace Sol

/-! ## The gate set {X, CX, CCX, H} -/

/-- The gate set {X, CX, CCX, H} of Corollary 4.5. -/
noncomputable abbrev gatesH : Set Gate := {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩}

lemma toffoliGates_sub_gatesH : toffoliGates ⊆ gatesH := by
  intro g hg
  simp only [toffoliGates, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl <;> simp [gatesH]

lemma H_mem_gatesH {w : ℕ} (b : Fin 1 ↪ Fin w) :
    placed (k := 1) H b ∈ circuitMatrices gatesH w :=
  placed_mem_circuitMatrices (by simp [gatesH]) b

lemma X_mem_gatesH {w : ℕ} (b : Fin 1 ↪ Fin w) :
    placed (k := 1) X b ∈ circuitMatrices gatesH w :=
  placed_mem_circuitMatrices (by simp [gatesH]) b

/-- A gate of a gate set is a circuit over it. -/
lemma gate_mem_circuitMatrices {G : Set Gate} {k : ℕ} {g : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ}
    (hg : (⟨k, g⟩ : Gate) ∈ G) : g ∈ circuitMatrices G k := by
  have h := placed_mem_circuitMatrices hg (Function.Embedding.refl (Fin k))
  rwa [placed_refl] at h

/-- Circuits over {X, CX, CCX, H ⊗ H} are circuits over {X, CX, CCX, H}. -/
lemma gatesHH_sub_gatesH {w : ℕ} : circuitMatrices gatesHH w ⊆ circuitMatrices gatesH w := by
  refine circuitMatrices_of_gates (fun g hg => ?_)
  simp only [gatesHH, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact gate_mem_circuitMatrices (k := 1) (by simp [gatesH])
  · exact gate_mem_circuitMatrices (k := 2) (by simp [gatesH])
  · exact gate_mem_circuitMatrices (k := 3) (by simp [gatesH])
  · change HH ∈ circuitMatrices gatesH 2
    rw [HH_eq_placed]
    exact mul_mem_circuitMatrices (H_mem_gatesH _) (H_mem_gatesH _)

lemma RepresentsClean.mono {G G' : Set Gate} {n k : ℕ} {W : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (h : circuitMatrices G (n + k) ⊆ circuitMatrices G' (n + k))
    (hW : RepresentsClean G n k W) : RepresentsClean G' n k W := by
  obtain ⟨hU, D, hD, hDW⟩ := hW
  exact ⟨hU, D, h hD, hDW⟩

/-- A circuit without ancillas. -/
lemma representsClean_of_mem {G : Set Gate} {N : ℕ} {M : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ}
    (hU : M ∈ unitaryGroup (Fin (2 ^ N)) ℂ) (hM : M ∈ circuitMatrices G N) :
    RepresentsClean G N 0 M :=
  representsClean_of_cleanFor hU (placed_mem_of_mem hM (Fin.castAddEmb 0)) (cleanFor_placed M)

/-! ## I_{2^{n−1}} ⊗ H is H on the last wire -/

lemma IHalfH_eq_placed (n : ℕ) {m : ℕ} (h : m * 2 = 2 ^ (n + 1)) :
    reindex (finCongr h) (finCongr h) (IHalfH m) =
      placed (k := 1) H ((Function.Embedding.refl (Fin 1)).trans (Fin.natAddEmb n)) := by
  have hm : m = 2 ^ n := by
    rw [pow_succ] at h
    omega
  subst hm
  refine IsBlk.eq (n := n) (m := 1) (f := fun _ => H) ?_
    ((isBlk_placed_natAdd (k := 1) H (Function.Embedding.refl (Fin 1))).congr
      (fun _ => placed_refl (w := 1) H))
  have key : ∀ z : Fin (n + 1) → Fin 2,
      (finProdFinEquiv (m := 2 ^ n) (n := 2)).symm ((finCongr h).symm (bits.symm z)) =
        (bits.symm (z ∘ Fin.castAdd 1), z (Fin.natAdd n 0)) := fun z => by
    rw [Equiv.symm_apply_eq]
    apply Fin.ext
    have h1 : ((bits.symm (z ∘ Fin.natAdd n) : Fin (2 ^ 1)) : ℕ) = (z (Fin.natAdd n 0) : ℕ) := by
      rw [bits_symm_val]
      simp
    rw [finCongr_symm, finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val,
      bits_symm_val_append (n := n) (m := 1), h1]
    ring
  have hk : ∀ (a b : Fin (2 ^ n)) (u v : Fin 2),
      ((1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ⊗ₖ H) (a, u) (b, v) =
        (if a = b then 1 else 0) * H u v := fun a b u v => by
    rw [kroneckerMap_apply]
    exact congrArg (· * H u v) (Matrix.one_apply (i := a) (j := b))
  intro x y
  beta_reduce
  rw [bv_one_wire]
  simp only [Function.comp_apply]
  rw [bv, reindex_apply, submatrix_apply, IHalfH, reindex_apply, submatrix_apply, key, key, hk]
  by_cases hxy : x ∘ Fin.castAdd 1 = y ∘ Fin.castAdd 1
  · rw [ite_eq_left hxy]
    simp [hxy]
  · rw [ite_eq_right hxy, ite_eq_right (fun h' => hxy (bits.symm.injective h')), zero_mul]

/-! ## (−1)_[a] on 0 qubits -/

lemma placed_negOne {w : ℕ} (a : Fin 0 ↪ Fin w) :
    placed (k := 0) negOne a = (-1 : ℂ) • 1 := by
  apply bv_ext
  intro x y
  have hag : AgreeOff a x y ↔ x = y :=
    ⟨fun h => funext fun t => h t (fun ⟨s, _⟩ => s.elim0), fun h t _ => congrFun h t⟩
  have hneg : ∀ i j : Fin 1, negOne i j = -1 := by
    intro i j
    fin_cases i
    fin_cases j
    rfl
  by_cases hxy : x = y
  · rw [bv_placed_of_agree _ _ (hag.2 hxy), bv_smul, bv_one, ite_eq_left hxy, mul_one]
    exact hneg _ _
  · rw [bv_placed_of_not_agree _ _ (fun h => hxy (hag.1 h)), bv_smul, bv_one, ite_eq_right hxy,
      mul_zero]

lemma ZXZX : Zg * X * Zg * X = (-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Zg, X, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_fin_two]

/-- −I is a circuit over {X, CX, CCX, H}: Z X Z X on one wire, with Z = H X H. -/
lemma negI_mem {w : ℕ} (b : Fin 1 ↪ Fin w) :
    ((-1 : ℂ) • 1 : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ) ∈ circuitMatrices gatesH w := by
  have hZ : placed (k := 1) Zg b ∈ circuitMatrices gatesH w := by
    rw [← H_X_H, placed_mul, placed_mul]
    exact mul_mem_circuitMatrices
      (mul_mem_circuitMatrices (H_mem_gatesH b) (X_mem_gatesH b)) (H_mem_gatesH b)
  rw [← placed_one (k := 1) b, ← placed_smul, ← ZXZX, placed_mul, placed_mul, placed_mul]
  exact mul_mem_circuitMatrices (mul_mem_circuitMatrices
    (mul_mem_circuitMatrices hZ (X_mem_gatesH b)) hZ) (X_mem_gatesH b)

lemma negOne_dirty_mem :
    placed (k := 0) negOne (Fin.castAddEmb 1) ∈ circuitMatrices gatesH (0 + 1) := by
  rw [placed_negOne]
  exact negI_mem (Fin.natAddEmb 0)

/-! ## Corollary 4.5 -/

/-- Corollary 4.5 (p. 8). The operators {(−1)_[a], X_[a,b], (H ⊗ H)_[a,b,c,d], I_{2^{n−1}} ⊗ H},
where a, b, c, d are distinct elements of [2ⁿ], can be exactly represented by quantum circuits
over {X, CX, CCX, H} using at most one clean ancilla.
(The paper writes [n] for [2ⁿ]; see FINDINGS.md, I5.) -/
theorem cor_4_5 (hGray : GrayCode) (hBBC : BBC95) (N : ℕ)
    {M : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ} (hM : M ∈ generatorsSuperIntegral (2 ^ N)) :
    ∃ k ≤ 1, RepresentsClean gatesH N k M := by
  rcases hM with hM | ⟨m, h, rfl⟩
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · -- 0 qubits: only (−1)_[a] = [−1]
      rcases hM with (⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩ <;> beta_reduce
      · exact clean_multiLevel_zero (m := 0) hGray hBBC toffoliGates_sub_gatesH negOne_unitary
          negOne_dirty_mem a
      · exact absurd (Fintype.card_le_of_embedding a) (by simp)
      · exact absurd (Fintype.card_le_of_embedding a) (by simp)
    · -- Proposition 4.4, with H ⊗ H = (H ⊗ I)(I ⊗ H)
      obtain ⟨k, hk, hR⟩ := prop_4_4 hGray hBBC N hN hM
      exact ⟨k, hk, RepresentsClean.mono gatesHH_sub_gatesH hR⟩
  · -- I_{2^{n−1}} ⊗ H is the gate H on the last wire
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := by
      rcases N with _ | n
      · rw [pow_zero] at h
        omega
      · exact ⟨n, rfl⟩
    refine ⟨0, Nat.zero_le _, representsClean_of_mem
      (reindex_mem_unitaryGroup _ (IHalfH_unitary m)) ?_⟩
    rw [IHalfH_eq_placed n h]
    exact H_mem_gatesH _

end Sol
