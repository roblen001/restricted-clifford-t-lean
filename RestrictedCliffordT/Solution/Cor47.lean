import RestrictedCliffordT.Solution.Prop46

/-!
# §4: Corollary 4.7 (machine-checked)

The paper's proof: Proposition 4.6 and ω = SHSHSH. So ωH = SHSHS (since H² = I), so circuits
over {X, CX, CCX, ωH, S} are circuits over {X, CX, CCX, H, S}; and ωI_n is SHSHSH on the
ancilla.
-/

open Matrix

namespace Sol

/-! ## ω = SHSHSH -/

lemma SHSHS : S * H * S * H * S = omegaH := by
  have h : Complex.I • (S * H * S * H * S) = Complex.I • omegaH := by
    rw [← SWSWS]
    simp only [omegaH, mul_smul_comm, smul_mul_assoc, smul_smul, omega_mul_self]
  exact smul_right_injective _ Complex.I_ne_zero h

/-- §4 (p. 8): ω = SHSHSH. -/
lemma SHSHSH : S * H * S * H * S * H = omega • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [SHSHS, omegaH, smul_mul_assoc, H_mul_H_eq_one]

/-! ## The gate set {X, CX, CCX, H, S} -/

/-- The gate set {X, CX, CCX, H, S} of Corollary 4.7. -/
noncomputable abbrev gatesHS : Set Gate := {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩, ⟨1, S⟩}

lemma H_mem_gatesHS {w : ℕ} (b : Fin 1 ↪ Fin w) :
    placed (k := 1) H b ∈ circuitMatrices gatesHS w :=
  placed_mem_circuitMatrices (by simp [gatesHS]) b

lemma S_mem_gatesHS {w : ℕ} (b : Fin 1 ↪ Fin w) :
    placed (k := 1) S b ∈ circuitMatrices gatesHS w :=
  placed_mem_circuitMatrices (by simp [gatesHS]) b

/-- Circuits over {X, CX, CCX, ωH, S} are circuits over {X, CX, CCX, H, S}. -/
lemma gatesWS_sub_gatesHS {w : ℕ} : circuitMatrices gatesWS w ⊆ circuitMatrices gatesHS w := by
  refine circuitMatrices_of_gates (fun g hg => ?_)
  simp only [gatesWS, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl
  · exact gate_mem_circuitMatrices (k := 1) (by simp [gatesHS])
  · exact gate_mem_circuitMatrices (k := 2) (by simp [gatesHS])
  · exact gate_mem_circuitMatrices (k := 3) (by simp [gatesHS])
  · change omegaH ∈ circuitMatrices gatesHS 1
    rw [← SHSHS, ← placed_refl (w := 1) (S * H * S * H * S), placed_mul, placed_mul, placed_mul,
      placed_mul]
    have hH := H_mem_gatesHS (Function.Embedding.refl (Fin 1))
    have hS := S_mem_gatesHS (Function.Embedding.refl (Fin 1))
    exact mul_mem_circuitMatrices (mul_mem_circuitMatrices (mul_mem_circuitMatrices
      (mul_mem_circuitMatrices hS hH) hS) hH) hS
  · exact gate_mem_circuitMatrices (k := 1) (by simp [gatesHS])

/-- ω I is a circuit over {X, CX, CCX, H, S}: SHSHSH on one wire. -/
lemma omega1_mem {w : ℕ} (b : Fin 1 ↪ Fin w) :
    (omega • 1 : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ) ∈ circuitMatrices gatesHS w := by
  rw [← placed_one (k := 1) b, ← placed_smul, ← SHSHSH, placed_mul, placed_mul, placed_mul,
    placed_mul, placed_mul]
  exact mul_mem_circuitMatrices (mul_mem_circuitMatrices (mul_mem_circuitMatrices
    (mul_mem_circuitMatrices (mul_mem_circuitMatrices (S_mem_gatesHS b) (H_mem_gatesHS b))
    (S_mem_gatesHS b)) (H_mem_gatesHS b)) (S_mem_gatesHS b)) (H_mem_gatesHS b)

/-! ## Corollary 4.7 -/

/-- Corollary 4.7 (p. 8). The operators {i_[a], X_[a,b], ωH_[a,b], ωI_{2ⁿ}}, where a and b are
distinct elements of [2ⁿ], can be exactly represented by quantum circuits over
{X, CX, CCX, H, S} using at most one clean ancilla.
(The paper writes [n] for [2ⁿ] and ωI_n for ωI_{2ⁿ}; see FINDINGS.md, I5.) -/
theorem cor_4_7 (hGray : GrayCode) (hBBC : BBC95) (N : ℕ)
    {M : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ} (hM : M ∈ generatorsSuperGaussian (2 ^ N)) :
    ∃ k ≤ 1, RepresentsClean gatesHS N k M := by
  rcases hM with hM | hM
  · -- Proposition 4.6, with ωH = SHSHS
    obtain ⟨k, hk, hR⟩ := prop_4_6 hGray hBBC N hM
    exact ⟨k, hk, RepresentsClean.mono gatesWS_sub_gatesHS hR⟩
  · -- ωI_n: SHSHSH on the ancilla
    rw [Set.mem_singleton_iff] at hM
    subst hM
    refine ⟨1, le_rfl, representsClean_of_cleanFor (omegaI_unitary _) ?_ (cleanFor_placed _)⟩
    rw [omegaI, placed_smul, placed_one]
    exact omega1_mem (Fin.natAddEmb N)

end Sol
