import RestrictedCliffordT.Solution.Cor47

/-!
# §4: Proposition 4.8 (machine-checked)

The paper's proof: (−1)_[a] by Proposition 4.4, since circuits over {X, CX, CCX, H ⊗ H} are
circuits over {X, CX, CCX, H, CH} (H ⊗ H is H on each of its two wires); X_[a,b] and H_[a,b] by
Corollary 4.3 from the gates CX and CH. On 0 qubits, where Proposition 4.4 does not apply
(FINDINGS.md, I6), (−1)_[a] = [−1] is −I = ZXZX on the ancilla, as in Corollary 4.5. For X_[a,b] and
H_[a,b] on one qubit (FINDINGS.md, I4), the gates X and H are used directly.
-/

open Matrix

namespace Sol

/-- The gate set {X, CX, CCX, H, CH} of Proposition 4.8. -/
noncomputable abbrev gatesHCH : Set Gate := {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩, ⟨2, CH⟩}

lemma gatesH_sub_gatesHCH : gatesH ⊆ gatesHCH := by
  intro g hg
  simp only [gatesH, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp [gatesHCH]

lemma gatesHCH_eq :
    ({⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩} ∪ {⟨1, H⟩, ⟨2, CH⟩} : Set Gate) = gatesHCH := by
  ext g
  simp only [gatesHCH, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

lemma CH_eq_ctrl : CH = ctrl 1 (m := 1) H := by
  ext i j
  rfl

/-- Proposition 4.8 (p. 8). The operators {(−1)_[a], X_[a,b], H_[a,b]}, where a and b are
distinct elements of [2ⁿ], can be exactly represented by quantum circuits over
{X, CX, CCX, H, CH} using at most one clean ancilla.
(The paper writes [n] for [2ⁿ]; see FINDINGS.md, I5.) -/
theorem prop_4_8 (hGray : GrayCode) (hBBC : BBC95) (N : ℕ)
    {M : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ} (hM : M ∈ generatorsDSqrt2 (2 ^ N)) :
    ∃ k ≤ 1, RepresentsClean gatesHCH N k M := by
  have hG : toffoliGates ⊆ gatesHCH := toffoliGates_sub_gatesH.trans gatesH_sub_gatesHCH
  have hmono : ∀ w, circuitMatrices gatesH w ⊆ circuitMatrices gatesHCH w :=
    fun _ => circuitMatrices_mono gatesH_sub_gatesHCH
  -- Corollary 4.3 over {X, CX, CCX} ∪ {H, CH}
  have hcor : ∀ (m : ℕ) (W : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ),
      W ∈ unitaryGroup (Fin (2 ^ m)) ℂ →
      (∃ k ≤ 1, RepresentsDirty gatesHCH (1 + m) k (ctrl 1 W)) →
      ∀ (n : ℕ), 1 ≤ n → ∀ a : Fin (2 ^ m) ↪ Fin (2 ^ (n + m)),
      ∃ k ≤ 1, RepresentsClean gatesHCH (n + m) k (multiLevel W a) := by
    intro m W hW hCW n hn a
    rw [← gatesHCH_eq] at hCW ⊢
    exact cor_4_3 hGray hBBC {⟨1, H⟩, ⟨2, CH⟩} m W hW hCW n hn a
  -- the two-level generators need at least one qubit
  have hpos : ∀ a : Fin 2 ↪ Fin (2 ^ N), ∃ n, N = n + 1 := fun a => by
    have h2 := Fintype.card_le_of_embedding a
    simp only [Fintype.card_fin] at h2
    refine ⟨N - 1, ?_⟩
    rcases N with _ | N
    · norm_num at h2
    · omega
  rcases hM with (⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩ <;> beta_reduce
  · -- (−1)_[a], by Proposition 4.4
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact clean_multiLevel_zero (m := 0) hGray hBBC hG negOne_unitary
        (hmono _ negOne_dirty_mem) a
    · obtain ⟨k, hk, hR⟩ := prop_4_4 hGray hBBC N hN (Or.inl (Or.inl ⟨a, rfl⟩))
      exact ⟨k, hk, RepresentsClean.mono (fun _ hD => hmono _ (gatesHH_sub_gatesH hD)) hR⟩
  · -- X_[a,b], from CX
    obtain ⟨n, rfl⟩ := hpos a
    rcases n with _ | n
    · exact clean_multiLevel_zero hGray hBBC hG X_unitary (hmono _ (X_mem_gatesH _)) _
    · refine hcor 1 X X_unitary ⟨0, by omega, ?_⟩ (n + 1) (by omega) _
      refine representsDirty_of_placed (ctrl_mem_unitaryGroup 1 X_unitary) ?_
      rw [← CX_eq_ctrl]
      exact placed_mem_circuitMatrices (by simp [gatesHCH]) _
  · -- H_[a,b], from CH
    obtain ⟨n, rfl⟩ := hpos a
    rcases n with _ | n
    · exact clean_multiLevel_zero hGray hBBC hG H_unitary (hmono _ (H_mem_gatesH _)) _
    · refine hcor 1 H H_unitary ⟨0, by omega, ?_⟩ (n + 1) (by omega) _
      refine representsDirty_of_placed (ctrl_mem_unitaryGroup 1 H_unitary) ?_
      rw [← CH_eq_ctrl]
      exact placed_mem_circuitMatrices (by simp [gatesHCH]) _

end Sol
