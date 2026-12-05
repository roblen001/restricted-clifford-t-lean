import RestrictedCliffordT.Solution.Ancillas

/-!
# §4: Proposition 4.1 (machine-checked)

Permutation matrices over {X, CX, CCX} with one dirty ancilla, from E1 ([GS13], proved in
`Solution/Permutations.lean`), E2 (`GrayCode`) and E3 (`BBC95`).
-/

open Matrix

namespace Sol

/-- The gate set {X, CX, CCX} of Proposition 4.1. -/
abbrev toffoliGates : Set Gate := {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩}

lemma X_mem_toffoliGates : (⟨1, X⟩ : Gate) ∈ toffoliGates := by simp [toffoliGates]

/-- The embedding Fin (k + 1) ↪ Fin N that extends a by sending the last wire to t. -/
def snocEmb {k N : ℕ} (a : Fin k ↪ Fin N) (t : Fin N) (ht : t ∉ Set.range a) :
    Fin (k + 1) ↪ Fin N :=
  ⟨Fin.snoc (α := fun _ => Fin N) a t, by
    intro i j h
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
        exact absurd ⟨j, h.symm⟩ ht
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
        exact absurd ⟨i, h⟩ ht
      | cast j =>
        simp only [Fin.snoc_castSucc] at h
        rw [a.injective h]⟩

lemma castAddEmb_trans_snocEmb {k N : ℕ} (a : Fin k ↪ Fin N) (t : Fin N)
    (ht : t ∉ Set.range a) : (Fin.castAddEmb 1).trans (snocEmb a t ht) = a := by
  refine Function.Embedding.ext (fun s => ?_)
  change Fin.snoc (α := fun _ => Fin N) (⇑a) t (Fin.castSucc s) = a s
  exact Fin.snoc_castSucc ..

/-- E3 in a larger circuit: CᵏX placed on any k + 1 wires is a circuit over {X, CX, CCX}
whenever some other wire is available as the dirty ancilla. -/
lemma ctrlX_mem (hBBC : BBC95) {k N : ℕ} (a : Fin (k + 1) ↪ Fin N) {t : Fin N}
    (ht : t ∉ Set.range a) :
    placed (ctrl k (m := 1) X) a ∈ circuitMatrices toffoliGates N := by
  have hD := placed_mem_of_representsDirty (hBBC k)
  rw [← castAddEmb_trans_snocEmb a t ht, ← placed_placed]
  exact placed_mem_of_mem hD _

lemma last_not_mem_range_castAdd (k : ℕ) :
    Fin.last k ∉ Set.range (Fin.castAddEmb 1 : Fin k ↪ Fin (k + 1)) := by
  rintro ⟨s, hs⟩
  have h := congrArg Fin.val hs
  simp only [Fin.coe_castAddEmb, Fin.val_castAdd, Fin.val_last] at h
  omega

/-- Every permutation matrix is a product of two-level X matrices (E1, as in
`gs13_permutations`). -/
lemma permMatrix_eq_prod {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    ∃ Gs : List (Matrix (Fin N) (Fin N) ℂ),
      (∀ G ∈ Gs, G ∈ Set.range (fun a : Fin 2 ↪ Fin N => multiLevel X a)) ∧
      σ.permMatrix ℂ = Gs.prod := by
  obtain ⟨Gs, hGs, hσ⟩ := exists_X_pairs_mulVec σ
  refine ⟨Gs, hGs, ext_mulVec fun x => ?_⟩
  rw [Matrix.permMatrix_mulVec, hσ]

/-- A two-level X gate on N wires, with one more wire as dirty ancilla, is a circuit over
{X, CX, CCX}: E2 writes it over X and C^(N−1)X, and E3 writes each C^(N−1)X. -/
lemma placed_X_pair_mem (hGray : GrayCode) (hBBC : BBC95) {N : ℕ}
    (a : Fin 2 ↪ Fin (2 ^ N)) :
    placed (multiLevel X a) (Fin.castAddEmb 1) ∈ circuitMatrices toffoliGates (N + 1) := by
  cases N with
  | zero =>
    have h01 : a 0 = a 1 := by
      apply Fin.ext
      have h0 := (a 0).isLt
      have h1 := (a 1).isLt
      simp only [pow_zero] at h0 h1
      omega
    exact absurd (a.injective h01) (by decide)
  | succ k =>
    obtain ⟨L, hL, hprod⟩ := hGray k a
    rw [hprod, placed_list_prod]
    refine list_prod_mem_circuitMatrices (fun M' hM' => ?_)
    obtain ⟨M, hM, rfl⟩ := List.mem_map.1 hM'
    obtain ⟨g, hg, b, rfl⟩ := hL M hM
    rw [placed_placed]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact placed_mem_circuitMatrices X_mem_toffoliGates _
    · refine ctrlX_mem hBBC _ (t := Fin.last (k + 1)) ?_
      rintro ⟨s, hs⟩
      exact last_not_mem_range_castAdd (k + 1) ⟨b s, hs⟩

lemma placed_permMatrix_mem (hGray : GrayCode) (hBBC : BBC95) {N : ℕ}
    (σ : Equiv.Perm (Fin (2 ^ N))) :
    placed (σ.permMatrix ℂ) (Fin.castAddEmb 1) ∈ circuitMatrices toffoliGates (N + 1) := by
  obtain ⟨Gs, hGs, hσ⟩ := permMatrix_eq_prod σ
  rw [hσ, placed_list_prod]
  refine list_prod_mem_circuitMatrices (fun M' hM' => ?_)
  obtain ⟨M, hM, rfl⟩ := List.mem_map.1 hM'
  obtain ⟨a, rfl⟩ := hGs M hM
  exact placed_X_pair_mem hGray hBBC a

lemma permMatrix_unitary {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    σ.permMatrix ℂ ∈ unitaryGroup (Fin N) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_permMatrix,
    ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

/-- Proposition 4.1 (p. 7). Any 2ⁿ × 2ⁿ permutation matrix can be exactly represented by a
circuit over {X, CX, CCX} with (at most) one dirty ancilla. -/
theorem prop_4_1 (hGray : GrayCode) (hBBC : BBC95) (N : ℕ) (σ : Equiv.Perm (Fin (2 ^ N))) :
    RepresentsDirty toffoliGates N 1 (σ.permMatrix ℂ) :=
  ⟨permMatrix_unitary σ, _, placed_permMatrix_mem hGray hBBC σ,
    fun ψ φ _ _ => placed_castAdd_mulVec_kronVec _ ψ φ⟩

end Sol
