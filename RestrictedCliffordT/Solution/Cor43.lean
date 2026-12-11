import RestrictedCliffordT.Solution.Prop42

/-!
# §4: Corollary 4.3 (machine-checked)

W_[a] = V†(CⁿW)V for a permutation matrix V (the paper's proof), with CⁿW from Proposition 4.2
and V from Proposition 4.1. As agreed (FINDINGS.md, I4), W_[a] is 2^{n+m} × 2^{n+m} with n ≥ 1.
-/

open Matrix

namespace Sol

/-- The last 2^m indices of Fin (2^(n+m)): where CⁿW acts as W. -/
def lastEmb (n m : ℕ) : Fin (2 ^ m) ↪ Fin (2 ^ (n + m)) :=
  ⟨fun j => ⟨(2 ^ (n + m) - 2 ^ m) + j, by
      have := j.isLt
      have : 2 ^ m ≤ 2 ^ (n + m) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega⟩,
    fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩

lemma lastEmb_val (n m : ℕ) (j : Fin (2 ^ m)) :
    ((lastEmb n m j : Fin (2 ^ (n + m))) : ℕ) = (2 ^ (n + m) - 2 ^ m) + j := rfl

lemma mem_range_lastEmb {n m : ℕ} (i : Fin (2 ^ (n + m))) :
    i ∈ Set.range (lastEmb n m) ↔ 2 ^ (n + m) - 2 ^ m ≤ (i : ℕ) := by
  constructor
  · rintro ⟨j, rfl⟩
    rw [lastEmb_val]
    omega
  · intro h
    refine ⟨⟨i - (2 ^ (n + m) - 2 ^ m), by
      have := i.isLt
      have : 2 ^ m ≤ 2 ^ (n + m) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega⟩, Fin.ext ?_⟩
    rw [lastEmb_val]
    simp only
    omega

/-- CⁿW is the multi-level matrix W on the last 2^m indices. -/
lemma ctrl_eq_multiLevel (n : ℕ) {m : ℕ} (W : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    ctrl n W = multiLevel W (lastEmb n m) := by
  ext i k
  simp only [ctrl, reindex_apply, submatrix_apply, finCongr_symm, finCongr_apply,
    directSum_apply, Fin.val_cast]
  by_cases hi : (i : ℕ) < 2 ^ (n + m) - 2 ^ m
  · rw [dite_eq_left hi, mL_apply_left W _ (fun h => by
      have := (mem_range_lastEmb i).1 h
      omega)]
    by_cases hk : (k : ℕ) < 2 ^ (n + m) - 2 ^ m
    · rw [dite_eq_left hk]
      refine Matrix.one_apply.trans ?_
      rw [Matrix.one_apply]
      simp [Fin.ext_iff]
    · rw [dite_eq_right hk, Matrix.one_apply,
        ite_eq_right (fun h : i = k => hk (by rw [← h]; exact hi))]
  · rw [dite_eq_right hi]
    by_cases hk : (k : ℕ) < 2 ^ (n + m) - 2 ^ m
    · rw [dite_eq_left hk, mL_apply_right W _ _ (fun h => by
        have := (mem_range_lastEmb k).1 h
        omega), Matrix.one_apply, ite_eq_right (fun h : i = k => hi (by rw [h]; exact hk))]
    · rw [dite_eq_right hk]
      obtain ⟨i', rfl⟩ := (mem_range_lastEmb i).2 (by omega)
      obtain ⟨k', rfl⟩ := (mem_range_lastEmb k).2 (by omega)
      rw [mL_apply_emb]
      congr 1 <;> apply Fin.ext <;> simp [lastEmb_val]

/-- Relabelling the indices of a multi-level matrix by a permutation. -/
lemma multiLevel_submatrix {m N : ℕ} (W : Matrix (Fin m) (Fin m) ℂ) (a b : Fin m ↪ Fin N)
    (τ : Equiv.Perm (Fin N)) (h : ∀ j, τ (a j) = b j) :
    (multiLevel W b).submatrix τ τ = multiLevel W a := by
  have hnot : ∀ i, i ∉ Set.range a → τ i ∉ Set.range b := by
    rintro i hi ⟨j, hj⟩
    exact hi ⟨j, τ.injective ((h j).trans hj)⟩
  ext i k
  rw [submatrix_apply]
  by_cases hi : i ∈ Set.range a
  · by_cases hk : k ∈ Set.range a
    · obtain ⟨i', rfl⟩ := hi
      obtain ⟨k', rfl⟩ := hk
      rw [h, h, mL_apply_emb, mL_apply_emb]
    · rw [mL_apply_right W b _ (hnot k hk), mL_apply_right W a _ hk]
      refine Matrix.one_apply.trans ?_
      rw [Matrix.one_apply]
      simp only [τ.injective.eq_iff]
  · rw [mL_apply_left W b (hnot i hi), mL_apply_left W a hi]
    refine Matrix.one_apply.trans ?_
    rw [Matrix.one_apply]
    simp only [τ.injective.eq_iff]

/-- The paper's V: a permutation τ with W_[a] = P_τ (CⁿW) P_τ⁻¹. -/
lemma exists_perm_multiLevel (n : ℕ) {m : ℕ} (W : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
    (a : Fin (2 ^ m) ↪ Fin (2 ^ (n + m))) :
    ∃ τ : Equiv.Perm (Fin (2 ^ (n + m))),
      multiLevel W a = τ.permMatrix ℂ * ctrl n W * τ⁻¹.permMatrix ℂ := by
  classical
  let e : {x // x ∈ Set.range a} ≃ {x // x ∈ Set.range (lastEmb n m)} :=
    (Equiv.ofInjective a a.injective).symm.trans (Equiv.ofInjective _ (lastEmb n m).injective)
  refine ⟨e.extendSubtype, ?_⟩
  have h : ∀ j, e.extendSubtype (a j) = lastEmb n m j := fun j => by
    rw [Equiv.extendSubtype_apply_of_mem e _ ⟨j, rfl⟩]
    simp only [e, Equiv.trans_apply]
    rw [Equiv.ofInjective_symm_apply]
    rfl
  rw [show e.extendSubtype.permMatrix ℂ * ctrl n W * e.extendSubtype⁻¹.permMatrix ℂ =
      (ctrl n W).submatrix e.extendSubtype e.extendSubtype from by
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
      Equiv.Perm.inv_def]]
  rw [ctrl_eq_multiLevel, multiLevel_submatrix W a (lastEmb n m) _ h]

/-- The argument of Corollary 4.3: from a circuit D for CⁿW with one clean ancilla,
W_[a] = P_τ (CⁿW) P_τ⁻¹ has one with P_τ from Proposition 4.1 (the clean ancilla serving as
its dirty ancilla). Here n = 0 is allowed. -/
theorem clean_multiLevel_of_cleanFor (hGray : GrayCode) (hBBC : BBC95) {G : Set Gate}
    (hG : toffoliGates ⊆ G) {n m : ℕ} {W : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    (hW : W ∈ unitaryGroup (Fin (2 ^ m)) ℂ)
    {D : Matrix (Fin (2 ^ (n + m + 1))) (Fin (2 ^ (n + m + 1))) ℂ}
    (hD : D ∈ circuitMatrices G (n + m + 1)) (hDW : CleanFor D (ctrl n W))
    (a : Fin (2 ^ m) ↪ Fin (2 ^ (n + m))) :
    ∃ k ≤ 1, RepresentsClean G (n + m) k (multiLevel W a) := by
  obtain ⟨τ, hτ⟩ := exists_perm_multiLevel n W a
  have hP : ∀ σ : Equiv.Perm (Fin (2 ^ (n + m))),
      placed (σ.permMatrix ℂ) (Fin.castAddEmb 1) ∈ circuitMatrices G (n + m + 1) :=
    fun σ => circuitMatrices_mono hG (placed_permMatrix_mem hGray hBBC σ)
  refine ⟨1, le_rfl, representsClean_of_cleanFor (mL_unitary hW a)
    (mul_mem_circuitMatrices (mul_mem_circuitMatrices (hP τ) hD) (hP τ⁻¹)) ?_⟩
  rw [hτ]
  exact ((cleanFor_placed _).mul hDW).mul (cleanFor_placed _)

/-- Corollary 4.3 (p. 7). Let W be a 2^m × 2^m unitary matrix and let 𝒢 be a set of gates. If
CW can be exactly represented over {X, CX, CCX} ∪ 𝒢 with at most one dirty ancilla, then
W_[a₁, a₂, …, a_{2^m}] is representable over {X, CX, CCX} ∪ 𝒢 with at most one clean ancilla.
(Here W_[a] is 2^{n+m} × 2^{n+m} with n ≥ 1, as in the paper's proof; see FINDINGS.md, I4.) -/
theorem cor_4_3 (hGray : GrayCode) (hBBC : BBC95) (G : Set Gate) (m : ℕ)
    (W : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (hW : W ∈ unitaryGroup (Fin (2 ^ m)) ℂ)
    (hCW : ∃ k ≤ 1, RepresentsDirty ({⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩} ∪ G) (1 + m) k (ctrl 1 W))
    (n : ℕ) (hn : 1 ≤ n) (a : Fin (2 ^ m) ↪ Fin (2 ^ (n + m))) :
    ∃ k ≤ 1, RepresentsClean ({⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩} ∪ G) (n + m) k (multiLevel W a) := by
  obtain ⟨D, hD, hDW⟩ := clean_ctrl hBBC Set.subset_union_left hCW n hn
  exact clean_multiLevel_of_cleanFor hGray hBBC Set.subset_union_left hW hD hDW a

end Sol
