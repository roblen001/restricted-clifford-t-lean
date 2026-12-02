import RestrictedCliffordT.Solution.MultiLevel

/-!
# Gates (machine-checked)

Facts about the gates of §4 and the generators (2): unitarity, entries in D, and how
the one- and two-level generators act on vectors.
-/

open Matrix
open scoped Kronecker

namespace Sol

/-! ## The gates -/

lemma sqrt2_mul_self : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

lemma sqrt2_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 := by
  intro h
  have := sqrt2_mul_self
  rw [h, zero_mul] at this
  norm_num at this

lemma negOne_unitary : negOne ∈ unitaryGroup (Fin 1) ℂ := by
  rw [mem_unitaryGroup_iff']
  ext i j
  fin_cases i
  fin_cases j
  simp [negOne, star_eq_conjTranspose, Matrix.mul_apply]

lemma X_unitary : X ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [X, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]

/-- The integer matrix `[1 1; 1 −1]`. -/
def σ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, -1]

lemma H_apply (a b : Fin 2) : H a b = (σ a b : ℂ) / (Real.sqrt 2 : ℂ) := by
  fin_cases a <;> fin_cases b <;> simp [H, σ, div_eq_inv_mul]

lemma H_mul_H (a b c d : Fin 2) : H a b * H c d = ((σ a b * σ c d : ℤ) : ℂ) / 2 := by
  rw [H_apply, H_apply, div_mul_div_comm, sqrt2_mul_self]
  push_cast
  ring

lemma H_unitary : H ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff']
  ext i j
  have hs : star (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := Complex.conj_ofReal _
  rw [star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [conjTranspose_apply, H_apply, star_div₀, hs, star_intCast]
  have h2 := sqrt2_mul_self
  have h0 := sqrt2_ne_zero
  fin_cases i <;> fin_cases j <;> simp [σ] <;> field_simp <;>
    first | linear_combination (-1 : ℂ) * h2 | ring

lemma HH_apply (i j : Fin 4) :
    HH i j = H ((finProdFinEquiv (m := 2) (n := 2)).symm i).1
        ((finProdFinEquiv (m := 2) (n := 2)).symm j).1 *
      H ((finProdFinEquiv (m := 2) (n := 2)).symm i).2
        ((finProdFinEquiv (m := 2) (n := 2)).symm j).2 := rfl

lemma HH_unitary : HH ∈ unitaryGroup (Fin 4) ℂ := by
  have hH : Hᴴ * H = 1 := by
    rw [← star_eq_conjTranspose]
    exact (mem_unitaryGroup_iff').1 H_unitary
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, HH, reindex_apply, conjTranspose_submatrix,
    submatrix_mul_equiv, conjTranspose_kronecker, ← mul_kronecker_mul, hH, one_kronecker_one,
    submatrix_one_equiv]

lemma HH_eq : HH = (1 / 2 : ℂ) • !![1, 1, 1, 1; 1, -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1] := by
  ext i j
  rw [HH_apply, H_mul_H]
  fin_cases i <;> fin_cases j <;> simp [σ, finProdFinEquiv, Fin.divNat, Fin.modNat] <;> ring

lemma negOne_D : MatD negOne := fun i j => by
  fin_cases i
  fin_cases j
  simpa [negOne] using D_neg D_one

lemma X_D : MatD X := fun i j => by
  fin_cases i <;> fin_cases j <;> simp [X, D_zero, D_one]

lemma HH_D : MatD HH := fun i j => by
  rw [HH_apply, H_mul_H]
  have key : ∀ z : ℤ, (z : ℂ) / 2 ∈ D := fun z => ⟨z, 1, by norm_num⟩
  exact key _

lemma gen_unitary {n : ℕ} {G : Matrix (Fin n) (Fin n) ℂ} (hG : G ∈ generatorsDyadicRing n) :
    G ∈ unitaryGroup (Fin n) ℂ := by
  rcases hG with (⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩
  · exact mL_unitary negOne_unitary a
  · exact mL_unitary X_unitary a
  · exact mL_unitary HH_unitary a

lemma gen_D {n : ℕ} {G : Matrix (Fin n) (Fin n) ℂ} (hG : G ∈ generatorsDyadicRing n) :
    MatD G := by
  rcases hG with (⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩
  · exact MatD_mL negOne_D a
  · exact MatD_mL X_D a
  · exact MatD_mL HH_D a

lemma gen_lift {m n : ℕ} {G : Matrix (Fin m) (Fin m) ℂ} (hG : G ∈ generatorsDyadicRing m)
    (e : Fin m ↪ Fin n) : multiLevel G e ∈ generatorsDyadicRing n := by
  rcases hG with (⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩
  · exact Or.inl (Or.inl ⟨a.trans e, (mL_comp negOne a e).symm⟩)
  · exact Or.inl (Or.inr ⟨a.trans e, (mL_comp X a e).symm⟩)
  · exact Or.inr ⟨a.trans e, (mL_comp HH a e).symm⟩

lemma list_prod_unitary {n : ℕ} {L : List (Matrix (Fin n) (Fin n) ℂ)}
    (hL : ∀ G ∈ L, G ∈ generatorsDyadicRing n) : L.prod ∈ unitaryGroup (Fin n) ℂ :=
  list_prod_mem (fun G hG => gen_unitary (hL G hG))

lemma list_prod_D {n : ℕ} {L : List (Matrix (Fin n) (Fin n) ℂ)}
    (hL : ∀ G ∈ L, G ∈ generatorsDyadicRing n) : MatD L.prod :=
  MatD_list_prod L (fun G hG => gen_D (hL G hG))

lemma unit_preserved {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ unitaryGroup (Fin n) ℂ)
    (v : Fin n → ℂ) : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose,
    (mem_unitaryGroup_iff').1 hU, one_mulVec]

lemma negOne_at_mulVec {n : ℕ} (i : Fin n) (x : Fin n → ℂ) :
    multiLevel negOne (pt i) *ᵥ x = Function.update x i (-x i) := by
  funext j
  by_cases hj : j = i
  · subst hj
    change (multiLevel negOne (pt j) *ᵥ x) ((pt j) 0) = _
    rw [mL_mulVec_emb]
    simp [negOne, mulVec, dotProduct]
  · rw [mL_mulVec_of_not_mem, Function.update_of_ne hj]
    rintro ⟨_, rfl⟩
    exact hj rfl

lemma negOne_at_pow_mulVec {n : ℕ} (i : Fin n) (e : ℕ) (x : Fin n → ℂ) :
    (multiLevel negOne (pt i) ^ e) *ᵥ x = Function.update x i ((-1) ^ e * x i) := by
  induction e generalizing x with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, ← mulVec_mulVec, negOne_at_mulVec, ih]
    funext j
    by_cases hj : j = i
    · subst hj
      simp [pow_succ]
    · simp [Function.update_of_ne hj]

lemma X_pair_fst {n : ℕ} (j j' : Fin n) (h : j ≠ j') (x : Fin n → ℂ) :
    (multiLevel X (pair j j' h) *ᵥ x) j = x j' := by
  have := mL_mulVec_emb X (pair j j' h) x 0
  rw [pair_zero] at this
  rw [this]
  simp [X, mulVec, dotProduct, Fin.sum_univ_two]

lemma X_pair_snd {n : ℕ} (j j' : Fin n) (h : j ≠ j') (x : Fin n → ℂ) :
    (multiLevel X (pair j j' h) *ᵥ x) j' = x j := by
  have := mL_mulVec_emb X (pair j j' h) x 1
  rw [pair_one] at this
  rw [this]
  simp [X, mulVec, dotProduct, Fin.sum_univ_two]

lemma X_pair_other {n : ℕ} (j j' : Fin n) (h : j ≠ j') (x : Fin n → ℂ) {i : Fin n}
    (hi : i ≠ j) (hi' : i ≠ j') : (multiLevel X (pair j j' h) *ᵥ x) i = x i := by
  apply mL_mulVec_of_not_mem
  simp only [Set.mem_range, Fin.exists_fin_two, pair_zero, pair_one, not_or]
  exact ⟨Ne.symm hi, Ne.symm hi'⟩

end Sol
