import RestrictedCliffordT.Solution.Rings

/-!
# Multi-level matrices (machine-checked)

Algebra of multi-level matrices (Definition 3.7): entries, action on vectors, products,
conjugate transpose, composition, and the embeddings used for one- and two-level
matrices.
-/

open Matrix
open scoped Kronecker

namespace Sol

/-! ## Multi-level matrices (Def 3.7) -/

section MultiLevel

variable {m n : ℕ}

lemma mL_apply_emb (W : Matrix (Fin m) (Fin m) ℂ) (a : Fin m ↪ Fin n) (i k : Fin m) :
    multiLevel W a (a i) (a k) = W i k := by
  simp only [multiLevel]
  rw [dite_eq_left_of_eq_true (eq_true ⟨Set.mem_range_self i, Set.mem_range_self k⟩)]
  simp

lemma mL_apply_left (W : Matrix (Fin m) (Fin m) ℂ) (a : Fin m ↪ Fin n) {j : Fin n}
    (hj : j ∉ Set.range a) (k : Fin n) :
    multiLevel W a j k = (1 : Matrix (Fin n) (Fin n) ℂ) j k := by
  simp only [multiLevel]
  rw [dite_eq_right_of_eq_false (eq_false (fun h => hj h.1))]

lemma mL_apply_right (W : Matrix (Fin m) (Fin m) ℂ) (a : Fin m ↪ Fin n) (j : Fin n)
    {k : Fin n} (hk : k ∉ Set.range a) :
    multiLevel W a j k = (1 : Matrix (Fin n) (Fin n) ℂ) j k := by
  simp only [multiLevel]
  rw [dite_eq_right_of_eq_false (eq_false (fun h => hk h.2))]

lemma mL_mulVec_emb (W : Matrix (Fin m) (Fin m) ℂ) (a : Fin m ↪ Fin n) (x : Fin n → ℂ)
    (i : Fin m) : (multiLevel W a *ᵥ x) (a i) = (W *ᵥ (x ∘ a)) i := by
  simp only [mulVec, dotProduct, Function.comp_apply]
  symm
  refine Fintype.sum_of_injective a a.injective _ _ ?_ ?_
  · intro l hl
    rw [mL_apply_right W a (a i) hl, Matrix.one_apply_ne, zero_mul]
    rintro rfl
    exact hl (Set.mem_range_self i)
  · intro k
    rw [mL_apply_emb]

lemma mL_mulVec_of_not_mem (W : Matrix (Fin m) (Fin m) ℂ) (a : Fin m ↪ Fin n)
    (x : Fin n → ℂ) {j : Fin n} (hj : j ∉ Set.range a) : (multiLevel W a *ᵥ x) j = x j := by
  have h : (fun l => multiLevel W a j l) = fun l => (1 : Matrix (Fin n) (Fin n) ℂ) j l := by
    funext l
    exact mL_apply_left W a hj l
  change (fun l => multiLevel W a j l) ⬝ᵥ x = x j
  rw [h]
  exact congrFun (one_mulVec x) j

lemma comp_mL_mulVec (W : Matrix (Fin m) (Fin m) ℂ) (a : Fin m ↪ Fin n) (x : Fin n → ℂ) :
    (multiLevel W a *ᵥ x) ∘ a = W *ᵥ (x ∘ a) := by
  funext i
  exact mL_mulVec_emb W a x i

lemma ext_mulVec {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℂ} (h : ∀ x, A *ᵥ x = B *ᵥ x) :
    A = B := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [mulVec_single_one] using this

lemma mL_mul (A B : Matrix (Fin m) (Fin m) ℂ) (a : Fin m ↪ Fin n) :
    multiLevel A a * multiLevel B a = multiLevel (A * B) a := by
  apply ext_mulVec
  intro x
  rw [← mulVec_mulVec]
  funext j
  by_cases hj : j ∈ Set.range a
  · obtain ⟨i, rfl⟩ := hj
    rw [mL_mulVec_emb, mL_mulVec_emb, comp_mL_mulVec, mulVec_mulVec]
  · rw [mL_mulVec_of_not_mem _ _ _ hj, mL_mulVec_of_not_mem _ _ _ hj,
      mL_mulVec_of_not_mem _ _ _ hj]

lemma mL_one (a : Fin m ↪ Fin n) : multiLevel (1 : Matrix (Fin m) (Fin m) ℂ) a = 1 := by
  apply ext_mulVec
  intro x
  funext j
  by_cases hj : j ∈ Set.range a
  · obtain ⟨i, rfl⟩ := hj
    simp [mL_mulVec_emb]
  · rw [mL_mulVec_of_not_mem _ _ _ hj, one_mulVec]

lemma mL_conjTranspose (W : Matrix (Fin m) (Fin m) ℂ) (a : Fin m ↪ Fin n) :
    (multiLevel W a)ᴴ = multiLevel Wᴴ a := by
  ext j k
  rw [conjTranspose_apply]
  by_cases hj : j ∈ Set.range a
  · by_cases hk : k ∈ Set.range a
    · obtain ⟨i, rfl⟩ := hj
      obtain ⟨l, rfl⟩ := hk
      rw [mL_apply_emb, mL_apply_emb, conjTranspose_apply]
    · rw [mL_apply_left _ _ hk, mL_apply_right _ _ _ hk]
      by_cases hjk : j = k
      · subst hjk
        simp
      · simp [Matrix.one_apply_ne hjk, Matrix.one_apply_ne (Ne.symm hjk)]
  · rw [mL_apply_right _ _ _ hj, mL_apply_left _ _ hj]
    by_cases hjk : j = k
    · subst hjk
      simp
    · simp [Matrix.one_apply_ne hjk, Matrix.one_apply_ne (Ne.symm hjk)]

lemma mL_unitary {W : Matrix (Fin m) (Fin m) ℂ} (hW : W ∈ unitaryGroup (Fin m) ℂ)
    (a : Fin m ↪ Fin n) : multiLevel W a ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, mL_conjTranspose, mL_mul,
    ← star_eq_conjTranspose, (mem_unitaryGroup_iff').1 hW, mL_one]

lemma mL_comp {k : ℕ} (W : Matrix (Fin k) (Fin k) ℂ) (b : Fin k ↪ Fin m) (a : Fin m ↪ Fin n) :
    multiLevel (multiLevel W b) a = multiLevel W (b.trans a) := by
  apply ext_mulVec
  intro x
  funext j
  by_cases hj : j ∈ Set.range a
  · obtain ⟨i, rfl⟩ := hj
    rw [mL_mulVec_emb]
    by_cases hi : i ∈ Set.range b
    · obtain ⟨l, rfl⟩ := hi
      have h : a (b l) = (b.trans a) l := rfl
      rw [mL_mulVec_emb, h, mL_mulVec_emb]
      rfl
    · have hi' : a i ∉ Set.range (b.trans a) := by
        rintro ⟨l, hl⟩
        exact hi ⟨l, a.injective hl⟩
      rw [mL_mulVec_of_not_mem _ _ _ hi, mL_mulVec_of_not_mem _ _ _ hi']
      rfl
  · have hj' : j ∉ Set.range (b.trans a) := by
      rintro ⟨l, rfl⟩
      exact hj ⟨b l, rfl⟩
    rw [mL_mulVec_of_not_mem _ _ _ hj, mL_mulVec_of_not_mem _ _ _ hj']

lemma mL_list_prod (L : List (Matrix (Fin m) (Fin m) ℂ)) (a : Fin m ↪ Fin n) :
    multiLevel L.prod a = (L.map (fun G => multiLevel G a)).prod := by
  induction L with
  | nil => simp [mL_one]
  | cons G L ih => rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih, mL_mul]

lemma mL_pow (A : Matrix (Fin m) (Fin m) ℂ) (a : Fin m ↪ Fin n) (e : ℕ) :
    multiLevel (A ^ e) a = multiLevel A a ^ e := by
  induction e with
  | zero => simp [mL_one]
  | succ e ih => rw [pow_succ, pow_succ, ← ih, mL_mul]

lemma MatD_mL {W : Matrix (Fin m) (Fin m) ℂ} (hW : MatD W) (a : Fin m ↪ Fin n) :
    MatD (multiLevel W a) := fun j k => by
  by_cases h : j ∈ Set.range a ∧ k ∈ Set.range a
  · simp only [multiLevel, dite_eq_left_of_eq_true (eq_true h)]
    exact hW _ _
  · simp only [multiLevel, dite_eq_right_of_eq_false (eq_false h)]
    exact MatD_one j k

end MultiLevel

/-- The embedding `Fin 1 ↪ Fin n` with value `i`, used for `(−1)_[i]`. -/
def pt {n : ℕ} (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩

/-- The embedding `Fin 2 ↪ Fin n` with values `j, j'`, used for `X_[j,j']`. -/
def pair {n : ℕ} (j j' : Fin n) (h : j ≠ j') : Fin 2 ↪ Fin n :=
  ⟨![j, j'], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩

@[simp] lemma pt_apply {n : ℕ} (i : Fin n) (x : Fin 1) : pt i x = i := rfl

@[simp] lemma pair_zero {n : ℕ} (j j' : Fin n) (h : j ≠ j') : pair j j' h 0 = j := rfl

@[simp] lemma pair_one {n : ℕ} (j j' : Fin n) (h : j ≠ j') : pair j j' h 1 = j' := rfl

end Sol
