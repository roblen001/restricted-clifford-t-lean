import RestrictedCliffordT.Solution.MultiLevel

/-!
# Exact synthesis framework (machine-checked)

The argument shared by every case of §5: if every unit vector over a ring R can be reduced
to e₁ by generators (the shape of Lemmas 5.4, 5.14, 5.19, 5.25), then every unitary matrix
over R satisfies G₁ ⋯ G_ℓ V = I (the shape of Theorems 5.5, 5.15, 5.20, 5.26). This is the
paper's "iteratively applying Lemma 5.4 to the columns of V", done as the Giles–Selinger
column recursion that §2 of the paper describes.
-/

open Matrix

namespace Sol

variable {R : Subring ℂ}

/-- All entries of `M` lie in the subring `R`. -/
def MatIn (R : Subring ℂ) {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) : Prop := ∀ i j, M i j ∈ R

lemma MatIn_mul {l m n : ℕ} {A : Matrix (Fin l) (Fin m) ℂ} {B : Matrix (Fin m) (Fin n) ℂ}
    (hA : MatIn R A) (hB : MatIn R B) : MatIn R (A * B) := fun i k => by
  simp only [Matrix.mul_apply]
  exact sum_mem fun j _ => mul_mem (hA i j) (hB j k)

lemma MatIn_one {n : ℕ} : MatIn R (1 : Matrix (Fin n) (Fin n) ℂ) := fun i j => by
  by_cases h : i = j
  · subst h
    simp
  · simp [Matrix.one_apply_ne h]

lemma MatIn_list_prod {n : ℕ} (L : List (Matrix (Fin n) (Fin n) ℂ)) (h : ∀ G ∈ L, MatIn R G) :
    MatIn R L.prod := by
  induction L with
  | nil => rw [List.prod_nil]; exact MatIn_one
  | cons G L ih =>
    rw [List.prod_cons]
    exact MatIn_mul (h G List.mem_cons_self) (ih fun G' hG' => h G' (List.mem_cons_of_mem _ hG'))

lemma mulVec_in {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} {v : Fin n → ℂ} (hA : MatIn R A)
    (hv : ∀ i, v i ∈ R) : ∀ i, (A *ᵥ v) i ∈ R := fun i => by
  simp only [mulVec, dotProduct]
  exact sum_mem fun j _ => mul_mem (hA i j) (hv j)

lemma MatIn_mL {m n : ℕ} {W : Matrix (Fin m) (Fin m) ℂ} (hW : MatIn R W) (a : Fin m ↪ Fin n) :
    MatIn R (multiLevel W a) := fun j k => by
  by_cases h : j ∈ Set.range a ∧ k ∈ Set.range a
  · simp only [multiLevel, dite_eq_left_of_eq_true (eq_true h)]
    exact hW _ _
  · simp only [multiLevel, dite_eq_right_of_eq_false (eq_false h)]
    exact MatIn_one j k

/-- A family of generator sets, one per dimension, as used by the column recursion: every
generator is unitary, has entries in `R`, and stays a generator when lifted along an
embedding of indices. -/
structure GenFamily (R : Subring ℂ) (G : ∀ n : ℕ, Set (Matrix (Fin n) (Fin n) ℂ)) : Prop where
  unitary : ∀ {n : ℕ} {g : Matrix (Fin n) (Fin n) ℂ}, g ∈ G n → g ∈ unitaryGroup (Fin n) ℂ
  entries : ∀ {n : ℕ} {g : Matrix (Fin n) (Fin n) ℂ}, g ∈ G n → MatIn R g
  lift : ∀ {m n : ℕ} {g : Matrix (Fin m) (Fin m) ℂ} (e : Fin m ↪ Fin n),
    g ∈ G m → multiLevel g e ∈ G n

/-- All multi-level matrices `W_[a]` of type `W` in dimension `n` (a ranging over the
injective maps, i.e. distinct indices). -/
def levelSet {k : ℕ} (W : Matrix (Fin k) (Fin k) ℂ) (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  Set.range (fun a : Fin k ↪ Fin n => multiLevel W a)

lemma levelSet_genFamily {k : ℕ} {W : Matrix (Fin k) (Fin k) ℂ}
    (hU : W ∈ unitaryGroup (Fin k) ℂ) (hR : MatIn R W) : GenFamily R (levelSet W) where
  unitary := by
    rintro n g ⟨a, rfl⟩
    exact mL_unitary hU a
  entries := by
    rintro n g ⟨a, rfl⟩
    exact MatIn_mL hR a
  lift := by
    rintro m n g e ⟨a, rfl⟩
    exact ⟨a.trans e, (mL_comp W a e).symm⟩

lemma GenFamily.union {G₁ G₂ : ∀ n : ℕ, Set (Matrix (Fin n) (Fin n) ℂ)}
    (h₁ : GenFamily R G₁) (h₂ : GenFamily R G₂) : GenFamily R (fun n => G₁ n ∪ G₂ n) where
  unitary := by
    rintro n g (hg | hg)
    exacts [h₁.unitary hg, h₂.unitary hg]
  entries := by
    rintro n g (hg | hg)
    exacts [h₁.entries hg, h₂.entries hg]
  lift := by
    rintro m n g e (hg | hg)
    exacts [Or.inl (h₁.lift e hg), Or.inr (h₂.lift e hg)]

/-- The column lemma for a generator family (the shape of Lemma 5.4 with j = e₁): every
unit vector over `R` can be reduced to the first standard basis vector. -/
def ColumnLemma (R : Subring ℂ) (G : ∀ n : ℕ, Set (Matrix (Fin n) (Fin n) ℂ)) : Prop :=
  ∀ (n : ℕ) (v : Fin (n + 1) → ℂ), (∀ i, v i ∈ R) → star v ⬝ᵥ v = 1 →
    ∃ Gs : List (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ), (∀ g ∈ Gs, g ∈ G (n + 1)) ∧
      Gs.prod *ᵥ v = Pi.single 0 1

/-- The column recursion: from the column lemma, every unitary over `R` is reduced to the
identity by generators. -/
theorem exact_synthesis {G : ∀ n : ℕ, Set (Matrix (Fin n) (Fin n) ℂ)} (hG : GenFamily R G)
    (hcolumn : ColumnLemma R G) (n : ℕ) (V : Matrix (Fin n) (Fin n) ℂ)
    (hV : V ∈ unitaryGroup (Fin n) ℂ) (hD : MatIn R V) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ), (∀ g ∈ Gs, g ∈ G n) ∧ Gs.prod * V = 1 := by
  induction n with
  | zero => exact ⟨[], by simp, by ext i; exact i.elim0⟩
  | succ n ih =>
    have hcol : star (fun i => V i 0) ⬝ᵥ (fun i => V i 0) = 1 := by
      have := congrFun (congrFun ((mem_unitaryGroup_iff').1 hV) 0) 0
      simpa [star_eq_conjTranspose, Matrix.mul_apply, dotProduct] using this
    obtain ⟨Gs₁, hGs₁, hcol₁⟩ := hcolumn n (fun i => V i 0) (fun i => hD i 0) hcol
    obtain ⟨W, hW⟩ : ∃ W, W = Gs₁.prod * V := ⟨_, rfl⟩
    have hWU : W ∈ unitaryGroup (Fin (n + 1)) ℂ := by
      rw [hW]
      exact Submonoid.mul_mem _ (list_prod_mem fun g hg => hG.unitary (hGs₁ g hg)) hV
    have hWD : MatIn R W := by
      rw [hW]
      exact MatIn_mul (MatIn_list_prod _ fun g hg => hG.entries (hGs₁ g hg)) hD
    have hW0 : ∀ i, W i 0 = (Pi.single 0 (1 : ℂ) : Fin (n + 1) → ℂ) i := fun i => by
      rw [hW, ← hcol₁]
      simp only [Matrix.mul_apply, mulVec, dotProduct]
    have hW0' : ∀ k, W 0 k = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) 0 k := fun k => by
      have h := congrFun (congrFun ((mem_unitaryGroup_iff').1 hWU) 0) k
      rw [star_eq_conjTranspose, Matrix.mul_apply] at h
      simp only [conjTranspose_apply, hW0] at h
      rw [Finset.sum_eq_single 0] at h
      · simpa using h
      · intro b _ hb
        simp [Pi.single_eq_of_ne hb]
      · simp
    have h0 : (0 : Fin (n + 1)) ∉ Set.range (Fin.succEmb n) := by
      rintro ⟨i, hi⟩
      exact Fin.succ_ne_zero i hi
    let W' : Matrix (Fin n) (Fin n) ℂ := W.submatrix Fin.succ Fin.succ
    have hblock : W = multiLevel W' (Fin.succEmb n) := by
      ext i k
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · rw [hW0', mL_apply_left _ _ h0]
      · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
        · rw [hW0, mL_apply_right _ _ _ h0, Matrix.one_apply_ne (Fin.succ_ne_zero i)]
          simp
        · change W i.succ k.succ = multiLevel W' (Fin.succEmb n) (Fin.succEmb n i) (Fin.succEmb n k)
          rw [mL_apply_emb]
          rfl
    have hW'U : W' ∈ unitaryGroup (Fin n) ℂ := by
      have h := (mem_unitaryGroup_iff').1 hWU
      rw [hblock, star_eq_conjTranspose, mL_conjTranspose, mL_mul] at h
      rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
      ext i k
      have := congrFun (congrFun h (Fin.succEmb n i)) (Fin.succEmb n k)
      rw [mL_apply_emb] at this
      rw [this]
      simp [Matrix.one_apply]
    obtain ⟨Gs', hGs', hfin⟩ := ih W' hW'U (fun i k => hWD _ _)
    refine ⟨Gs'.map (fun g => multiLevel g (Fin.succEmb n)) ++ Gs₁, ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.1 hg with h | h
      · obtain ⟨g', hg', rfl⟩ := List.mem_map.1 h
        exact hG.lift _ (hGs' g' hg')
      · exact hGs₁ g h
    · rw [List.prod_append, mul_assoc, ← hW, hblock, ← mL_list_prod, mL_mul, hfin, mL_one]

end Sol
