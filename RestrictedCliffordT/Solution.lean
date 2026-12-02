import RestrictedCliffordT.Spec.Defs

/-!
# Solution (machine-checked)

Proofs of the theorems stated in `Spec/Challenge.lean`. Each one is restated here
under the same name with the same statement. `lake comparator` checks that the
statements match.

The sections follow the order of the paper. Results the paper numbers have a short
docstring naming them. Every other lemma is a helper that the paper does not state.

The file ends with `#print axioms` for each main theorem.
-/

open Matrix
open scoped Kronecker

namespace Sol

/-! ## Dyadic fractions -/

lemma D_intCast (z : ℤ) : (z : ℂ) ∈ D := ⟨z, 0, by simp⟩

lemma D_zero : (0 : ℂ) ∈ D := by simpa using D_intCast 0

lemma D_one : (1 : ℂ) ∈ D := by simpa using D_intCast 1

lemma D_add {x y : ℂ} (hx : x ∈ D) (hy : y ∈ D) : x + y ∈ D := by
  obtain ⟨u, p, rfl⟩ := hx
  obtain ⟨v, q, rfl⟩ := hy
  refine ⟨u * 2 ^ q + v * 2 ^ p, p + q, ?_⟩
  push_cast
  field_simp
  ring

lemma D_mul {x y : ℂ} (hx : x ∈ D) (hy : y ∈ D) : x * y ∈ D := by
  obtain ⟨u, p, rfl⟩ := hx
  obtain ⟨v, q, rfl⟩ := hy
  refine ⟨u * v, p + q, ?_⟩
  push_cast
  field_simp
  ring

lemma D_neg {x : ℂ} (hx : x ∈ D) : -x ∈ D := by
  obtain ⟨u, p, rfl⟩ := hx
  exact ⟨-u, p, by push_cast; ring⟩

lemma D_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ s, f i ∈ D) :
    (∑ i ∈ s, f i) ∈ D :=
  Finset.sum_induction f (· ∈ D) (fun _ _ => D_add) D_zero h

lemma D_star {x : ℂ} (hx : x ∈ D) : star x = x := by
  obtain ⟨u, p, rfl⟩ := hx
  simp

/-- All entries of `M` lie in D. -/
def MatD {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) : Prop := ∀ i j, M i j ∈ D

lemma MatD_mul {l m n : ℕ} {A : Matrix (Fin l) (Fin m) ℂ} {B : Matrix (Fin m) (Fin n) ℂ}
    (hA : MatD A) (hB : MatD B) : MatD (A * B) := fun i k => by
  simp only [Matrix.mul_apply]
  exact D_sum _ _ (fun j _ => D_mul (hA i j) (hB j k))

lemma MatD_one {n : ℕ} : MatD (1 : Matrix (Fin n) (Fin n) ℂ) := fun i j => by
  by_cases h : i = j
  · subst h
    simpa using D_one
  · simpa [Matrix.one_apply_ne h] using D_zero

lemma MatD_list_prod {n : ℕ} (L : List (Matrix (Fin n) (Fin n) ℂ)) (h : ∀ G ∈ L, MatD G) :
    MatD L.prod := by
  induction L with
  | nil => rw [List.prod_nil]; exact MatD_one
  | cons G L ih =>
    rw [List.prod_cons]
    exact MatD_mul (h G List.mem_cons_self) (ih fun G' hG' => h G' (List.mem_cons_of_mem _ hG'))

lemma mulVec_D {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} {v : Fin n → ℂ} (hA : MatD A)
    (hv : ∀ i, v i ∈ D) : ∀ i, (A *ᵥ v) i ∈ D := fun i => by
  simp only [mulVec, dotProduct]
  exact D_sum _ _ (fun j _ => D_mul (hA i j) (hv j))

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

/-! ## Denominator exponents (Def 3.8) -/

/-- Def 3.8 (p. 6), for vectors and p = 2: `q` is a 2-denominator exponent of `v`. -/
def IsDenomExp {n : ℕ} (v : Fin n → ℂ) (q : ℕ) : Prop :=
  ∀ i, ∃ z : ℤ, (2 : ℂ) ^ q * v i = z

/-- Def 3.8 (p. 6), for vectors: the least 2-denominator exponent `lde₂(v)`. -/
noncomputable def lde {n : ℕ} (v : Fin n → ℂ) : ℕ := sInf {q | IsDenomExp v q}

lemma exists_denomExp {n : ℕ} {v : Fin n → ℂ} (hv : ∀ i, v i ∈ D) : ∃ q, IsDenomExp v q := by
  have hv' : ∀ i, ∃ (u : ℤ) (q : ℕ), (u : ℂ) / 2 ^ q = v i := hv
  choose u p hup using hv'
  refine ⟨Finset.univ.sup p, fun i => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d, Finset.univ.sup p = p i + d :=
    ⟨_, (Nat.add_sub_cancel' (Finset.le_sup (Finset.mem_univ i))).symm⟩
  refine ⟨u i * 2 ^ d, ?_⟩
  rw [hd, ← hup i, pow_add]
  push_cast
  field_simp

lemma lde_spec {n : ℕ} {v : Fin n → ℂ} (hv : ∀ i, v i ∈ D) : IsDenomExp v (lde v) := by
  obtain ⟨q, hq⟩ := exists_denomExp hv
  exact Nat.sInf_mem (s := {q | IsDenomExp v q}) ⟨q, hq⟩

lemma lde_le {n : ℕ} {v : Fin n → ℂ} {q : ℕ} (h : IsDenomExp v q) : lde v ≤ q :=
  Nat.sInf_le (s := {q | IsDenomExp v q}) h

lemma exists_int_repr {n : ℕ} {v : Fin n → ℂ} (hv : ∀ i, v i ∈ D) :
    ∃ u : Fin n → ℤ, ∀ i, (2 : ℂ) ^ lde v * v i = u i := by
  choose u hu using lde_spec hv
  exact ⟨u, hu⟩

lemma sum_sq_eq {n : ℕ} {v : Fin n → ℂ} (hv : ∀ i, v i ∈ D) (hunit : star v ⬝ᵥ v = 1)
    {q : ℕ} {u : Fin n → ℤ} (hu : ∀ i, (2 : ℂ) ^ q * v i = u i) : ∑ i, u i ^ 2 = 4 ^ q := by
  have hs : ∀ i, star (v i) = v i := fun i => D_star (hv i)
  have h1 : ∑ i, v i * v i = 1 := by
    rw [← hunit]
    simp only [dotProduct, Pi.star_apply, hs]
  have h2 : ((∑ i, u i ^ 2 : ℤ) : ℂ) = ((4 ^ q : ℤ) : ℂ) := by
    push_cast
    calc ∑ i, (u i : ℂ) ^ 2 = ∑ i, ((2 : ℂ) ^ q * v i) ^ 2 := by simp only [hu]
      _ = (2 ^ q) ^ 2 * ∑ i, v i * v i := by
        rw [Finset.mul_sum]
        congr 1
        funext i
        ring
      _ = 4 ^ q := by
        rw [h1, mul_one, ← pow_mul, mul_comm q 2, pow_mul]
        norm_num
  exact_mod_cast h2

lemma sq_emod_four (z : ℤ) : z ^ 2 % 4 = if Odd z then 1 else 0 := by
  split_ifs with h
  · exact Int.sq_emod_four_eq_one_of_odd h
  · obtain ⟨k, rfl⟩ := Int.not_odd_iff_even.1 h
    have : (k + k) ^ 2 = 4 * (k * k) := by ring
    rw [this, Int.mul_emod_right]

lemma sum_sq_emod_four {n : ℕ} (u : Fin n → ℤ) :
    (∑ i, u i ^ 2) % 4 = ((Finset.univ.filter (fun i => Odd (u i))).card : ℤ) % 4 := by
  rw [Finset.sum_int_mod, Finset.sum_congr rfl (fun i _ => sq_emod_four (u i)),
    Finset.sum_boole]

lemma odd_count_mod_four {n : ℕ} {v : Fin n → ℂ} (hv : ∀ i, v i ∈ D)
    (hunit : star v ⬝ᵥ v = 1) (hpos : 0 < lde v) {u : Fin n → ℤ}
    (hu : ∀ i, (2 : ℂ) ^ lde v * v i = u i) :
    ((Finset.univ.filter (fun i => Odd (u i))).card : ℤ) % 4 = 0 := by
  rw [← sum_sq_emod_four, sum_sq_eq hv hunit hu]
  obtain ⟨q, hq⟩ : ∃ q, lde v = q + 1 := ⟨lde v - 1, by omega⟩
  rw [hq, pow_succ, Int.mul_emod_left]

lemma int_unit_vec {n : ℕ} (u : Fin n → ℤ) (h : ∑ i, u i ^ 2 = 1) :
    ∃ j' : Fin n, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ u = Pi.single j' s := by
  obtain ⟨j', hj'⟩ : ∃ j', u j' ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    simp [hcon] at h
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => u i ^ 2) (Finset.mem_univ j')
  have hnn : 0 ≤ ∑ i ∈ Finset.univ.erase j', u i ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hpos : 1 ≤ u j' ^ 2 := by
    rcases lt_or_gt_of_ne hj' with hl | hl
    · have : u j' ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ u j' := by omega
      nlinarith
  have hsq1 : u j' ^ 2 = 1 := by linarith
  have hrest : ∑ i ∈ Finset.univ.erase j', u i ^ 2 = 0 := by linarith
  have hzero : ∀ i, i ≠ j' → u i = 0 := fun i hi => by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (u i))).1 hrest i
      (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩)
    exact (pow_eq_zero_iff two_ne_zero).1 this
  refine ⟨j', u j', ?_, ?_⟩
  · exact Int.eq_one_or_neg_one_of_mul_eq_one (show u j' * u j' = 1 by rw [← sq]; exact hsq1)
  · funext i
    by_cases hi : i = j'
    · subst hi
      simp
    · rw [hzero i hi, Pi.single_eq_of_ne hi]

/-- Reduction of `±e_{j'}` to `e_j` (the base case in the proofs of Lemmas 5.1 and 5.4). -/
lemma base_case {n : ℕ} (j : Fin n) (v : Fin n → ℂ) (hD : ∀ i, v i ∈ D)
    (hunit : star v ⬝ᵥ v = 1) (h0 : lde v = 0) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ), (∀ G ∈ Gs, G ∈ generatorsDyadicRing n) ∧
      Gs.prod *ᵥ v = Pi.single j 1 := by
  obtain ⟨u, hu⟩ := exists_int_repr hD
  have hsq := sum_sq_eq hD hunit hu
  rw [h0] at hsq hu
  obtain ⟨j', s, hs, hu'⟩ := int_unit_vec u (by simpa using hsq)
  have hv : v = Pi.single j' (s : ℂ) := by
    funext i
    have h := hu i
    rw [pow_zero, one_mul] at h
    rw [h, hu']
    by_cases hi : i = j'
    · subst hi
      simp
    · simp [Pi.single_eq_of_ne hi]
  have hneg : multiLevel negOne (pt j') *ᵥ Pi.single j' (-1 : ℂ) = Pi.single j' 1 := by
    rw [negOne_at_mulVec]
    funext i
    by_cases hi : i = j'
    · subst hi
      simp
    · simp [Function.update_of_ne hi, Pi.single_eq_of_ne hi]
  by_cases hjj : j' = j
  · subst hjj
    rcases hs with rfl | rfl
    · refine ⟨[], by simp, ?_⟩
      rw [List.prod_nil, one_mulVec, hv]
      simp
    · refine ⟨[multiLevel negOne (pt j')], ?_, ?_⟩
      · intro G hG
        rw [List.mem_singleton.1 hG]
        exact Or.inl (Or.inl ⟨pt j', rfl⟩)
      · rw [List.prod_singleton, hv]
        push_cast
        exact hneg
  · have hX : multiLevel X (pair j j' (Ne.symm hjj)) *ᵥ Pi.single j' (1 : ℂ) =
        Pi.single j 1 := by
      funext i
      by_cases hi : i = j
      · subst hi
        rw [X_pair_fst]
        simp
      · by_cases hi' : i = j'
        · subst hi'
          rw [X_pair_snd]
          simp [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne (Ne.symm hjj)]
        · rw [X_pair_other _ _ _ _ hi hi']
          simp [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi']
    have hXgen : multiLevel X (pair j j' (Ne.symm hjj)) ∈ generatorsDyadicRing n :=
      Or.inl (Or.inr ⟨_, rfl⟩)
    rcases hs with rfl | rfl
    · refine ⟨[multiLevel X (pair j j' (Ne.symm hjj))], ?_, ?_⟩
      · intro G hG
        rw [List.mem_singleton.1 hG]
        exact hXgen
      · rw [List.prod_singleton, hv]
        push_cast
        exact hX
    · refine ⟨[multiLevel X (pair j j' (Ne.symm hjj)), multiLevel negOne (pt j')], ?_, ?_⟩
      · intro G hG
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
        rcases hG with rfl | rfl
        · exact hXgen
        · exact Or.inl (Or.inl ⟨pt j', rfl⟩)
      · rw [List.prod_cons, List.prod_singleton, ← mulVec_mulVec, hv]
        push_cast
        rw [hneg, hX]

/-! ## Lemma 5.1 -/

/-- Lemma 5.1 (p. 9). -/
theorem lemma_5_1 {n : ℕ} (hn : n < 4) (j : Fin n) (v : Fin n → ℂ) (hD : ∀ i, v i ∈ D)
    (hunit : star v ⬝ᵥ v = 1) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ), (∀ G ∈ Gs, G ∈ generatorsDyadicRing n) ∧
      Gs.prod *ᵥ v = Pi.single j 1 := by
  apply base_case j v hD hunit
  by_contra hne
  obtain ⟨u, hu⟩ := exists_int_repr hD
  have hcount := odd_count_mod_four hD hunit (Nat.pos_of_ne_zero hne) hu
  have hle : (Finset.univ.filter (fun i => Odd (u i))).card ≤ n :=
    (Finset.card_filter_le _ _).trans (by simp)
  have hzero : (Finset.univ.filter (fun i => Odd (u i))).card = 0 := by omega
  have heven : ∀ i, Even (u i) := fun i => by
    by_contra hi
    have : i ∈ Finset.univ.filter (fun i => Odd (u i)) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Int.not_even_iff_odd.1 hi⟩
    rw [Finset.card_eq_zero.1 hzero] at this
    simp at this
  obtain ⟨q, hq⟩ : ∃ q, lde v = q + 1 := ⟨lde v - 1, by omega⟩
  have hden : IsDenomExp v q := fun i => by
    obtain ⟨t, ht⟩ := heven i
    refine ⟨t, ?_⟩
    have h := hu i
    rw [hq, ht] at h
    push_cast at h
    linear_combination (1 / 2 : ℂ) * h
  have := lde_le hden
  omega

/-! ## Lemma 5.2 -/

/-- Lemma 5.2 (p. 10). -/
theorem lemma_5_2 (u : Fin 4 → ℤ) (hu : ∀ i, u i ^ 2 ≡ 1 [ZMOD 4]) :
    ∃ m : Fin 4 → ℕ, ∃ u' : Fin 4 → ℤ, (∀ i, u' i ≡ 0 [ZMOD 2]) ∧
      (HH * multiLevel negOne (pt 0) ^ m 0 * multiLevel negOne (pt 1) ^ m 1 *
        multiLevel negOne (pt 2) ^ m 2 * multiLevel negOne (pt 3) ^ m 3) *ᵥ
          (fun i => (u i : ℂ)) = fun i => (u' i : ℂ) := by
  have hmod : ∀ i, u i % 4 = 1 ∨ u i % 4 = 3 := fun i => by
    have h := hu i
    unfold Int.ModEq at h
    have h1 : u i ^ 2 % 4 = (u i % 4) ^ 2 % 4 := by rw [pow_two, pow_two, Int.mul_emod]
    have h2 := Int.emod_nonneg (u i) (by norm_num : (4 : ℤ) ≠ 0)
    have h3 := Int.emod_lt_of_pos (u i) (by norm_num : (0 : ℤ) < 4)
    generalize u i % 4 = r at *
    interval_cases r <;> simp_all
  obtain ⟨m, hm⟩ : ∃ m : Fin 4 → ℕ, ∀ i, ((-1) ^ m i * u i) % 4 = 1 := by
    refine ⟨fun i => if u i % 4 = 1 then 0 else 1, fun i => ?_⟩
    rcases hmod i with h | h
    · simp [h]
    · simp only [h]
      norm_num
      omega
  have hk : ∀ i, (-1) ^ m i * u i = 4 * ((-1) ^ m i * u i / 4) + 1 := fun i => by
    have := Int.emod_add_mul_ediv ((-1) ^ m i * u i) 4
    rw [hm i] at this
    linarith
  set k : Fin 4 → ℤ := fun i => (-1) ^ m i * u i / 4 with hkdef
  have hC : ∀ i, (-1 : ℂ) ^ m i * (u i : ℂ) = 4 * (k i : ℂ) + 1 := fun i => by
    have := hk i
    exact_mod_cast this
  refine ⟨m, ![2 * (k 0 + k 1 + k 2 + k 3 + 1), 2 * (k 0 - k 1 + k 2 - k 3),
    2 * (k 0 + k 1 - k 2 - k 3), 2 * (k 0 - k 1 - k 2 + k 3)], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [Int.ModEq]
  · simp only [← mulVec_mulVec, negOne_at_pow_mulVec]
    rw [HH_eq]
    funext i
    have h0 := hC 0
    have h1 := hC 1
    have h2 := hC 2
    have h3 := hC 3
    fin_cases i <;>
      simp [mulVec, dotProduct, Fin.sum_univ_four, Function.update] <;>
      [linear_combination (1 / 2 : ℂ) * (h0 + h1 + h2 + h3);
       linear_combination (1 / 2 : ℂ) * (h0 - h1 + h2 - h3);
       linear_combination (1 / 2 : ℂ) * (h0 + h1 - h2 - h3);
       linear_combination (1 / 2 : ℂ) * (h0 - h1 - h2 + h3)]

/-! ## Lemma 5.3 -/

/-- The matrix `(H ⊗ H)(−1)^{m₁}_[1](−1)^{m₂}_[2](−1)^{m₃}_[3](−1)^{m₄}_[4]` of Lemma 5.2. -/
noncomputable def gadget (m : Fin 4 → ℕ) : Matrix (Fin 4) (Fin 4) ℂ :=
  HH * multiLevel negOne (pt 0) ^ m 0 * multiLevel negOne (pt 1) ^ m 1 *
    multiLevel negOne (pt 2) ^ m 2 * multiLevel negOne (pt 3) ^ m 3

lemma gadget_lift {n : ℕ} (m : Fin 4 → ℕ) (a : Fin 4 ↪ Fin n) :
    ∃ L : List (Matrix (Fin n) (Fin n) ℂ), (∀ G ∈ L, G ∈ generatorsDyadicRing n) ∧
      L.prod = multiLevel (gadget m) a := by
  refine ⟨[multiLevel HH a] ++ List.replicate (m 0) (multiLevel negOne (pt (a 0))) ++
    List.replicate (m 1) (multiLevel negOne (pt (a 1))) ++
    List.replicate (m 2) (multiLevel negOne (pt (a 2))) ++
    List.replicate (m 3) (multiLevel negOne (pt (a 3))), ?_, ?_⟩
  · intro G hG
    simp only [List.mem_append, List.mem_singleton] at hG
    rcases hG with ((((rfl | h) | h) | h) | h)
    · exact Or.inr ⟨a, rfl⟩
    all_goals
      rw [List.eq_of_mem_replicate h]
      exact Or.inl (Or.inl ⟨_, rfl⟩)
  · have hpt : ∀ i, (pt i).trans a = pt (a i) := fun i =>
      Function.Embedding.ext fun _ => rfl
    have hN : ∀ i (e : ℕ), multiLevel (multiLevel negOne (pt i) ^ e) a =
        multiLevel negOne (pt (a i)) ^ e := fun i e => by
      rw [mL_pow, mL_comp, hpt]
    simp only [gadget, ← mL_mul, hN, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
      List.prod_replicate]

lemma group_reduce {n : ℕ} (k : ℕ) : ∀ u : Fin n → ℤ,
    (Finset.univ.filter (fun i => Odd (u i))).card = 4 * k →
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ), (∀ G ∈ Gs, G ∈ generatorsDyadicRing n) ∧
      ∃ w : Fin n → ℤ, (∀ i, Even (w i)) ∧
        Gs.prod *ᵥ (fun i => (u i : ℂ)) = fun i => (w i : ℂ) := by
  induction k with
  | zero =>
    intro u hu
    have h0 : Finset.univ.filter (fun i => Odd (u i)) = ∅ := Finset.card_eq_zero.1 (by omega)
    refine ⟨[], by simp, u, fun i => ?_, by simp⟩
    by_contra hne
    have : i ∈ Finset.univ.filter (fun i => Odd (u i)) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Int.not_even_iff_odd.1 hne⟩
    rw [h0] at this
    simp at this
  | succ k ih =>
    intro u hu
    obtain ⟨t, htS, ht⟩ := Finset.exists_subset_card_eq
      (show 4 ≤ (Finset.univ.filter (fun i => Odd (u i))).card by omega)
    let a : Fin 4 ↪ Fin n := (t.orderEmbOfFin ht).toEmbedding
    have ha_mem : ∀ i, a i ∈ t := fun i => t.orderEmbOfFin_mem ht i
    have ha_range : Set.range a = t := t.range_orderEmbOfFin ht
    have hodd : ∀ i, Odd (u (a i)) := fun i => (Finset.mem_filter.1 (htS (ha_mem i))).2
    obtain ⟨m, u', heven, hgad⟩ := lemma_5_2 (u ∘ a) (fun i => by
      unfold Int.ModEq
      rw [Function.comp_apply, Int.sq_emod_four_eq_one_of_odd (hodd i)]
      rfl)
    have heven' : ∀ i, Even (u' i) := fun i =>
      Int.even_iff.2 (by simpa [Int.ModEq] using heven i)
    obtain ⟨L, hLgen, hL⟩ := gadget_lift m a
    let u'' : Fin n → ℤ := fun j =>
      if h : j ∈ Set.range a then u' (a.invOfMemRange ⟨j, h⟩) else u j
    have hstep : L.prod *ᵥ (fun i => (u i : ℂ)) = fun j => (u'' j : ℂ) := by
      rw [hL]
      funext j
      by_cases hj : j ∈ Set.range a
      · obtain ⟨i, rfl⟩ := hj
        rw [mL_mulVec_emb]
        have := congrFun hgad i
        simp only [u'', dite_eq_left_of_eq_true (eq_true (Set.mem_range_self i)),
          Function.Embedding.right_inv_of_invOfMemRange]
        exact this
      · rw [mL_mulVec_of_not_mem _ _ _ hj]
        simp only [u'', dite_eq_right_of_eq_false (eq_false hj)]
    have hodd'' : ∀ j, Odd (u'' j) ↔ j ∈ Finset.univ.filter (fun i => Odd (u i)) \ t := by
      intro j
      by_cases hj : j ∈ Set.range a
      · obtain ⟨i, rfl⟩ := hj
        simp only [u'', dite_eq_left_of_eq_true (eq_true (Set.mem_range_self i)),
          Function.Embedding.right_inv_of_invOfMemRange]
        simp only [Finset.mem_sdiff, ha_mem i, not_true, and_false, iff_false]
        exact Int.not_odd_iff_even.2 (heven' i)
      · simp only [u'', dite_eq_right_of_eq_false (eq_false hj)]
        have : j ∉ t := fun h => hj (by rw [ha_range]; exact h)
        simp [this]
    have hcard : (Finset.univ.filter (fun i => Odd (u'' i))).card = 4 * k := by
      have hset : Finset.univ.filter (fun i => Odd (u'' i)) =
          Finset.univ.filter (fun i => Odd (u i)) \ t := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hodd'' j
      rw [hset, Finset.card_sdiff, Finset.inter_eq_left.2 htS, hu, ht]
      omega
    obtain ⟨Gs, hGs, w, hw, hGsw⟩ := ih u'' hcard
    refine ⟨Gs ++ L, ?_, w, hw, ?_⟩
    · intro G hG
      rcases List.mem_append.1 hG with h | h
      · exact hGs G h
      · exact hLgen G h
    · rw [List.prod_append, ← mulVec_mulVec, hstep, hGsw]

/-- Lemma 5.3 (p. 10). -/
theorem lemma_5_3 {n : ℕ} (_hn : 4 ≤ n) (v : Fin n → ℂ) (hD : ∀ i, v i ∈ D)
    (hunit : star v ⬝ᵥ v = 1) (hlde : 0 < lde v) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ), (∀ G ∈ Gs, G ∈ generatorsDyadicRing n) ∧
      ∃ v' : Fin n → ℂ, Gs.prod *ᵥ v = v' ∧ lde v' < lde v := by
  obtain ⟨u, hu⟩ := exists_int_repr hD
  have hcount := odd_count_mod_four hD hunit hlde hu
  obtain ⟨k, hk⟩ : ∃ k, (Finset.univ.filter (fun i => Odd (u i))).card = 4 * k :=
    ⟨(Finset.univ.filter (fun i => Odd (u i))).card / 4, by omega⟩
  obtain ⟨Gs, hGs, w, hw, hGsw⟩ := group_reduce k u hk
  refine ⟨Gs, hGs, Gs.prod *ᵥ v, rfl, ?_⟩
  have hU : (2 : ℂ) ^ lde v • v = fun i => (u i : ℂ) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    exact hu i
  have hW : (2 : ℂ) ^ lde v • (Gs.prod *ᵥ v) = fun i => (w i : ℂ) := by
    rw [← mulVec_smul, hU, hGsw]
  obtain ⟨q, hq⟩ : ∃ q, lde v = q + 1 := ⟨lde v - 1, by omega⟩
  have hden : IsDenomExp (Gs.prod *ᵥ v) q := fun i => by
    obtain ⟨t, ht⟩ := hw i
    refine ⟨t, ?_⟩
    have h := congrFun hW i
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [hq, ht] at h
    push_cast at h
    linear_combination (1 / 2 : ℂ) * h
  have := lde_le hden
  omega

/-! ## Lemma 5.4 -/

/-- Lemma 5.4 (p. 10). -/
theorem lemma_5_4 {n : ℕ} (j : Fin n) (v : Fin n → ℂ) (hD : ∀ i, v i ∈ D)
    (hunit : star v ⬝ᵥ v = 1) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ), (∀ G ∈ Gs, G ∈ generatorsDyadicRing n) ∧
      Gs.prod *ᵥ v = Pi.single j 1 := by
  by_cases hn : n < 4
  · exact lemma_5_1 hn j v hD hunit
  replace hn : 4 ≤ n := Nat.not_lt.1 hn
  suffices H : ∀ q, ∀ v : Fin n → ℂ, (∀ i, v i ∈ D) → star v ⬝ᵥ v = 1 → lde v = q →
      ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ), (∀ G ∈ Gs, G ∈ generatorsDyadicRing n) ∧
        Gs.prod *ᵥ v = Pi.single j 1 from H _ v hD hunit rfl
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro v hD hunit hq
    rcases Nat.eq_zero_or_pos q with h0 | hpos
    · exact base_case j v hD hunit (hq.trans h0)
    · obtain ⟨Gs, hGs, v', hv', hlt⟩ := lemma_5_3 hn v hD hunit (hq ▸ hpos)
      have hD' : ∀ i, v' i ∈ D := by
        rw [← hv']
        exact mulVec_D (list_prod_D hGs) hD
      have hunit' : star v' ⬝ᵥ v' = 1 := by
        rw [← hv', unit_preserved (list_prod_unitary hGs), hunit]
      obtain ⟨Gs', hGs', hfin⟩ := ih (lde v') (by omega) v' hD' hunit' rfl
      refine ⟨Gs' ++ Gs, ?_, ?_⟩
      · intro G hG
        rcases List.mem_append.1 hG with h | h
        · exact hGs' G h
        · exact hGs G h
      · rw [List.prod_append, ← mulVec_mulVec, hv', hfin]

end Sol

/-! ## Theorem 5.5 -/

open Sol in
/-- Theorem 5.5 (p. 10). -/
theorem thm_5_5 (n : ℕ) (V : Matrix (Fin n) (Fin n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) (hD : ∀ i j, V i j ∈ D) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ),
      (∀ G ∈ Gs, G ∈ generatorsDyadicRing n) ∧ Gs.prod * V = 1 := by
  induction n with
  | zero => exact ⟨[], by simp, by ext i; exact i.elim0⟩
  | succ n ih =>
    have hcol : star (fun i => V i 0) ⬝ᵥ (fun i => V i 0) = 1 := by
      have := congrFun (congrFun ((mem_unitaryGroup_iff').1 hV) 0) 0
      simpa [star_eq_conjTranspose, Matrix.mul_apply, dotProduct] using this
    obtain ⟨Gs₁, hGs₁, hcol₁⟩ := lemma_5_4 0 (fun i => V i 0) (fun i => hD i 0) hcol
    obtain ⟨W, hW⟩ : ∃ W, W = Gs₁.prod * V := ⟨_, rfl⟩
    have hWU : W ∈ unitaryGroup (Fin (n + 1)) ℂ := by
      rw [hW]
      exact Submonoid.mul_mem _ (list_prod_unitary hGs₁) hV
    have hWD : MatD W := by
      rw [hW]
      exact MatD_mul (list_prod_D hGs₁) hD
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
    refine ⟨Gs'.map (fun G => multiLevel G (Fin.succEmb n)) ++ Gs₁, ?_, ?_⟩
    · intro G hG
      rcases List.mem_append.1 hG with h | h
      · obtain ⟨G', hG', rfl⟩ := List.mem_map.1 h
        exact gen_lift (hGs' G' hG') _
      · exact hGs₁ G h
    · rw [List.prod_append, mul_assoc, ← hW, hblock, ← mL_list_prod, mL_mul, hfin, mL_one]

#print axioms thm_5_5
