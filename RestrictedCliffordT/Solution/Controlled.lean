import RestrictedCliffordT.Solution.Prop41

/-!
# Controlled gates on basis states (machine-checked)

The entries of CⁿW in terms of bit strings, CᵏX as a map on bit strings (`stepX`), basis vectors
of bit strings (`bvec`), clean ancillas from basis states, and unitarity of CⁿW.
-/

open Matrix

namespace Sol

/-! ## Values of bit strings -/

lemma bits_symm_val {w : ℕ} (x : Fin w → Fin 2) :
    ((bits.symm x : Fin (2 ^ w)) : ℕ) = ∑ t : Fin w, (x t : ℕ) * 2 ^ (w - ((t : ℕ) + 1)) := by
  have h1 : ((bits.symm x : Fin (2 ^ w)) : ℕ) =
      ∑ i : Fin w, (x (Fin.rev i) : ℕ) * 2 ^ (i : ℕ) := by
    simp [bits]
  rw [h1]
  refine Fintype.sum_equiv Fin.revPerm _ _ (fun i => ?_)
  have := i.isLt
  rw [Fin.revPerm_apply, Fin.val_rev]
  congr 2
  omega

lemma bits_symm_ones_val (w : ℕ) :
    ((bits.symm (fun _ : Fin w => (1 : Fin 2)) : Fin (2 ^ w)) : ℕ) = 2 ^ w - 1 := by
  rw [bits_symm_val]
  have h1 : ((1 : Fin 2) : ℕ) = 1 := rfl
  simp only [h1, one_mul]
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, Nat.add_sub_add_right, ih, Nat.sub_zero]
    rw [pow_succ]
    have := Nat.one_le_two_pow (n := w)
    omega

lemma bits_symm_val_eq_ones_iff {w : ℕ} (u : Fin w → Fin 2) :
    ((bits.symm u : Fin (2 ^ w)) : ℕ) = 2 ^ w - 1 ↔ ∀ t, u t = 1 := by
  constructor
  · intro h
    have : u = fun _ => 1 := by
      apply bits.symm.injective
      apply Fin.ext
      rw [h, bits_symm_ones_val]
    exact fun t => congrFun this t
  · intro h
    have : u = fun _ => 1 := funext h
    rw [this, bits_symm_ones_val]

lemma bits_symm_val_append {n m : ℕ} (x : Fin (n + m) → Fin 2) :
    ((bits.symm x : Fin (2 ^ (n + m))) : ℕ) =
      ((bits.symm (x ∘ Fin.castAdd m) : Fin (2 ^ n)) : ℕ) * 2 ^ m +
        ((bits.symm (x ∘ Fin.natAdd n) : Fin (2 ^ m)) : ℕ) := by
  rw [bits_symm_val, bits_symm_val, bits_symm_val, Fin.sum_univ_add, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl (fun t _ => ?_)
    simp only [Function.comp_apply, Fin.val_castAdd]
    rw [mul_assoc, ← pow_add]
    have := t.isLt
    congr 2
    omega
  · refine Finset.sum_congr rfl (fun t _ => ?_)
    simp only [Function.comp_apply, Fin.val_natAdd]
    congr 2
    omega

lemma arith_ctrl {a b P N : ℕ} (hb : b < P) (ha : a ≤ N) : N * P ≤ a * P + b ↔ a = N := by
  constructor
  · intro h
    by_contra hne
    have h1 : a + 1 ≤ N := by omega
    have h2 := Nat.mul_le_mul_right P h1
    rw [Nat.add_mul, one_mul] at h2
    linarith
  · rintro rfl
    omega

/-- The block of `ctrl n W` where W acts: the indices whose first n bits are all 1. -/
lemma ctrl_cond {n m : ℕ} (x : Fin (n + m) → Fin 2) :
    2 ^ (n + m) - 2 ^ m ≤ ((bits.symm x : Fin (2 ^ (n + m))) : ℕ) ↔
      ∀ t, x (Fin.castAdd m t) = 1 := by
  have hc : 2 ^ (n + m) - 2 ^ m = (2 ^ n - 1) * 2 ^ m := by
    rw [Nat.sub_mul, one_mul, pow_add]
  have ha : ((bits.symm (x ∘ Fin.castAdd m) : Fin (2 ^ n)) : ℕ) ≤ 2 ^ n - 1 := by
    have := Fin.isLt (bits.symm (x ∘ Fin.castAdd m) : Fin (2 ^ n))
    omega
  rw [hc, bits_symm_val_append, arith_ctrl (Fin.isLt _) ha, bits_symm_val_eq_ones_iff]
  rfl

lemma ctrl_sub {n m : ℕ} (x : Fin (n + m) → Fin 2) (hx : ∀ t, x (Fin.castAdd m t) = 1) :
    ((bits.symm x : Fin (2 ^ (n + m))) : ℕ) - (2 ^ (n + m) - 2 ^ m) =
      ((bits.symm (x ∘ Fin.natAdd n) : Fin (2 ^ m)) : ℕ) := by
  have hc : 2 ^ (n + m) - 2 ^ m = (2 ^ n - 1) * 2 ^ m := by
    rw [Nat.sub_mul, one_mul, pow_add]
  have ha : ((bits.symm (x ∘ Fin.castAdd m) : Fin (2 ^ n)) : ℕ) = 2 ^ n - 1 :=
    (bits_symm_val_eq_ones_iff _).2 hx
  rw [hc, bits_symm_val_append, ha, Nat.add_sub_cancel_left]

/-! ## Entries of the direct sum and of CⁿW -/

lemma directSum_apply {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℂ) (B : Matrix (Fin b) (Fin b) ℂ)
    (i j : Fin (a + b)) :
    directSum A B i j =
      if hi : (i : ℕ) < a then
        (if hj : (j : ℕ) < a then A ⟨i, hi⟩ ⟨j, hj⟩ else 0)
      else
        (if hj : (j : ℕ) < a then 0 else B ⟨i - a, by omega⟩ ⟨j - a, by omega⟩) := by
  have hl : ∀ (k : Fin (a + b)) (hk : (k : ℕ) < a),
      finSumFinEquiv.symm k = Sum.inl ⟨k, hk⟩ := fun k hk => by
    exact (Equiv.symm_apply_eq _).2 (Fin.ext (by simp))
  have hr : ∀ (k : Fin (a + b)) (hk : ¬ (k : ℕ) < a),
      finSumFinEquiv.symm k = Sum.inr ⟨k - a, by omega⟩ := fun k hk => by
    exact (Equiv.symm_apply_eq _).2 (Fin.ext (by simp; omega))
  simp only [directSum, reindex_apply, submatrix_apply]
  split_ifs with hi hj hj
  · rw [hl i hi, hl j hj, fromBlocks_apply₁₁]
  · rw [hl i hi, hr j hj, fromBlocks_apply₁₂]
    rfl
  · rw [hr i hi, hl j hj, fromBlocks_apply₂₁]
    rfl
  · rw [hr i hi, hr j hj, fromBlocks_apply₂₂]

/-- CⁿW in terms of bit strings: W on the last m bits when the first n bits of both are all 1,
the identity otherwise. -/
lemma bv_ctrl {n m : ℕ} (W : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
    (x y : Fin (n + m) → Fin 2) :
    bv (ctrl n W) x y =
      if (∀ t, x (Fin.castAdd m t) = 1) ∧ (∀ t, y (Fin.castAdd m t) = 1) then
        W (bits.symm (x ∘ Fin.natAdd n)) (bits.symm (y ∘ Fin.natAdd n))
      else if x = y then 1 else 0 := by
  have hx := ctrl_cond (n := n) x
  have hy := ctrl_cond (n := n) y
  simp only [bv, ctrl, reindex_apply, submatrix_apply, finCongr_symm, directSum_apply,
    finCongr_apply, Fin.val_cast]
  by_cases hX : ∀ t, x (Fin.castAdd m t) = 1 <;> by_cases hY : ∀ t, y (Fin.castAdd m t) = 1
  · rw [dite_eq_right (not_lt.2 (hx.2 hX)), dite_eq_right (not_lt.2 (hy.2 hY)),
      ite_eq_left ⟨hX, hY⟩]
    congr 1 <;> apply Fin.ext <;> simp [ctrl_sub _ hX, ctrl_sub _ hY]
  · have hne : x ≠ y := fun h => hY (h ▸ hX)
    rw [dite_eq_right (not_lt.2 (hx.2 hX)), dite_eq_left (not_le.1 (fun h => hY (hy.1 h))),
      ite_eq_right (fun h => hY h.2), ite_eq_right hne]
  · have hne : x ≠ y := fun h => hX (h ▸ hY)
    rw [dite_eq_left (not_le.1 (fun h => hX (hx.1 h))), dite_eq_right (not_lt.2 (hy.2 hY)),
      ite_eq_right (fun h => hX h.1), ite_eq_right hne]
  · rw [dite_eq_left (not_le.1 (fun h => hX (hx.1 h))),
      dite_eq_left (not_le.1 (fun h => hY (hy.1 h))), ite_eq_right (fun h => hX h.1)]
    refine Matrix.one_apply.trans ?_
    simp only [Fin.mk.injEq, Fin.val_cast, Fin.val_inj, bits.symm.injective.eq_iff]

lemma X_apply (i j : Fin 2) : X i j = if i = j then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> simp [X]

/-- The fully controlled X gate on k + 1 wires as a map on bit strings. -/
def flipCtrl {k : ℕ} (v : Fin (k + 1) → Fin 2) : Fin (k + 1) → Fin 2 :=
  if ∀ t : Fin k, v (Fin.castSucc t) = 1 then Function.update v (Fin.last k) (v (Fin.last k) + 1)
  else v

lemma fin2_ne (a b : Fin 2) : a ≠ b ↔ a = b + 1 := by
  revert a b; decide

lemma bv_ctrlX (k : ℕ) (u v : Fin (k + 1) → Fin 2) :
    bv (ctrl k (m := 1) X) u v = if u = flipCtrl v then 1 else 0 := by
  rw [bv_ctrl, X_apply]
  simp only [bits.symm.injective.eq_iff]
  have hl : Fin.natAdd k (0 : Fin 1) = Fin.last k := Fin.ext (by simp)
  have hcomp : ∀ p q : Fin (k + 1) → Fin 2,
      (p ∘ Fin.natAdd k = q ∘ Fin.natAdd k) ↔ p (Fin.last k) = q (Fin.last k) := by
    intro p q
    constructor
    · intro h
      have := congrFun h 0
      simpa [hl] using this
    · intro h
      funext s
      fin_cases s
      simpa [hl] using h
  change (if (∀ t : Fin k, u (Fin.castSucc t) = 1) ∧ (∀ t : Fin k, v (Fin.castSucc t) = 1)
    then _ else _) = _
  unfold flipCtrl
  by_cases hv : ∀ t : Fin k, v (Fin.castSucc t) = 1
  · by_cases hu : ∀ t : Fin k, u (Fin.castSucc t) = 1
    · rw [ite_eq_left ⟨hu, hv⟩, ite_eq_left hv]
      simp only [hcomp]
      have key : u = Function.update v (Fin.last k) (v (Fin.last k) + 1) ↔
          u (Fin.last k) ≠ v (Fin.last k) := by
        constructor
        · rintro rfl
          simp only [Function.update_self]
          exact (fin2_ne _ _).2 rfl
        · intro h
          funext i
          induction i using Fin.lastCases with
          | last => simpa using (fin2_ne _ _).1 h
          | cast j =>
            rw [Function.update_of_ne (Fin.castSucc_ne_last j), hu j, hv j]
      by_cases h : u (Fin.last k) = v (Fin.last k)
      · rw [ite_eq_left h, ite_eq_right (fun h' => (key.1 h') h)]
      · rw [ite_eq_right h, ite_eq_left (key.2 h)]
    · rw [ite_eq_right (fun h => hu h.1), ite_eq_left hv]
      have h1 : u ≠ v := fun h => hu (h ▸ hv)
      have h2 : u ≠ Function.update v (Fin.last k) (v (Fin.last k) + 1) := fun h => hu (by
        intro t
        rw [h, Function.update_of_ne (Fin.castSucc_ne_last t)]
        exact hv t)
      rw [ite_eq_right h1, ite_eq_right h2]
  · rw [ite_eq_right (fun h => hv h.2), ite_eq_right hv]

lemma CCX_eq_ctrl : CCX = ctrl 2 (m := 1) X := by
  ext i j
  rfl

/-! ## Basis vectors -/

/-- The basis vector of a bit string. -/
noncomputable abbrev bvec {w : ℕ} (x : Fin w → Fin 2) : Fin (2 ^ w) → ℂ :=
  Pi.single (bits.symm x) 1

lemma mulVec_bvec {w : ℕ} {M : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ} {y y' : Fin w → Fin 2}
    {c : ℂ} (h : ∀ x, bv M x y = if x = y' then c else 0) : M *ᵥ bvec y = c • bvec y' := by
  funext i
  obtain ⟨x, rfl⟩ := bits.symm.surjective i
  have hx := h x
  simp only [bv] at hx
  simp only [bvec, mulVec_single_one, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    bits.symm.injective.eq_iff]
  split_ifs with h' <;> (change M (bits.symm x) (bits.symm y) = _; rw [hx]; simp [h'])

/-- A placed gate that maps each basis string v to c v times the basis string π v. -/
lemma placed_mulVec_bvec {k w : ℕ} (g : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)
    (a : Fin k ↪ Fin w) (π : (Fin k → Fin 2) → (Fin k → Fin 2)) (c : (Fin k → Fin 2) → ℂ)
    (hg : ∀ u v, bv g u v = if u = π v then c v else 0) (y : Fin w → Fin 2) :
    placed g a *ᵥ bvec y = c (y ∘ a) • bvec (merge a (π (y ∘ a)) y) := by
  apply mulVec_bvec
  intro x
  by_cases hxy : AgreeOff a x y
  · rw [bv_placed_of_agree g a hxy, hg]
    have key : x ∘ a = π (y ∘ a) ↔ x = merge a (π (y ∘ a)) y := by
      constructor
      · intro h
        rw [eq_merge_of_agree hxy.symm, h]
      · rintro rfl
        exact merge_comp a _ y
    by_cases h : x ∘ a = π (y ∘ a)
    · rw [ite_eq_left h, ite_eq_left (key.1 h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (key.2 h'))]
  · rw [bv_placed_of_not_agree g a hxy, ite_eq_right]
    rintro rfl
    exact hxy (agree_merge a _ y).symm

lemma merge_self {k w : ℕ} (a : Fin k ↪ Fin w) (y : Fin w → Fin 2) : merge a (y ∘ a) y = y :=
  (eq_merge_of_agree (AgreeOff.refl a y)).symm

/-- CᵏX placed on the wires a, as a map on bit strings. -/
noncomputable def stepX {k w : ℕ} (a : Fin (k + 1) ↪ Fin w) (y : Fin w → Fin 2) :
    Fin w → Fin 2 :=
  if ∀ t : Fin k, y (a (Fin.castSucc t)) = 1 then
    Function.update y (a (Fin.last k)) (y (a (Fin.last k)) + 1)
  else y

lemma merge_flipCtrl {k w : ℕ} (a : Fin (k + 1) ↪ Fin w) (y : Fin w → Fin 2) :
    merge a (flipCtrl (y ∘ a)) y = stepX a y := by
  unfold flipCtrl stepX
  simp only [Function.comp_apply]
  split_ifs with h
  · funext i
    by_cases hi : i ∈ Set.range a
    · obtain ⟨s, rfl⟩ := hi
      rw [merge_apply_emb]
      simp only [Function.update_apply, a.injective.eq_iff, Function.comp_apply]
    · rw [merge_apply_of_not_mem a _ y hi, Function.update_of_ne (fun h' => hi ⟨_, h'.symm⟩)]
  · exact merge_self a y

lemma placed_ctrlX_mulVec {k w : ℕ} (a : Fin (k + 1) ↪ Fin w) (y : Fin w → Fin 2) :
    placed (ctrl k (m := 1) X) a *ᵥ bvec y = bvec (stepX a y) := by
  rw [placed_mulVec_bvec _ a flipCtrl (fun _ => 1) (fun u v => bv_ctrlX k u v), one_smul,
    merge_flipCtrl]

lemma stepX_stepX {k w : ℕ} (a : Fin (k + 1) ↪ Fin w) (y : Fin w → Fin 2) :
    stepX a (stepX a y) = y := by
  have hne : ∀ t : Fin k, a (Fin.castSucc t) ≠ a (Fin.last k) := fun t h =>
    Fin.castSucc_ne_last t (a.injective h)
  by_cases hc : ∀ t : Fin k, y (a (Fin.castSucc t)) = 1
  · have hc' : ∀ t : Fin k, (Function.update y (a (Fin.last k)) (y (a (Fin.last k)) + 1))
        (a (Fin.castSucc t)) = 1 := fun t => by
      rw [Function.update_of_ne (hne t)]
      exact hc t
    unfold stepX
    rw [ite_eq_left hc, ite_eq_left hc', Function.update_self, Function.update_idem]
    have : y (a (Fin.last k)) + 1 + 1 = y (a (Fin.last k)) := by
      generalize y (a (Fin.last k)) = b
      revert b
      decide
    rw [this, Function.update_eq_self]
  · unfold stepX
    rw [ite_eq_right hc, ite_eq_right hc]

lemma stepX_pos {k w : ℕ} (a : Fin (k + 1) ↪ Fin w) {y : Fin w → Fin 2}
    (h : ∀ t : Fin k, y (a (Fin.castSucc t)) = 1) :
    stepX a y = Function.update y (a (Fin.last k)) (y (a (Fin.last k)) + 1) :=
  ite_eq_left h

lemma stepX_neg {k w : ℕ} (a : Fin (k + 1) ↪ Fin w) {y : Fin w → Fin 2}
    (h : ¬ ∀ t : Fin k, y (a (Fin.castSucc t)) = 1) : stepX a y = y :=
  ite_eq_right h

/-! ## Clean ancillas from basis states -/

lemma kronVec_eq_sum {n m : ℕ} (ψ : Fin (2 ^ n) → ℂ) (φ : Fin (2 ^ m) → ℂ) :
    kronVec ψ φ = ∑ i, ψ i • kronVec (Pi.single i 1) φ := by
  funext l
  obtain ⟨i', k', rfl⟩ : ∃ i' k', l = joinIdx i' k' := ⟨_, _, (joinIdx_split l).symm⟩
  simp only [kronVec_joinIdx, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  simp

lemma cleanFor_of_basis {n m : ℕ} {A B : Matrix (Fin (2 ^ (n + m))) (Fin (2 ^ (n + m))) ℂ}
    {W : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (h : ∀ i, A *ᵥ kronVec (Pi.single i 1) (zeroState m) =
      B *ᵥ kronVec (Pi.single i 1) (zeroState m))
    (hB : CleanFor B W) : CleanFor A W := by
  intro ψ
  rw [← hB ψ, kronVec_eq_sum, mulVec_sum, mulVec_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mulVec_smul, mulVec_smul, h i]

/-! ## Unitarity of CⁿW -/

lemma reindex_mem_unitaryGroup {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : α ≃ β) {A : Matrix α α ℂ} (h : A ∈ unitaryGroup α ℂ) :
    reindex e e A ∈ unitaryGroup β ℂ := by
  rw [mem_unitaryGroup_iff'] at h ⊢
  rw [star_eq_conjTranspose, conjTranspose_reindex, reindex_apply, reindex_apply,
    submatrix_mul_equiv, ← star_eq_conjTranspose, h, submatrix_one_equiv]

lemma ctrl_mem_unitaryGroup (n : ℕ) {m : ℕ} {W : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    (hW : W ∈ unitaryGroup (Fin (2 ^ m)) ℂ) :
    ctrl n W ∈ unitaryGroup (Fin (2 ^ (n + m))) ℂ := by
  refine reindex_mem_unitaryGroup _ (reindex_mem_unitaryGroup _ ?_)
  rw [mem_unitaryGroup_iff'] at hW ⊢
  rw [star_eq_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply]
  simp only [conjTranspose_zero, mul_one, Matrix.mul_zero, add_zero, zero_add,
    Matrix.zero_mul, ← star_eq_conjTranspose, hW, star_one]
  exact fromBlocks_one

/-- The first k wires, as an embedding. -/
def lowEmb {k w : ℕ} (h : k ≤ w) : Fin k ↪ Fin w :=
  ⟨fun t => ⟨t, by omega⟩, fun s t hst => Fin.ext (by simpa using congrArg Fin.val hst)⟩

@[simp] lemma lowEmb_val {k w : ℕ} (h : k ≤ w) (t : Fin k) : ((lowEmb h t : Fin w) : ℕ) = t :=
  rfl

@[simp] lemma snocEmb_castSucc {k N : ℕ} (a : Fin k ↪ Fin N) (t : Fin N)
    (ht : t ∉ Set.range a) (s : Fin k) : snocEmb a t ht (Fin.castSucc s) = a s := by
  change Fin.snoc (α := fun _ => Fin N) (⇑a) t (Fin.castSucc s) = a s
  exact Fin.snoc_castSucc ..

@[simp] lemma snocEmb_last {k N : ℕ} (a : Fin k ↪ Fin N) (t : Fin N)
    (ht : t ∉ Set.range a) : snocEmb a t ht (Fin.last k) = t := by
  change Fin.snoc (α := fun _ => Fin N) (⇑a) t (Fin.last k) = t
  exact Fin.snoc_last ..

/-! ## Products with CᵏX gates -/

lemma bv_eq_mulVec_bvec {w : ℕ} (M : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ)
    (x y : Fin w → Fin 2) : bv M x y = (M *ᵥ bvec y) (bits.symm x) := by
  simp only [bvec, mulVec_single_one]
  rfl

lemma mulVec_bvec_eq {w : ℕ} {A B : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ} {y : Fin w → Fin 2}
    (h : ∀ x, bv A x y = bv B x y) : A *ᵥ bvec y = B *ᵥ bvec y := by
  funext i
  obtain ⟨x, rfl⟩ := bits.symm.surjective i
  rw [← bv_eq_mulVec_bvec, ← bv_eq_mulVec_bvec, h]

lemma bv_placed_ctrlX {k w : ℕ} (a : Fin (k + 1) ↪ Fin w) (x z : Fin w → Fin 2) :
    bv (placed (ctrl k (m := 1) X) a) x z = if x = stepX a z then 1 else 0 := by
  rw [bv_eq_mulVec_bvec, placed_ctrlX_mulVec]
  simp only [bvec, Pi.single_apply, bits.symm.injective.eq_iff]

lemma bv_mul_ctrlX {k w : ℕ} (a : Fin (k + 1) ↪ Fin w) (M : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ)
    (x y : Fin w → Fin 2) :
    bv (M * placed (ctrl k (m := 1) X) a) x y = bv M x (stepX a y) := by
  rw [bv_mul]
  simp [bv_placed_ctrlX]

lemma bv_ctrlX_mul {k w : ℕ} (a : Fin (k + 1) ↪ Fin w) (M : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ)
    (x y : Fin w → Fin 2) :
    bv (placed (ctrl k (m := 1) X) a * M) x y = bv M (stepX a x) y := by
  have h : ∀ z, (x = stepX a z) ↔ (z = stepX a x) :=
    fun z => ⟨fun h => by rw [h, stepX_stepX], fun h => by rw [h, stepX_stepX]⟩
  rw [bv_mul]
  simp [bv_placed_ctrlX, h]

lemma stepX_apply_of_ne {k w : ℕ} (a : Fin (k + 1) ↪ Fin w) (y : Fin w → Fin 2) {i : Fin w}
    (hi : i ≠ a (Fin.last k)) : stepX a y i = y i := by
  unfold stepX
  split_ifs
  · exact Function.update_of_ne hi _ _
  · rfl

/-! ## One clean ancilla -/

lemma agreeOff_castAddEmb {N : ℕ} (p q : Fin (N + 1) → Fin 2) :
    AgreeOff (Fin.castAddEmb 1) p q ↔ p (Fin.last N) = q (Fin.last N) := by
  constructor
  · intro h
    exact h _ (last_not_mem_range_castAdd N)
  · intro h i hi
    have : i = Fin.last N := by
      apply Fin.ext
      by_contra hne
      apply hi
      have := i.isLt
      simp only [Fin.val_last] at hne
      exact ⟨⟨i, by omega⟩, Fin.ext (by simp)⟩
    rw [this]
    exact h

lemma bits_joinIdx_zero_last {N : ℕ} (i : Fin (2 ^ N)) :
    bits (joinIdx i (⟨0, by positivity⟩ : Fin (2 ^ 1))) (Fin.last N) = 0 := by
  have h := bits_joinIdx_natAdd i (⟨0, by positivity⟩ : Fin (2 ^ 1)) 0
  have he : Fin.natAdd N (0 : Fin 1) = Fin.last N := Fin.ext (by simp)
  rw [he] at h
  rw [h]
  have hz : (⟨0, by positivity⟩ : Fin (2 ^ 1)) = bits.symm (fun _ => 0) := by
    apply Fin.ext
    rw [bits_symm_val]
    simp
  rw [hz, Equiv.apply_symm_apply]

/-- With one clean ancilla, it suffices to compare D with W ⊗ I on the basis states whose
ancilla bit is 0. -/
lemma cleanFor_of_bvec {N : ℕ} {A : Matrix (Fin (2 ^ (N + 1))) (Fin (2 ^ (N + 1))) ℂ}
    {W : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ}
    (h : ∀ y : Fin (N + 1) → Fin 2, y (Fin.last N) = 0 →
      A *ᵥ bvec y = placed W (Fin.castAddEmb 1) *ᵥ bvec y) :
    CleanFor A W := by
  refine cleanFor_of_basis (fun i => ?_) (cleanFor_placed W)
  have hy : Pi.single (joinIdx i (⟨0, by positivity⟩ : Fin (2 ^ 1))) (1 : ℂ) =
      bvec (bits (joinIdx i ⟨0, by positivity⟩)) := by
    simp [bvec]
  rw [zeroState, kronVec_single, hy]
  exact h _ (bits_joinIdx_zero_last i)

end Sol
