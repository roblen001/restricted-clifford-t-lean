import RestrictedCliffordT.Solution.AncillaFree

/-!
# Corollaries 5.22 and 5.28 and the §1 ancilla-free Corollary (machine-checked)

"Only if": every gate placed on n ≥ 4 wires has determinant 1 (`det_placed'`:
det(placed g a) = det(g)^(2^(w−k))), so every ancilla-free circuit does.

"If" (NOTES.md, Deviations): Theorem 5.20 (resp. 5.26) writes V as a product of generators.
Each generator is a diagonal matrix times a two-level operator of Appendix A with an ancilla-free
circuit (ZX, XZ, ZF, FZ, resp. iX, iZ, ωSH, ωHS). Conjugating these operators by diagonal
matrices gives products of them, so the diagonal factors move to the left (`push_diagonals`):
V = D · A. Then det D = 1, and D is a product of two-level diagonals diag(c, c⁻¹), which are
(XZ)² resp. powers of iZ (`diagonal_mem_closure`).

The last sentence of the §1 Corollary (n < 4) has no proof in the paper. Item (i) holds for
1 ≤ n ≤ 3: every generator of (9) has an ancilla-free circuit, since CᵏX, CᵏZ and CᵏF do for
k ≤ 2. Item (ii) holds for n = 1 and fails for n = 2, 3: every gate placed on 2 or 3 wires has
determinant ±1, while diag(i, 1, …, 1) has determinant i.
-/

open Matrix

namespace Sol

/-! ## Determinants of circuits -/

section Det

variable {k w : ℕ}

/-- The wires outside a. -/
abbrev Rest (a : Fin k ↪ Fin w) := {t : Fin w // t ∉ Set.range a}

/-- A bit string on w wires is its bits on the wires a together with its bits elsewhere. -/
noncomputable def splitEquiv (a : Fin k ↪ Fin w) :
    (Fin w → Fin 2) ≃ (Fin k → Fin 2) × (Rest a → Fin 2) where
  toFun x := (x ∘ a, fun t => x t.1)
  invFun p := merge a p.1 (fun t => if h : t ∈ Set.range a then 0 else p.2 ⟨t, h⟩)
  left_inv x := (eq_merge_of_agree (fun t ht => by simp only [dif_neg ht])).symm
  right_inv p := by
    obtain ⟨u, c⟩ := p
    have h1 : merge a u (fun t => if h : t ∈ Set.range a then 0 else c ⟨t, h⟩) ∘ a = u :=
      merge_comp a u _
    have h2 : ∀ t : Rest a,
        merge a u (fun t => if h : t ∈ Set.range a then 0 else c ⟨t, h⟩) t.1 = c t := fun t => by
      rw [merge_apply_of_not_mem a u _ t.2, dif_neg t.2]
    exact Prod.ext h1 (funext h2)

lemma splitEquiv_symm_comp (a : Fin k ↪ Fin w) (u : Fin k → Fin 2) (c : Rest a → Fin 2) :
    (splitEquiv a).symm (u, c) ∘ a = u :=
  congrArg Prod.fst ((splitEquiv a).apply_symm_apply (u, c))

lemma splitEquiv_symm_rest (a : Fin k ↪ Fin w) (u : Fin k → Fin 2) (c : Rest a → Fin 2)
    (t : Rest a) : (splitEquiv a).symm (u, c) t.1 = c t :=
  congrFun (congrArg Prod.snd ((splitEquiv a).apply_symm_apply (u, c))) t

/-- A placed gate is, after relabelling the basis, a block diagonal matrix with copies of g. -/
lemma det_placed (g : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) (a : Fin k ↪ Fin w) :
    (placed g a).det = g.det ^ Fintype.card (Rest a → Fin 2) := by
  let e : Fin (2 ^ w) ≃ Fin (2 ^ k) × (Rest a → Fin 2) :=
    bits.trans ((splitEquiv a).trans (Equiv.prodCongr bits.symm (Equiv.refl _)))
  have he : ∀ i c, bits (e.symm (i, c)) = (splitEquiv a).symm (bits i, c) := by
    intro i c
    simp [e]
  have h : Matrix.reindex e e (placed g a) =
      Matrix.blockDiagonal (fun _ : Rest a → Fin 2 => g) := by
    ext ⟨i, c⟩ ⟨j, c'⟩
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockDiagonal_apply]
    simp only [placed]
    rw [he, he]
    have hc : (∀ t, t ∉ Set.range a →
        (splitEquiv a).symm (bits i, c) t = (splitEquiv a).symm (bits j, c') t) ↔ c = c' := by
      constructor
      · intro hh
        funext t
        rw [← splitEquiv_symm_rest a (bits i) c t, ← splitEquiv_symm_rest a (bits j) c' t]
        exact hh t.1 t.2
      · rintro rfl t ht
        rw [splitEquiv_symm_rest a (bits i) c ⟨t, ht⟩, splitEquiv_symm_rest a (bits j) c ⟨t, ht⟩]
    by_cases hcc : c = c'
    · rw [if_pos (hc.2 hcc), if_pos hcc, splitEquiv_symm_comp, splitEquiv_symm_comp,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    · rw [if_neg (fun hh => hcc (hc.1 hh)), if_neg hcc]
  rw [← Matrix.det_reindex_self e, h, Matrix.det_blockDiagonal, Finset.prod_const,
    Finset.card_univ]

lemma card_rest_fun (a : Fin k ↪ Fin w) : Fintype.card (Rest a → Fin 2) = 2 ^ (w - k) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin]
  congr 2
  exact (Fintype.card_congr (Equiv.ofInjective a a.injective)).symm.trans (Fintype.card_fin k)

lemma det_placed' (g : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) (a : Fin k ↪ Fin w) :
    (placed g a).det = g.det ^ (2 ^ (w - k)) := by
  rw [det_placed, card_rest_fun]

lemma pow_two_pow_eq_one {x : ℂ} {j m : ℕ} (hx : x ^ (2 ^ j) = 1) (hm : j ≤ m) :
    x ^ (2 ^ m) = 1 := by
  rw [show m = j + (m - j) by omega, pow_add, pow_mul, hx, one_pow]

lemma det_directSum {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℂ) (B : Matrix (Fin b) (Fin b) ℂ) :
    (directSum A B).det = A.det * B.det := by
  rw [directSum, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]

lemma det_X : X.det = -1 := by
  simp [Matrix.det_fin_two, X]

lemma det_CX : CX.det = -1 := by
  rw [CX, det_directSum, det_one, det_X, one_mul]

lemma det_CCX : CCX.det = -1 := by
  rw [CCX, det_directSum, det_one, det_X, one_mul]

lemma det_F : F.det = -1 := by
  rw [F, Matrix.det_smul, Matrix.det_fin_two_of]
  simp only [Fintype.card_fin]
  have h2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  linear_combination ((Real.sqrt 2 : ℂ) ^ 2 / 4) * Complex.I_sq - (1 / 4 : ℂ) * h2

lemma det_S : S.det = Complex.I := by
  simp [Matrix.det_fin_two, S]

lemma det_omegaH : omegaH.det = -Complex.I := by
  rw [Matrix.det_fin_two]
  simp only [omegaH_apply, σ]
  simp
  ring_nf
  simp [Complex.I_sq]
  ring

/-- If the determinant of every placed gate satisfies Q, closed under products, so does the
determinant of every circuit. -/
lemma det_circuit {G : Set Gate} (Q : ℂ → Prop) (h1 : Q 1) (hmul : ∀ x y, Q x → Q y → Q (x * y))
    (hG : ∀ g ∈ G, ∀ a : Fin g.1 ↪ Fin w, Q (placed g.2 a).det) :
    ∀ M ∈ circuitMatrices G w, Q M.det := by
  rintro M ⟨L, hL, rfl⟩
  induction L with
  | nil => simpa using h1
  | cons A L ih =>
    rw [List.prod_cons, Matrix.det_mul]
    obtain ⟨g, hg, a, rfl⟩ := hL A List.mem_cons_self
    exact hmul _ _ (hG g hg a) (ih (fun M hM => hL M (List.mem_cons_of_mem _ hM)))

/-- Every gate of {X, CX, CCX, F} placed on w ≥ 4 wires has determinant 1. -/
lemma det_placed_gatesF (hw : 4 ≤ w) : ∀ g ∈ gatesF, ∀ a : Fin g.1 ↪ Fin w,
    (placed g.2 a).det = 1 := by
  intro g hg a
  simp only [gatesF, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> rw [det_placed'] <;>
    first
    | rw [det_X] | rw [det_CX] | rw [det_CCX] | rw [det_F]
  all_goals exact pow_two_pow_eq_one (j := 1) (by norm_num) (by simp only; omega)

/-- Every gate of {X, CX, CCX, ωH, S} placed on w ≥ 4 wires has determinant 1. -/
lemma det_placed_gatesWS (hw : 4 ≤ w) : ∀ g ∈ gatesWS, ∀ a : Fin g.1 ↪ Fin w,
    (placed g.2 a).det = 1 := by
  intro g hg a
  simp only [gatesWS, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> rw [det_placed']
  · rw [det_X]; exact pow_two_pow_eq_one (j := 1) (by norm_num) (by simp only; omega)
  · rw [det_CX]; exact pow_two_pow_eq_one (j := 1) (by norm_num) (by simp only; omega)
  · rw [det_CCX]; exact pow_two_pow_eq_one (j := 1) (by norm_num) (by simp only; omega)
  · rw [det_omegaH]
    exact pow_two_pow_eq_one (j := 2) (by rw [show (2 : ℕ) ^ 2 = 4 from rfl, neg_pow, Complex.I_pow_four]; norm_num)
      (by simp only; omega)
  · rw [det_S]
    exact pow_two_pow_eq_one (j := 2) (by rw [show (2 : ℕ) ^ 2 = 4 from rfl, Complex.I_pow_four]) (by simp only; omega)

/-- Every gate of {X, CX, CCX, ωH, S} placed on w ≥ 2 wires has determinant ±1. -/
lemma det_sq_placed_gatesWS (hw : 2 ≤ w) : ∀ g ∈ gatesWS, ∀ a : Fin g.1 ↪ Fin w,
    (placed g.2 a).det ^ 2 = 1 := by
  intro g hg a
  have hk : g.1 ≤ w := by simpa using Fintype.card_le_of_embedding a
  simp only [gatesWS, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> rw [det_placed', ← pow_mul, ← pow_succ]
  · rw [det_X]; exact pow_two_pow_eq_one (j := 1) (by norm_num) (by omega)
  · rw [det_CX]; exact pow_two_pow_eq_one (j := 1) (by norm_num) (by omega)
  · rw [det_CCX]; exact pow_two_pow_eq_one (j := 1) (by norm_num) (by omega)
  · rw [det_omegaH]
    exact pow_two_pow_eq_one (j := 2) (by rw [show (2 : ℕ) ^ 2 = 4 from rfl, neg_pow, Complex.I_pow_four]; norm_num)
      (by simp only at hk ⊢; omega)
  · rw [det_S]
    exact pow_two_pow_eq_one (j := 2) (by rw [show (2 : ℕ) ^ 2 = 4 from rfl, Complex.I_pow_four]) (by simp only at hk ⊢; omega)

end Det


/-! ## Moving diagonal factors to the left -/

section Push

variable {N : ℕ}

lemma diagonal_mul_inv' {f : Fin N → ℂ} (hf : ∀ j, f j ≠ 0) :
    diagonal f * diagonal (fun j => (f j)⁻¹) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext j
  exact mul_inv_cancel₀ (hf j)

lemma diagonal_inv_mul' {f : Fin N → ℂ} (hf : ∀ j, f j ≠ 0) :
    diagonal (fun j => (f j)⁻¹) * diagonal f = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext j
  exact inv_mul_cancel₀ (hf j)

variable (P : ℂ → Prop) (T : Set (Matrix (Fin N) (Fin N) ℂ))

/-- The matrices diagonal f · t, with the entries of f in P and t a product of elements of T. -/
def DiagTimes : Set (Matrix (Fin N) (Fin N) ℂ) :=
  {M | ∃ f : Fin N → ℂ, (∀ j, P (f j)) ∧ ∃ t ∈ Submonoid.closure T, M = diagonal f * t}

variable {P T}

lemma conj_closure (hP0 : ∀ x, P x → x ≠ 0)
    (hconj : ∀ f : Fin N → ℂ, (∀ j, P (f j)) → ∀ t ∈ T,
      diagonal f * t * diagonal (fun j => (f j)⁻¹) ∈ Submonoid.closure T)
    {f : Fin N → ℂ} (hf : ∀ j, P (f j)) {t : Matrix (Fin N) (Fin N) ℂ}
    (ht : t ∈ Submonoid.closure T) :
    diagonal f * t * diagonal (fun j => (f j)⁻¹) ∈ Submonoid.closure T := by
  have hinv := diagonal_inv_mul' (fun j => hP0 _ (hf j))
  have hinv' := diagonal_mul_inv' (fun j => hP0 _ (hf j))
  induction ht using Submonoid.closure_induction with
  | mem x hx => exact hconj f hf x hx
  | one => rw [mul_one, hinv']; exact Submonoid.one_mem _
  | mul x y _ _ hx hy =>
    have e : diagonal f * (x * y) * diagonal (fun j => (f j)⁻¹) =
        (diagonal f * x * diagonal (fun j => (f j)⁻¹)) *
          (diagonal f * y * diagonal (fun j => (f j)⁻¹)) := by
      simp only [mul_assoc]
      rw [← mul_assoc (diagonal fun j => (f j)⁻¹) (diagonal f), hinv, one_mul]
    rw [e]
    exact Submonoid.mul_mem _ hx hy

lemma diagTimes_mul (hPmul : ∀ x y, P x → P y → P (x * y)) (hPinv : ∀ x, P x → P x⁻¹)
    (hP0 : ∀ x, P x → x ≠ 0)
    (hconj : ∀ f : Fin N → ℂ, (∀ j, P (f j)) → ∀ t ∈ T,
      diagonal f * t * diagonal (fun j => (f j)⁻¹) ∈ Submonoid.closure T)
    {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A ∈ DiagTimes P T) (hB : B ∈ DiagTimes P T) :
    A * B ∈ DiagTimes P T := by
  obtain ⟨f, hf, t, ht, rfl⟩ := hA
  obtain ⟨g, hg, s, hs, rfl⟩ := hB
  have hc : diagonal (fun j => (g j)⁻¹) * t * diagonal g ∈ Submonoid.closure T := by
    simpa only [inv_inv] using conj_closure hP0 hconj (fun j => hPinv _ (hg j)) ht
  refine ⟨fun j => f j * g j, fun j => hPmul _ _ (hf j) (hg j), _, Submonoid.mul_mem _ hc hs, ?_⟩
  rw [← diagonal_mul_diagonal]
  simp only [mul_assoc]
  rw [← mul_assoc (diagonal g) (diagonal fun j => (g j)⁻¹),
    diagonal_mul_inv' (fun j => hP0 _ (hg j)), one_mul]

lemma one_mem_diagTimes (hP1 : P 1) : (1 : Matrix (Fin N) (Fin N) ℂ) ∈ DiagTimes P T :=
  ⟨fun _ => 1, fun _ => hP1, 1, Submonoid.one_mem _, by rw [diagonal_one, one_mul]⟩

/-- If every generator is diagonal · (product of T), and conjugating an element of T by a
diagonal gives a product of T, then V = diagonal f · t whenever G₁⋯G_k · V = I. -/
theorem push_diagonals (hP1 : P 1) (hPmul : ∀ x y, P x → P y → P (x * y))
    (hPinv : ∀ x, P x → P x⁻¹) (hP0 : ∀ x, P x → x ≠ 0)
    (hconj : ∀ f : Fin N → ℂ, (∀ j, P (f j)) → ∀ t ∈ T,
      diagonal f * t * diagonal (fun j => (f j)⁻¹) ∈ Submonoid.closure T)
    {gens : Set (Matrix (Fin N) (Fin N) ℂ)} (hgen : ∀ g ∈ gens, g ∈ DiagTimes P T)
    (hord : ∀ g ∈ gens, ∃ e, g ^ (e + 1) = 1) {V : Matrix (Fin N) (Fin N) ℂ}
    (hsyn : ∃ Gs : List (Matrix (Fin N) (Fin N) ℂ), (∀ g ∈ Gs, g ∈ gens) ∧ Gs.prod * V = 1) :
    V ∈ DiagTimes P T := by
  have hmul := @diagTimes_mul _ _ _ hPmul hPinv hP0 hconj
  have hpow : ∀ g ∈ gens, ∀ e : ℕ, g ^ e ∈ DiagTimes P T := by
    intro g hg e
    induction e with
    | zero => rw [pow_zero]; exact one_mem_diagTimes hP1
    | succ e ih => rw [pow_succ]; exact hmul ih (hgen g hg)
  obtain ⟨Gs, hGs, hprod⟩ := hsyn
  have key : ∀ Gs : List (Matrix (Fin N) (Fin N) ℂ), (∀ g ∈ Gs, g ∈ gens) →
      Gs.prod * V ∈ DiagTimes P T → V ∈ DiagTimes P T := by
    intro Gs
    induction Gs with
    | nil => intro _ h; simpa using h
    | cons g L ih =>
      intro hL h
      obtain ⟨e, he⟩ := hord g (hL g List.mem_cons_self)
      apply ih (fun g' hg' => hL g' (List.mem_cons_of_mem _ hg'))
      have h' := hmul (hpow g (hL g List.mem_cons_self) e) h
      rwa [List.prod_cons, mul_assoc, ← mul_assoc (g ^ e), ← pow_succ, he, one_mul] at h'
  exact key Gs hGs (by rw [hprod]; exact one_mem_diagTimes hP1)

/-- A diagonal matrix with determinant 1 is a product of the two-level diagonals
diag(c, c⁻¹) on the levels (j, l), with l a fixed level. -/
theorem diagonal_mem_closure (hN : 0 < N)
    (hE : ∀ a b : Fin N, a ≠ b → ∀ c, P c →
      diagonal (fun j => if j = a then c else if j = b then c⁻¹ else 1) ∈ Submonoid.closure T)
    {f : Fin N → ℂ} (hf : ∀ j, P (f j)) (hprod : ∏ j, f j = 1) :
    diagonal f ∈ Submonoid.closure T := by
  obtain ⟨l, -⟩ : ∃ l : Fin N, True := ⟨⟨0, hN⟩, trivial⟩
  have hstep : ∀ s : Finset (Fin N), l ∉ s →
      diagonal (fun k => if k ∈ s then f k else if k = l then (∏ j ∈ s, f j)⁻¹ else 1) ∈
        Submonoid.closure T := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      have e : (diagonal fun k => if k ∈ (∅ : Finset (Fin N)) then f k
          else if k = l then (∏ j ∈ (∅ : Finset (Fin N)), f j)⁻¹ else 1) = 1 := by
        rw [← diagonal_one]
        congr 1
        funext k
        simp
      rw [e]
      exact Submonoid.one_mem _
    | @insert a s has ih =>
      intro hl
      have hal : a ≠ l := fun e => hl (e ▸ Finset.mem_insert_self a s)
      have hls : l ∉ s := fun e => hl (Finset.mem_insert_of_mem e)
      have e : (diagonal fun k => if k ∈ insert a s then f k
          else if k = l then (∏ j ∈ insert a s, f j)⁻¹ else 1) =
          (diagonal fun k => if k ∈ s then f k else if k = l then (∏ j ∈ s, f j)⁻¹ else 1) *
          diagonal (fun k => if k = a then f a else if k = l then (f a)⁻¹ else 1) := by
        rw [diagonal_mul_diagonal]
        congr 1
        funext k
        rw [Finset.prod_insert has]
        by_cases hka : k = a
        · subst hka
          simp [has, hal]
        · by_cases hks : k ∈ s
          · have hkl : k ≠ l := fun e => hls (e ▸ hks)
            simp [hka, hks, hkl]
          · by_cases hkl : k = l
            · subst hkl
              simp [hka, hks, _root_.mul_inv_rev]
            · simp [hka, hks, hkl]
      rw [e]
      exact Submonoid.mul_mem _ (ih hls) (hE a l hal (f a) (hf a))
  have key : diagonal f = diagonal (fun k => if k ∈ Finset.univ.erase l then f k
      else if k = l then (∏ j ∈ Finset.univ.erase l, f j)⁻¹ else 1) := by
    congr 1
    funext k
    by_cases hk : k = l
    · subst hk
      rw [if_neg (Finset.notMem_erase k _), if_pos rfl]
      have h := Finset.mul_prod_erase Finset.univ f (Finset.mem_univ k)
      rw [hprod] at h
      exact eq_inv_of_mul_eq_one_left h
    · rw [if_pos (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)]
  rw [key]
  exact hstep _ (Finset.notMem_erase l _)

/-- The product diag(a, b) · W · diag(c, d) of 2 × 2 matrices. -/
lemma diag2_conj (a b c d : ℂ) (W : Matrix (Fin 2) (Fin 2) ℂ) :
    !![a, 0; 0, b] * W * !![c, 0; 0, d] =
      !![a * W 0 0 * c, a * W 0 1 * d; b * W 1 0 * c, b * W 1 1 * d] := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

/-- Conjugating a two-level matrix by diagonal matrices. -/
lemma diag_conj_pair (W : Matrix (Fin 2) (Fin 2) ℂ) {p q : Fin N} (h : p ≠ q) (f g : Fin N → ℂ)
    (hfg : ∀ j, f j * g j = 1) :
    diagonal f * multiLevel W (pair p q h) * diagonal g =
      multiLevel (!![f p, 0; 0, f q] * W * !![g p, 0; 0, g q]) (pair p q h) := by
  apply ext_mulVec
  intro x
  funext i
  rw [← mulVec_mulVec, ← mulVec_mulVec, diag2_conj]
  simp only [mulVec_diagonal, mL_pair_mulVec]
  by_cases hp : i = p
  · subst hp
    simp
    ring
  · by_cases hq : i = q
    · subst hq
      simp [hp]
      ring
    · rw [if_neg hp, if_neg hq, if_neg hp, if_neg hq, ← mul_assoc, hfg, one_mul]

lemma mL_diag_pair (c d : ℂ) {p q : Fin N} (h : p ≠ q) :
    multiLevel !![c, 0; 0, d] (pair p q h) =
      diagonal (fun j => if j = p then c else if j = q then d else 1) := by
  apply ext_mulVec
  intro x
  funext i
  rw [mL_pair_mulVec, mulVec_diagonal]
  by_cases hp : i = p
  · subst hp; simp
  · by_cases hq : i = q
    · subst hq; simp [hp]
    · simp [hp, hq]

lemma mL_one_level (c : ℂ) (a : Fin 1 ↪ Fin N) :
    multiLevel !![c] a = diagonal (fun j => if j = a 0 then c else 1) := by
  apply ext_mulVec
  intro x
  funext i
  rw [mulVec_diagonal]
  by_cases hi : i = a 0
  · subst hi
    rw [mL_mulVec_emb, if_pos rfl]
    simp [mulVec, dotProduct]
  · rw [mL_mulVec_of_not_mem, if_neg hi, one_mul]
    rintro ⟨j, hj⟩
    exact hi (by rw [← hj, Subsingleton.elim j 0])

lemma emb_eq_pair (a : Fin 2 ↪ Fin N) : a = pair (a 0) (a 1) (a.injective.ne (by decide)) := by
  ext i
  fin_cases i <;> rfl

end Push


/-! ## Circuits as a submonoid -/

/-- The circuits on w wires over G, as a submonoid. -/
def circSub (G : Set Gate) (w : ℕ) : Submonoid (Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ) where
  carrier := circuitMatrices G w
  one_mem' := one_mem_circuitMatrices G w
  mul_mem' := fun ha hb => mul_mem_circuitMatrices ha hb

lemma closure_sub_circ {G : Set Gate} {w : ℕ} {T : Set (Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ)}
    (hT : ∀ t ∈ T, t ∈ circuitMatrices G w) {M : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ}
    (hM : M ∈ Submonoid.closure T) : M ∈ circuitMatrices G w :=
  (Submonoid.closure_le (S := circSub G w)).2 hT hM

lemma diag2_same {s : ℂ} (hs : s ≠ 0) (W : Matrix (Fin 2) (Fin 2) ℂ) :
    !![s, 0; 0, s] * W * !![s⁻¹, 0; 0, s⁻¹] = W := by
  rw [diag2_conj]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> rw [mul_comm s, mul_assoc, mul_inv_cancel₀ hs, mul_one]

/-! ## Corollary 5.22: the D[i√2] case -/

section AFSqrt

/-- ZX, XZ, ZF and FZ. -/
noncomputable def WsF : Set (Matrix (Fin 2) (Fin 2) ℂ) := {Zg * X, X * Zg, Zg * F, F * Zg}

/-- The two-level ZX, XZ, ZF and FZ on all pairs of levels. -/
def TF (N : ℕ) : Set (Matrix (Fin N) (Fin N) ℂ) :=
  {M | ∃ W ∈ WsF, ∃ (p q : Fin N) (h : p ≠ q), M = multiLevel W (pair p q h)}

/-- The diagonal entries ±1. -/
def PF (x : ℂ) : Prop := x = 1 ∨ x = -1

lemma PF_one : PF 1 := Or.inl rfl

lemma PF_mul : ∀ x y, PF x → PF y → PF (x * y) := by
  rintro x y (rfl | rfl) (rfl | rfl) <;> simp [PF]

lemma PF_inv : ∀ x, PF x → PF x⁻¹ := by
  rintro x (rfl | rfl) <;> simp [PF]

lemma PF_ne : ∀ x, PF x → x ≠ 0 := by
  rintro x (rfl | rfl) <;> norm_num

lemma Zg_conj_WsF {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W ∈ WsF) : Zg * W * Zg ∈ WsF := by
  have h1 : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, Zg * (Zg * A) * Zg = A * Zg := fun A => by
    rw [← mul_assoc Zg Zg A, Zg_mul_Zg, one_mul]
  have h2 : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, Zg * (A * Zg) * Zg = Zg * A := fun A => by
    rw [mul_assoc, mul_assoc A, Zg_mul_Zg, mul_one]
  simp only [WsF, Set.mem_insert_iff, Set.mem_singleton_iff] at hW ⊢
  rcases hW with rfl | rfl | rfl | rfl
  · rw [h1]; simp
  · rw [h2]; simp
  · rw [h1]; simp
  · rw [h2]; simp

lemma diag2_flip (W : Matrix (Fin 2) (Fin 2) ℂ) :
    !![1, 0; 0, -1] * W * !![1⁻¹, 0; 0, (-1)⁻¹] = Zg * W * Zg := by
  rw [show Zg = !![1, 0; 0, -1] from rfl, diag2_conj, diag2_conj]
  ext i j <;> fin_cases i <;> fin_cases j <;> simp

lemma diag2_flip' (W : Matrix (Fin 2) (Fin 2) ℂ) :
    !![-1, 0; 0, 1] * W * !![(-1)⁻¹, 0; 0, 1⁻¹] = Zg * W * Zg := by
  rw [show Zg = !![1, 0; 0, -1] from rfl, diag2_conj, diag2_conj]
  ext i j <;> fin_cases i <;> fin_cases j <;> simp

lemma conjF {N : ℕ} : ∀ f : Fin N → ℂ, (∀ j, PF (f j)) → ∀ t ∈ TF N,
    diagonal f * t * diagonal (fun j => (f j)⁻¹) ∈ Submonoid.closure (TF N) := by
  rintro f hf t ⟨W, hW, p, q, h, rfl⟩
  rw [diag_conj_pair W h f _ (fun j => mul_inv_cancel₀ (PF_ne _ (hf j)))]
  apply Submonoid.subset_closure
  rcases hf p with hp | hp <;> rcases hf q with hq | hq
  · rw [hp, hq, diag2_same one_ne_zero]; exact ⟨W, hW, p, q, h, rfl⟩
  · rw [hp, hq, diag2_flip]
    exact ⟨_, Zg_conj_WsF hW, p, q, h, rfl⟩
  · rw [hp, hq, diag2_flip']
    exact ⟨_, Zg_conj_WsF hW, p, q, h, rfl⟩
  · rw [hp, hq, diag2_same (by norm_num)]; exact ⟨W, hW, p, q, h, rfl⟩

lemma genF_of {N : ℕ} {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W ∈ WsF) (a : Fin 2 ↪ Fin N) :
    multiLevel (Zg * W) a ∈ DiagTimes PF (TF N) := by
  rw [emb_eq_pair a, ← mL_mul, show Zg = !![1, 0; 0, -1] from rfl, mL_diag_pair]
  refine ⟨_, fun j => ?_, _, Submonoid.subset_closure ⟨W, hW, _, _, _, rfl⟩, rfl⟩
  split_ifs
  exacts [Or.inl rfl, Or.inr rfl, Or.inl rfl]

lemma genF {N : ℕ} : ∀ g ∈ generatorsDISqrt2 N, g ∈ DiagTimes PF (TF N) := by
  have hZZ : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, Zg * (Zg * A) = A := fun A => by
    rw [← mul_assoc, Zg_mul_Zg, one_mul]
  rintro g ((⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
  · show multiLevel negOne a ∈ DiagTimes PF (TF N)
    refine ⟨fun j => if j = a 0 then -1 else 1, fun j => ?_, 1, Submonoid.one_mem _, ?_⟩
    · show PF (if j = a 0 then -1 else 1)
      split_ifs
      exacts [Or.inr rfl, Or.inl rfl]
    · rw [mul_one]
      exact mL_one_level (-1) a
  · have := genF_of (show Zg * X ∈ WsF by simp [WsF]) a
    rwa [hZZ] at this
  · have := genF_of (show Zg * F ∈ WsF by simp [WsF]) a
    rwa [hZZ] at this

lemma XZ_sq : X * Zg * (X * Zg) = !![-1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [X, Zg, Matrix.mul_apply, Fin.sum_univ_two]

lemma clearF {N : ℕ} : ∀ a b : Fin N, a ≠ b → ∀ c, PF c →
    diagonal (fun j => if j = a then c else if j = b then c⁻¹ else 1) ∈
      Submonoid.closure (TF N) := by
  rintro a b h c (rfl | rfl)
  · rw [show (diagonal fun j : Fin N => if j = a then (1 : ℂ) else if j = b then 1⁻¹ else 1) = 1 by
      rw [← diagonal_one]; congr 1; funext j; simp]
    exact Submonoid.one_mem _
  · rw [show ((-1 : ℂ))⁻¹ = -1 by norm_num, ← mL_diag_pair (-1) (-1) h, ← XZ_sq, ← mL_mul]
    have hm : multiLevel (X * Zg) (pair a b h) ∈ Submonoid.closure (TF N) :=
      Submonoid.subset_closure ⟨X * Zg, by simp [WsF], a, b, h, rfl⟩
    exact Submonoid.mul_mem _ hm hm

lemma negOne_ofNat_mat : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) = X * Zg := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [X, Zg, Matrix.mul_apply, Fin.sum_univ_two]

lemma negOne_ofNat_mat' : (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) = Zg * X := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [X, Zg, Matrix.mul_apply, Fin.sum_univ_two]

lemma X_gate_mem_gatesF : (⟨1, X⟩ : Gate) ∈ gatesF := by simp [gatesF]

/-- Appendix A.1 on all pairs of levels: ZX, XZ, ZF and FZ on c + 3 ≥ 3 qubits. -/
lemma TF_mem (c : ℕ) : ∀ t ∈ TF (2 ^ (c + 3)), t ∈ circuitMatrices gatesF (c + 3) := by
  rintro t ⟨W, hW, p, q, h, rfl⟩
  have hC : ∀ W ∈ WsF, ctrl (c + 2) (m := 1) W ∈ circuitMatrices gatesF (c + 2 + 1) := by
    intro W hW
    simp only [WsF, Set.mem_insert_iff, Set.mem_singleton_iff] at hW
    rcases hW with rfl | rfl | rfl | rfl
    exacts [ctrl_ZX_mem (c + 1), ctrl_XZ_mem (c + 1), ctrl_ZF_mem c, ctrl_FZ_mem c]
  have h1 := fun W (hW : W ∈ WsF) u v (huv : u ≠ v) (hd : hamming (bits u) (bits v) = 1) =>
    twoLevel_hamming_one X_gate_mem_gatesF W (hC W hW) huv hd
  exact twoLevel_of_hamming_one (k := c + 2) W (-1) (by norm_num) (h1 W hW)
    (by rw [negOne_ofNat_mat]; exact h1 _ (by simp [WsF]))
    (by rw [negOne_ofNat_mat']; exact h1 _ (by simp [WsF])) (pair p q h)

/-- Corollary 5.22. -/
theorem cor_5_22_sol (n : ℕ) (hn : 4 ≤ n)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hV : V ∈ unitaryOver DISqrt2 n) :
    RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, F⟩} n 0 V ↔ V.det = 1 := by
  rw [representsClean_zero_iff]
  constructor
  · rintro ⟨-, hc⟩
    exact det_circuit (· = 1) rfl (fun x y hx hy => by rw [hx, hy, one_mul])
      (det_placed_gatesF hn) V hc
  · intro hdet
    refine ⟨hV.1, ?_⟩
    obtain ⟨c, rfl⟩ : ∃ c, n = c + 3 := ⟨n - 3, by omega⟩
    obtain ⟨f, hf, t, ht, rfl⟩ := push_diagonals PF_one PF_mul PF_inv PF_ne conjF genF
      (fun _ hg => generatorsDISqrt2_order hg)
      (exact_synthesis generatorsDISqrt2_genFamily generatorsDISqrt2_column _ V hV.1 hV.2)
    have htc : t ∈ circuitMatrices gatesF (c + 3) := closure_sub_circ (TF_mem c) ht
    have hdt : t.det = 1 := det_circuit (· = 1) rfl (fun x y hx hy => by rw [hx, hy, one_mul])
      (det_placed_gatesF hn) t htc
    rw [det_mul, hdt, mul_one, det_diagonal] at hdet
    exact mul_mem_circuitMatrices
      (closure_sub_circ (TF_mem c) (diagonal_mem_closure (by positivity) clearF hf hdet)) htc

end AFSqrt


/-! ## Corollary 5.28: the D[i] case -/

section AFI

open Complex

/-- iX, iZ, ωSH and ωHS. -/
noncomputable def WsI : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
  {I • X, I • Zg, S * omegaH, omegaH * S}

/-- The two-level iX, iZ, ωSH and ωHS on all pairs of levels. -/
def TI (N : ℕ) : Set (Matrix (Fin N) (Fin N) ℂ) :=
  {M | ∃ W ∈ WsI, ∃ (p q : Fin N) (h : p ≠ q), M = multiLevel W (pair p q h)}

/-- The diagonal entries iᵐ. -/
def PI (x : ℂ) : Prop := x ^ 4 = 1

lemma PI_one : PI 1 := one_pow 4

lemma PI_mul : ∀ x y, PI x → PI y → PI (x * y) := fun x y hx hy => by
  rw [PI, mul_pow, hx, hy, one_mul]

lemma PI_inv : ∀ x, PI x → PI x⁻¹ := fun x hx => by rw [PI, inv_pow, hx, inv_one]

lemma PI_ne : ∀ x, PI x → x ≠ 0 := fun x hx h0 => by
  rw [PI, h0] at hx
  norm_num at hx

lemma PI_cases {r : ℂ} (h : PI r) : r = 1 ∨ r = I ∨ r = -1 ∨ r = -I := by
  have h4 : r ^ 4 = 1 := h
  have h' : (r - 1) * (r + 1) * (r - I) * (r + I) = 0 := by
    linear_combination h4 + (1 - r ^ 2) * I_sq
  rcases mul_eq_zero.1 h' with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · rcases mul_eq_zero.1 h2 with h3 | h3
      · exact Or.inl (by linear_combination h3)
      · exact Or.inr (Or.inr (Or.inl (by linear_combination h3)))
    · exact Or.inr (Or.inl (by linear_combination h2))
  · exact Or.inr (Or.inr (Or.inr (by linear_combination h1)))

/-- Conjugation of a 2 × 2 matrix by diag(r, 1). -/
noncomputable def cr (r : ℂ) (W : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![r, 0; 0, 1] * W * !![r⁻¹, 0; 0, 1]

lemma diag2_eq_cr {s t : ℂ} (hs : s ≠ 0) (ht : t ≠ 0) (W : Matrix (Fin 2) (Fin 2) ℂ) :
    !![s, 0; 0, t] * W * !![s⁻¹, 0; 0, t⁻¹] = cr (s * t⁻¹) W := by
  rw [cr, diag2_conj, diag2_conj]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp

lemma cr_one (W : Matrix (Fin 2) (Fin 2) ℂ) : cr 1 W = W := by
  rw [cr, diag2_conj]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma cr_mul_r {r₁ r₂ : ℂ} (h₁ : r₁ ≠ 0) (h₂ : r₂ ≠ 0) (W : Matrix (Fin 2) (Fin 2) ℂ) :
    cr (r₁ * r₂) W = cr r₁ (cr r₂ W) := by
  simp only [cr]
  rw [diag2_conj, diag2_conj, diag2_conj]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp

lemma cr_hom {r : ℂ} (hr : r ≠ 0) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    cr r (A * B) = cr r A * cr r B := by
  have hinv : !![r⁻¹, 0; 0, 1] * !![r, 0; 0, 1] = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hr]
  simp only [cr, mul_assoc]
  rw [← mul_assoc !![r⁻¹, 0; 0, 1] !![r, 0; 0, 1], hinv, one_mul]

lemma cr_one_mat {r : ℂ} (hr : r ≠ 0) : cr r 1 = 1 := by
  rw [cr, mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hr]

lemma crI_iX : cr I (I • X) = I • Zg * (I • X) := by
  rw [cr, Complex.inv_I]; brute2

lemma crI_iZ : cr I (I • Zg) = I • Zg := by
  rw [cr, Complex.inv_I]; brute2

lemma crI_wSH : cr I (S * omegaH) = omegaH * S := by
  rw [cr, Complex.inv_I]; brute2

lemma crI_wHS : cr I (omegaH * S) = S * omegaH * (I • Zg) * (I • X) := by
  rw [cr, Complex.inv_I]; brute2

lemma crI_closure {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W ∈ Submonoid.closure WsI) :
    cr I W ∈ Submonoid.closure WsI := by
  have hs : ∀ A ∈ WsI, A ∈ Submonoid.closure WsI := fun A hA => Submonoid.subset_closure hA
  induction hW using Submonoid.closure_induction with
  | mem x hx =>
    simp only [WsI, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [crI_iX]
      exact Submonoid.mul_mem _ (hs _ (by simp [WsI])) (hs _ (by simp [WsI]))
    · rw [crI_iZ]; exact hs _ (by simp [WsI])
    · rw [crI_wSH]; exact hs _ (by simp [WsI])
    · rw [crI_wHS]
      exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (hs _ (by simp [WsI]))
        (hs _ (by simp [WsI]))) (hs _ (by simp [WsI]))
  | one => rw [cr_one_mat I_ne_zero]; exact Submonoid.one_mem _
  | mul x y _ _ hx hy => rw [cr_hom I_ne_zero]; exact Submonoid.mul_mem _ hx hy

lemma cr_closure {r : ℂ} (hr : PI r) {W : Matrix (Fin 2) (Fin 2) ℂ}
    (hW : W ∈ Submonoid.closure WsI) : cr r W ∈ Submonoid.closure WsI := by
  rcases PI_cases hr with rfl | rfl | rfl | rfl
  · rwa [cr_one]
  · exact crI_closure hW
  · rw [show (-1 : ℂ) = I * I by rw [I_mul_I], cr_mul_r I_ne_zero I_ne_zero]
    exact crI_closure (crI_closure hW)
  · rw [show -I = I * (I * I) by rw [I_mul_I]; ring, cr_mul_r I_ne_zero (mul_ne_zero I_ne_zero I_ne_zero),
      cr_mul_r I_ne_zero I_ne_zero]
    exact crI_closure (crI_closure (crI_closure hW))

lemma mL_closureI {N : ℕ} {p q : Fin N} (h : p ≠ q) {W : Matrix (Fin 2) (Fin 2) ℂ}
    (hW : W ∈ Submonoid.closure WsI) : multiLevel W (pair p q h) ∈ Submonoid.closure (TI N) := by
  induction hW using Submonoid.closure_induction with
  | mem x hx => exact Submonoid.subset_closure ⟨x, hx, p, q, h, rfl⟩
  | one => rw [mL_one]; exact Submonoid.one_mem _
  | mul x y _ _ hx hy => rw [← mL_mul]; exact Submonoid.mul_mem _ hx hy

lemma conjI {N : ℕ} : ∀ f : Fin N → ℂ, (∀ j, PI (f j)) → ∀ t ∈ TI N,
    diagonal f * t * diagonal (fun j => (f j)⁻¹) ∈ Submonoid.closure (TI N) := by
  rintro f hf t ⟨W, hW, p, q, h, rfl⟩
  rw [diag_conj_pair W h f _ (fun j => mul_inv_cancel₀ (PI_ne _ (hf j))),
    diag2_eq_cr (PI_ne _ (hf p)) (PI_ne _ (hf q))]
  exact mL_closureI h (cr_closure (PI_mul _ _ (hf p) (PI_inv _ (hf q)))
    (Submonoid.subset_closure hW))

lemma genI_of {N : ℕ} {d₁ d₂ : ℂ} (h₁ : PI d₁) (h₂ : PI d₂) {W : Matrix (Fin 2) (Fin 2) ℂ}
    (hW : W ∈ WsI) (a : Fin 2 ↪ Fin N) :
    multiLevel (!![d₁, 0; 0, d₂] * W) a ∈ DiagTimes PI (TI N) := by
  rw [emb_eq_pair a, ← mL_mul, mL_diag_pair]
  refine ⟨_, fun j => ?_, _, Submonoid.subset_closure ⟨W, hW, _, _, _, rfl⟩, rfl⟩
  split_ifs
  exacts [h₁, h₂, PI_one]

lemma PI_negI : PI (-I) := by rw [PI, neg_pow, I_pow_four]; norm_num

lemma genI {N : ℕ} : ∀ g ∈ generatorsDI N, g ∈ DiagTimes PI (TI N) := by
  rintro g ((⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
  · show multiLevel iGate a ∈ DiagTimes PI (TI N)
    refine ⟨fun j => if j = a 0 then I else 1, fun j => ?_, 1, Submonoid.one_mem _, ?_⟩
    · show PI (if j = a 0 then I else 1)
      split_ifs
      exacts [I_pow_four, PI_one]
    · rw [mul_one]
      exact mL_one_level I a
  · have := genI_of PI_negI PI_negI (show I • X ∈ WsI by simp [WsI]) a
    rwa [show !![-I, 0; 0, -I] * (I • X) = X by
      ext i j; fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_two]] at this
  · have := genI_of PI_one PI_negI (show S * omegaH ∈ WsI by simp [WsI]) a
    rwa [← S_pow_three, ← mul_assoc, ← pow_succ, show S ^ 4 = 1 by
      rw [pow_succ, S_pow_three_mul_S], one_mul] at this

lemma iZ_pow_mat (c : ℂ) (hc : PI c) : ∃ k : ℕ, !![c, 0; 0, c⁻¹] = (I • Zg) ^ k := by
  have hI : (I • Zg : Matrix (Fin 2) (Fin 2) ℂ) = !![I, 0; 0, -I] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Zg]
  rcases PI_cases hc with rfl | rfl | rfl | rfl
  · exact ⟨0, by rw [pow_zero]; ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  · exact ⟨1, by rw [pow_one, hI, Complex.inv_I]⟩
  · refine ⟨2, ?_⟩
    rw [hI, sq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨3, ?_⟩
    rw [hI, pow_succ, sq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma clearI {N : ℕ} : ∀ a b : Fin N, a ≠ b → ∀ c, PI c →
    diagonal (fun j => if j = a then c else if j = b then c⁻¹ else 1) ∈
      Submonoid.closure (TI N) := by
  intro a b h c hc
  obtain ⟨k, hk⟩ := iZ_pow_mat c hc
  rw [← mL_diag_pair c c⁻¹ h, hk, mL_pow]
  exact Submonoid.pow_mem _ (Submonoid.subset_closure
    (show multiLevel (I • Zg) (pair a b h) ∈ TI N from ⟨I • Zg, by simp [WsI], a, b, h, rfl⟩)) k

lemma X_gate_mem_gatesWS : (⟨1, X⟩ : Gate) ∈ gatesWS := by simp [gatesWS]

lemma XZ_eq_iZ_iX : X * Zg = I • Zg * (I • X) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [X, Zg, Matrix.mul_apply, Fin.sum_univ_two]

lemma ZX_eq_iX_iZ : Zg * X = I • X * (I • Zg) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [X, Zg, Matrix.mul_apply, Fin.sum_univ_two]

/-- Appendix A.2 on all pairs of levels: iX, iZ, ωSH and ωHS on c + 3 ≥ 3 qubits. -/
lemma TI_mem (c : ℕ) : ∀ t ∈ TI (2 ^ (c + 3)), t ∈ circuitMatrices gatesWS (c + 3) := by
  rintro t ⟨W, hW, p, q, h, rfl⟩
  have hC : ∀ W ∈ WsI, ctrl (c + 2) (m := 1) W ∈ circuitMatrices gatesWS (c + 2 + 1) := by
    intro W hW
    simp only [WsI, Set.mem_insert_iff, Set.mem_singleton_iff] at hW
    rcases hW with rfl | rfl | rfl | rfl
    exacts [ctrl_iX_mem (c + 2), ctrl_iZ_mem (c + 2), ctrl_wSH_mem c, ctrl_wHS_mem c]
  have hXZ : ctrl (c + 2) (m := 1) (X * Zg) ∈ circuitMatrices gatesWS (c + 2 + 1) := by
    rw [XZ_eq_iZ_iX, ctrl_mul']
    exact mul_mem_circuitMatrices (ctrl_iZ_mem (c + 2)) (ctrl_iX_mem (c + 2))
  have hZX : ctrl (c + 2) (m := 1) (Zg * X) ∈ circuitMatrices gatesWS (c + 2 + 1) := by
    rw [ZX_eq_iX_iZ, ctrl_mul']
    exact mul_mem_circuitMatrices (ctrl_iX_mem (c + 2)) (ctrl_iZ_mem (c + 2))
  exact twoLevel_of_hamming_one (k := c + 2) W (-1) (by norm_num)
    (fun u v huv hd => twoLevel_hamming_one X_gate_mem_gatesWS W (hC W hW) huv hd)
    (fun u v huv hd => by
      rw [negOne_ofNat_mat]; exact twoLevel_hamming_one X_gate_mem_gatesWS _ hXZ huv hd)
    (fun u v huv hd => by
      rw [negOne_ofNat_mat']; exact twoLevel_hamming_one X_gate_mem_gatesWS _ hZX huv hd)
    (pair p q h)

/-- Corollary 5.28. -/
theorem cor_5_28_sol (n : ℕ) (hn : 4 ≤ n)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hV : V ∈ unitaryOver DI n) :
    RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, omegaH⟩, ⟨1, S⟩} n 0 V ↔ V.det = 1 := by
  rw [representsClean_zero_iff]
  constructor
  · rintro ⟨-, hc⟩
    exact det_circuit (· = 1) rfl (fun x y hx hy => by rw [hx, hy, one_mul])
      (det_placed_gatesWS hn) V hc
  · intro hdet
    refine ⟨hV.1, ?_⟩
    obtain ⟨c, rfl⟩ : ∃ c, n = c + 3 := ⟨n - 3, by omega⟩
    obtain ⟨f, hf, t, ht, rfl⟩ := push_diagonals PI_one PI_mul PI_inv PI_ne conjI genI
      (fun _ hg => generatorsDI_order hg)
      (exact_synthesis generatorsDI_genFamily generatorsDI_column _ V hV.1 hV.2)
    have htc : t ∈ circuitMatrices gatesWS (c + 3) := closure_sub_circ (TI_mem c) ht
    have hdt : t.det = 1 := det_circuit (· = 1) rfl (fun x y hx hy => by rw [hx, hy, one_mul])
      (det_placed_gatesWS hn) t htc
    rw [det_mul, hdt, mul_one, det_diagonal] at hdet
    exact mul_mem_circuitMatrices
      (closure_sub_circ (TI_mem c) (diagonal_mem_closure (by positivity) clearI hf hdet)) htc

end AFI


/-! ## §1, ancilla-free Corollary -/

section Intro

lemma gatesF_matIn : ∀ g ∈ gatesF, MatIn DISqrt2ring g.2 := by
  intro g hg
  simp only [gatesF, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl
  exacts [MatIn_X, MatIn_CX, MatIn_CCX, F_DISqrt2]

lemma gatesWS_matIn : ∀ g ∈ gatesWS, MatIn DIring g.2 := by
  intro g hg
  simp only [gatesWS, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl
  exacts [MatIn_X, MatIn_CX, MatIn_CCX, omegaH_DI, MatIn_S_DI]

/-- §1, Corollary, ancilla-free part, item (i), n ≥ 4: Corollary 5.22 with ℤ[1/i√2] = D[i√2]. -/
theorem cor_intro_anc_free_i_sol (n : ℕ) (hn : 4 ≤ n)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, F⟩} n 0 V ↔
      V ∈ unitaryOver ZinvISqrt2 n ∧ V.det = 1 := by
  rw [ZinvISqrt2_eq]
  constructor
  · intro h
    have hU := unitaryOver_of_represents (R := DISqrt2ring) gatesF_matIn h
    exact ⟨hU, (cor_5_22_sol n hn V hU).1 h⟩
  · rintro ⟨hU, hd⟩
    exact (cor_5_22_sol n hn V hU).2 hd

/-- §1, Corollary, ancilla-free part, item (ii), n ≥ 4: Corollary 5.28 with ℤ[1/2, i] = D[i]. -/
theorem cor_intro_anc_free_ii_sol (n : ℕ) (hn : 4 ≤ n)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, omegaH⟩, ⟨1, S⟩} n 0 V ↔
      V ∈ unitaryOver ZhalfI n ∧ V.det = 1 := by
  rw [ZhalfI_eq]
  constructor
  · intro h
    have hU := unitaryOver_of_represents (R := DIring) gatesWS_matIn h
    exact ⟨hU, (cor_5_28_sol n hn V hU).1 h⟩
  · rintro ⟨hU, hd⟩
    exact (cor_5_28_sol n hn V hU).2 hd

/-- A gate of G is a circuit on its own wires. -/
lemma gate_mem {G : Set Gate} {k : ℕ} {g : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ}
    (hg : (⟨k, g⟩ : Gate) ∈ G) : g ∈ circuitMatrices G k := by
  have := placed_mem_circuitMatrices hg (Function.Embedding.refl (Fin k))
  rwa [placed_refl] at this

/-- Every two-level W, from CᵏW and CᵏX on k + 1 wires (conjugating by two-level X). -/
lemma allLevels_X {G : Set Gate} {k : ℕ} (hXg : (⟨1, X⟩ : Gate) ∈ G)
    (hCX : ctrl k (m := 1) X ∈ circuitMatrices G (k + 1)) {W : Matrix (Fin 2) (Fin 2) ℂ}
    (hW : ctrl k (m := 1) W ∈ circuitMatrices G (k + 1)) :
    ∀ a : Fin 2 ↪ Fin (2 ^ (k + 1)), multiLevel W a ∈ circuitMatrices G (k + 1) :=
  twoLevel_of_hamming_one W 1 (by norm_num)
    (fun _ _ huv hd => twoLevel_hamming_one hXg W hW huv hd)
    (fun _ _ huv hd => twoLevel_hamming_one hXg X hCX huv hd)
    (fun _ _ huv hd => twoLevel_hamming_one hXg X hCX huv hd)

/-- A one-level phase is a two-level diag(1, c). -/
lemma mL_one_level_eq_pair {N : ℕ} (c : ℂ) (a : Fin 1 ↪ Fin N) {b : Fin N} (hb : b ≠ a 0) :
    multiLevel !![c] a = multiLevel !![1, 0; 0, c] (pair b (a 0) hb) := by
  rw [mL_one_level, mL_diag_pair]
  congr 1
  funext j
  by_cases hj : j = a 0
  · subst hj; simp [Ne.symm hb]
  · by_cases hjb : j = b
    · subst hjb; simp [hj]
    · simp [hj, hjb]

lemma exists_ne_fin {N : ℕ} (hN : 2 ≤ N) (a : Fin N) : ∃ b : Fin N, b ≠ a := by
  by_cases h : (a : ℕ) = 0
  · exact ⟨⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
  · exact ⟨⟨0, by omega⟩, fun e => h (by rw [← e])⟩

/-- Synthesis gives a circuit once every generator (of finite order) is a circuit. -/
lemma mem_of_synth {w : ℕ} {G : Set Gate} {gens : Set (Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ)}
    (hgen : ∀ g ∈ gens, g ∈ circuitMatrices G w) (hord : ∀ g ∈ gens, ∃ e, g ^ (e + 1) = 1)
    {V : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ}
    (hsyn : ∃ Gs : List (Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ),
      (∀ g ∈ Gs, g ∈ gens) ∧ Gs.prod * V = 1) : V ∈ circuitMatrices G w := by
  obtain ⟨Gs, hGs, hprod⟩ := hsyn
  have key : ∀ Gs : List (Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ), (∀ g ∈ Gs, g ∈ gens) →
      Gs.prod * V ∈ circuitMatrices G w → V ∈ circuitMatrices G w := by
    intro Gs
    induction Gs with
    | nil => intro _ h; simpa using h
    | cons g L ih =>
      intro hL h
      obtain ⟨e, he⟩ := hord g (hL g List.mem_cons_self)
      apply ih (fun g' hg' => hL g' (List.mem_cons_of_mem _ hg'))
      have h' := mul_mem_circuitMatrices
        (pow_mem_circuitMatrices (hgen g (hL g List.mem_cons_self)) e) h
      rwa [List.prod_cons, mul_assoc, ← mul_assoc (g ^ e), ← pow_succ, he, one_mul] at h'
  exact key Gs hGs (by rw [hprod]; exact one_mem_circuitMatrices G w)

/-- Cᵏ X, Cᵏ Z and Cᵏ F over {X, CX, CCX, F} without ancillas, for k ≤ 2. -/
lemma ctrl_small_gatesF (k : ℕ) (hk : k ≤ 2) :
    ctrl k (m := 1) X ∈ circuitMatrices gatesF (k + 1) ∧
    ctrl k (m := 1) Zg ∈ circuitMatrices gatesF (k + 1) ∧
    ctrl k (m := 1) F ∈ circuitMatrices gatesF (k + 1) := by
  interval_cases k
  · refine ⟨?_, ?_, ?_⟩ <;> rw [ctrl_zero_eq_placed]
    exacts [X_mem_gatesF _, Zg_mem_gatesF _, F_mem_gatesF' _]
  · refine ⟨?_, czF_mem, cfF_mem⟩
    rw [ctrl1_X]; exact gate_mem (by simp [gatesF])
  · have hX : ctrl 2 (m := 1) X ∈ circuitMatrices gatesF (2 + 1) := by
      rw [← CCX_eq_ctrl]; exact gate_mem (by simp [gatesF])
    have hZ : ctrl 2 (m := 1) Zg ∈ circuitMatrices gatesF (2 + 1) := by
      have := ctrlZ_mem_gatesF (Function.Embedding.refl (Fin (2 + 1)))
        (by rw [placed_refl]; exact hX)
      rwa [placed_refl] at this
    refine ⟨hX, hZ, ?_⟩
    rw [show F = Zg * (Zg * F) by rw [← mul_assoc, Zg_mul_Zg, one_mul], ctrl_mul']
    exact mul_mem_circuitMatrices hZ (ctrl_ZF_mem 0)

/-- §1, Corollary, last sentence, item (i) with 1 ≤ n ≤ 3. The paper gives no proof. -/
theorem cor_intro_anc_free_i_small_sol (n : ℕ) (hn1 : 1 ≤ n) (hn : n < 4)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, F⟩} n 0 V ↔
      V ∈ unitaryOver ZinvISqrt2 n := by
  rw [ZinvISqrt2_eq]
  refine ⟨fun h => unitaryOver_of_represents (R := DISqrt2ring) gatesF_matIn h, fun hU => ?_⟩
  rw [representsClean_zero_iff]
  refine ⟨hV, ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨hX, hZ, hF⟩ := ctrl_small_gatesF k (by omega)
  have hXg : (⟨1, X⟩ : Gate) ∈ gatesF := by simp [gatesF]
  have h2 : 2 ≤ 2 ^ (k + 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine mem_of_synth (fun g hg => ?_) (fun _ hg => generatorsDISqrt2_order hg)
    (exact_synthesis generatorsDISqrt2_genFamily generatorsDISqrt2_column _ V hU.1 hU.2)
  rcases hg with (⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩
  · obtain ⟨b, hb⟩ := exists_ne_fin h2 (a 0)
    show multiLevel negOne a ∈ _
    rw [show negOne = !![-1] from rfl, mL_one_level_eq_pair (-1) a hb,
      show (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) = Zg from rfl]
    exact allLevels_X hXg hX hZ _
  · exact allLevels_X hXg hX hX a
  · exact allLevels_X hXg hX hF a

/-- §1, Corollary, last sentence, item (ii) with n = 1. The paper gives no proof. -/
theorem cor_intro_anc_free_ii_one_sol (n : ℕ) (hn : n = 1)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, omegaH⟩, ⟨1, S⟩} n 0 V ↔
      V ∈ unitaryOver ZhalfI n := by
  subst hn
  rw [ZhalfI_eq]
  refine ⟨fun h => unitaryOver_of_represents (R := DIring) gatesWS_matIn h, fun hU => ?_⟩
  rw [representsClean_zero_iff]
  refine ⟨hV, ?_⟩
  have hXg : (⟨1, X⟩ : Gate) ∈ gatesWS := by simp [gatesWS]
  have h0 : ∀ W : Matrix (Fin 2) (Fin 2) ℂ, (⟨1, W⟩ : Gate) ∈ gatesWS →
      ctrl 0 (m := 1) W ∈ circuitMatrices gatesWS (0 + 1) := fun W hW => by
    rw [ctrl_zero_eq_placed]; exact placed_mem_circuitMatrices hW _
  have hX := h0 X hXg
  refine mem_of_synth (fun g hg => ?_) (fun _ hg => generatorsDI_order hg)
    (exact_synthesis generatorsDI_genFamily generatorsDI_column _ V hU.1 hU.2)
  rcases hg with (⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩
  · obtain ⟨b, hb⟩ := exists_ne_fin (le_refl 2) (a 0)
    show multiLevel iGate a ∈ _
    rw [show iGate = !![Complex.I] from rfl, mL_one_level_eq_pair Complex.I a hb,
      show (!![1, 0; 0, Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) = S from rfl]
    exact allLevels_X (k := 0) hXg hX (h0 S (by simp [gatesWS])) _
  · exact allLevels_X (k := 0) hXg hX hX a
  · exact allLevels_X (k := 0) hXg hX (h0 omegaH (by simp [gatesWS])) a

/-- §1, Corollary, last sentence: false for item (ii) with n = 2 and n = 3. -/
theorem cor_intro_anc_free_ii_counter_sol (n : ℕ) (hn : n = 2 ∨ n = 3) :
    Matrix.diagonal (fun j : Fin (2 ^ n) => if (j : ℕ) = 0 then Complex.I else 1) ∈
        unitaryOver ZhalfI n ∧
      ¬ RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, omegaH⟩, ⟨1, S⟩} n 0
        (Matrix.diagonal (fun j : Fin (2 ^ n) => if (j : ℕ) = 0 then Complex.I else 1)) := by
  have hpos : 0 < 2 ^ n := by positivity
  have hprod : ∏ j : Fin (2 ^ n), (if (j : ℕ) = 0 then Complex.I else 1) = Complex.I := by
    rw [Finset.prod_eq_single ⟨0, hpos⟩ (fun j _ hj => if_neg (fun h => hj (Fin.ext h)))
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
  refine ⟨⟨?_, fun i j => ?_⟩, fun h => ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext j
    try simp only [Pi.star_apply]
    by_cases hj : (j : ℕ) = 0
    · rw [if_pos hj]; simp [Complex.ext_iff]
    · rw [if_neg hj]; simp
  · rw [ZhalfI_eq, Matrix.diagonal_apply]
    split_ifs
    · exact I_mem_DIring
    · exact DIring.one_mem
    · exact DIring.zero_mem
  · rw [representsClean_zero_iff] at h
    have := det_circuit (fun x => x ^ 2 = 1) (one_pow 2)
      (fun x y hx hy => by rw [mul_pow, hx, hy, one_mul])
      (det_sq_placed_gatesWS (by omega)) _ h.2
    rw [det_diagonal, hprod, Complex.I_sq] at this
    norm_num at this

end Intro

end Sol
