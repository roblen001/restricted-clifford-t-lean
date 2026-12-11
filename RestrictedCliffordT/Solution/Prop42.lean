import RestrictedCliffordT.Solution.Controlled

/-!
# §4: Proposition 4.2 (machine-checked)

CⁿW from CW, with one clean ancilla, over {X, CX, CCX} ∪ G. E3 (`BBC95`) gives the CᵏX gates.

* n = 1: CW itself, with the clean ancilla as its dirty ancilla (the paper's argument).
* n ≥ 2 and m ≥ 1: the paper's circuit CⁿX · CW · CⁿX, where CⁿX goes from the n controls to
  the ancilla and uses one of W's wires as its dirty ancilla.
* n ≥ 2 and m = 0: for n ≥ 3 the paper's circuit has no wire left for CⁿX's dirty ancilla
  (see FINDINGS.md, I3); for n = 2 it works, as CⁿX is CCX. For every n ≥ 2 we use
  U₁ · U₂ · U₁ · P · U₁ · U₂ · U₁ instead, with U₁ = Cⁿ⁻¹X (controls 0, …, n − 2, target the
  ancilla; wire n − 1 is its dirty ancilla), U₂ = CCX (controls the ancilla and wire n − 1,
  target wire 0) and P = CW on the ancilla.
-/

open Matrix

namespace Sol

/-- From the hypothesis of Proposition 4.2: CW placed on any 1 + m wires of a larger circuit is
a circuit (some other wire serves as its dirty ancilla). -/
lemma ctrl1_mem {G : Set Gate} {m : ℕ} {W : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    (hCW : ∃ k ≤ 1, RepresentsDirty G (1 + m) k (ctrl 1 W)) {w : ℕ} (hw : 1 + m < w)
    (b : Fin (1 + m) ↪ Fin w) : placed (ctrl 1 W) b ∈ circuitMatrices G w := by
  obtain ⟨k, hk, h⟩ := hCW
  have hD := placed_mem_of_representsDirty h
  interval_cases k
  · have hb : (Fin.castAddEmb 0).trans b = b :=
      Function.Embedding.ext fun s => congrArg b (Fin.ext rfl)
    rw [← hb, ← placed_placed]
    exact placed_mem_of_mem hD _
  · obtain ⟨t, ht⟩ : ∃ t, t ∉ Set.range b := by
      by_contra hall
      push Not at hall
      have := Fintype.card_le_of_surjective b (fun t => hall t)
      simp only [Fintype.card_fin] at this
      omega
    rw [← castAddEmb_trans_snocEmb b t ht, ← placed_placed]
    exact placed_mem_of_mem hD _

/-! ## The case m = 0 -/

section MZero

variable {G : Set Gate} {W : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ}

/-- The entry λ of a 1 × 1 matrix W. -/
noncomputable def phase0 (W : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ) : ℂ :=
  W ⟨0, by norm_num⟩ ⟨0, by norm_num⟩

/-- CⁿW for a 1 × 1 matrix W: diagonal, with λ at the all-ones string. -/
lemma bv_ctrl_zero (n : ℕ) (W : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ)
    (u v : Fin (n + 0) → Fin 2) :
    bv (ctrl n W) u v =
      if u = v then (if ∀ t, v t = 1 then phase0 W else 1) else 0 := by
  rw [bv_ctrl]
  have hW : ∀ p q : Fin (2 ^ 0), W p q = phase0 W := by
    intro p q
    have hp := p.isLt
    have hq := q.isLt
    simp only [pow_zero] at hp hq
    unfold phase0
    congr 1 <;> apply Fin.ext <;> simp
  change (if (∀ t, u t = 1) ∧ (∀ t, v t = 1) then _ else _) = _
  by_cases hu : ∀ t, u t = 1 <;> by_cases hv : ∀ t, v t = 1
  · have : u = v := funext fun t => by rw [hu t, hv t]
    rw [ite_eq_left ⟨hu, hv⟩, hW, ite_eq_left this, ite_eq_left hv]
  · have : u ≠ v := fun h => hv (h ▸ hu)
    rw [ite_eq_right (fun h => hv h.2), ite_eq_right this, ite_eq_right this]
  · have : u ≠ v := fun h => hu (h ▸ hv)
    rw [ite_eq_right (fun h => hu h.1), ite_eq_right this, ite_eq_right this]
  · rw [ite_eq_right (fun h => hu h.1)]
    by_cases h : u = v
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_right hv]
    · rw [ite_eq_right h, ite_eq_right h]

/-- CⁿW (m = 0) placed on any wires: the phase λ on the basis strings whose bits there are
all 1. -/
lemma placed_ctrl_zero_mulVec {n w : ℕ} (W : Matrix (Fin (2 ^ 0)) (Fin (2 ^ 0)) ℂ)
    (a : Fin (n + 0) ↪ Fin w) (y : Fin w → Fin 2) :
    placed (ctrl n W) a *ᵥ bvec y =
      (if ∀ t, y (a t) = 1 then phase0 W else 1) • bvec y := by
  rw [placed_mulVec_bvec _ a id (fun v => if ∀ t, v t = 1 then phase0 W else 1)
    (fun u v => by rw [bv_ctrl_zero]; rfl), id, merge_self]
  rfl

/-- The bit computation: starting with the ancilla at 0, after U₁, U₂, U₁ the ancilla is 1
exactly when all data bits are 1. -/
lemma sim (k : ℕ) (hk : 1 ≤ k) (y : Fin (k + 1 + 0 + 1) → Fin 2)
    (h0 : y (Fin.last (k + 1 + 0)) = 0)
    (a1 : Fin (k + 1) ↪ Fin (k + 1 + 0 + 1)) (a2 : Fin (2 + 1) ↪ Fin (k + 1 + 0 + 1))
    (ha1c : ∀ s, a1 (Fin.castSucc s) = ⟨s, by omega⟩)
    (ha1l : a1 (Fin.last k) = Fin.last (k + 1 + 0))
    (ha2c0 : a2 (Fin.castSucc 0) = Fin.last (k + 1 + 0))
    (ha2c1 : a2 (Fin.castSucc 1) = ⟨k, by omega⟩)
    (ha2l : a2 (Fin.last 2) = ⟨0, by omega⟩) :
    stepX a1 (stepX a2 (stepX a1 y)) (Fin.last (k + 1 + 0)) = 1 ↔
      ∀ t : Fin (k + 1), y (Fin.castAdd 1 t) = 1 := by
  set anc : Fin (k + 1 + 0 + 1) := Fin.last (k + 1 + 0)
  set wk : Fin (k + 1 + 0 + 1) := ⟨k, by omega⟩
  set w0 : Fin (k + 1 + 0 + 1) := ⟨0, by omega⟩
  have hak : anc ≠ wk := fun h => by simpa [anc, wk] using congrArg Fin.val h
  have ha0 : anc ≠ w0 := fun h => by simp [anc, w0] at h
  have hlow : ∀ s : Fin k, (⟨s, by omega⟩ : Fin (k + 1 + 0 + 1)) ≠ anc := fun s h => by
    have := congrArg Fin.val h
    simp [anc] at this
    omega
  have hRHS : (∀ t : Fin (k + 1), y (Fin.castAdd 1 t) = 1) ↔
      (∀ s : Fin k, y ⟨s, by omega⟩ = 1) ∧ y wk = 1 := by
    constructor
    · intro h
      refine ⟨fun s => ?_, ?_⟩
      · simpa using h ⟨s, by omega⟩
      · simpa using h ⟨k, by omega⟩
    · rintro ⟨h1, h2⟩ t
      by_cases ht : (t : ℕ) < k
      · have : Fin.castAdd 1 t = ⟨t, by omega⟩ := Fin.ext (by simp)
        rw [this]
        exact h1 ⟨t, ht⟩
      · have : Fin.castAdd 1 t = wk := Fin.ext (by simp [wk]; omega)
        rw [this]
        exact h2
  rw [hRHS]
  by_cases hA : ∀ s : Fin k, y ⟨s, by omega⟩ = 1
  · have e1 : stepX a1 y = Function.update y anc 1 := by
      rw [stepX_pos a1 (fun t => by rw [ha1c]; exact hA t), ha1l, h0, zero_add]
    by_cases hK : y wk = 1
    · have hy0 : y w0 = 1 := hA ⟨0, hk⟩
      have e2 : stepX a2 (Function.update y anc 1) =
          Function.update (Function.update y anc 1) w0 0 := by
        rw [stepX_pos a2 (Fin.forall_fin_two.2 ⟨by rw [ha2c0, Function.update_self],
          by rw [ha2c1, Function.update_of_ne hak.symm]; exact hK⟩), ha2l,
          Function.update_of_ne ha0.symm, hy0]
        rfl
      have e3 : stepX a1 (Function.update (Function.update y anc 1) w0 0) =
          Function.update (Function.update y anc 1) w0 0 := by
        refine stepX_neg a1 (fun h => ?_)
        have h' := h ⟨0, hk⟩
        rw [ha1c] at h'
        change (Function.update (Function.update y anc 1) w0 0) w0 = 1 at h'
        rw [Function.update_self] at h'
        exact absurd h' (by decide)
      rw [e1, e2, e3, Function.update_of_ne ha0, Function.update_self]
      exact ⟨fun _ => ⟨hA, hK⟩, fun _ => rfl⟩
    · have e2 : stepX a2 (Function.update y anc 1) = Function.update y anc 1 := by
        refine stepX_neg a2 (fun h => hK ?_)
        have h' := h 1
        rwa [ha2c1, Function.update_of_ne hak.symm] at h'
      have e3 : stepX a1 (Function.update y anc 1) =
          Function.update (Function.update y anc 1) anc 0 := by
        rw [stepX_pos a1 (fun t => by rw [ha1c, Function.update_of_ne (hlow t)]; exact hA t),
          ha1l, Function.update_self]
        rfl
      rw [e1, e2, e3, Function.update_self]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h.2 hK⟩
  · have e1 : stepX a1 y = y := stepX_neg a1 (fun h => hA (fun s => by
      have h' := h s
      rwa [ha1c] at h'))
    have e2 : stepX a2 y = y := by
      refine stepX_neg a2 (fun h => ?_)
      have h' := h 0
      rw [ha2c0, h0] at h'
      exact absurd h' (by decide)
    rw [e1, e2, e1, h0]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h.1 hA⟩

/-- Proposition 4.2 for m = 0 and n ≥ 2, with the circuit U₁ · U₂ · U₁ · P · U₁ · U₂ · U₁. -/
theorem clean_ctrl_zero (hBBC : BBC95) (hG : toffoliGates ⊆ G)
    (hCW : ∃ k ≤ 1, RepresentsDirty G (1 + 0) k (ctrl 1 W)) (n : ℕ) (hn : 2 ≤ n) :
    ∃ D ∈ circuitMatrices G (n + 0 + 1), CleanFor D (ctrl n W) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  set anc : Fin (k + 1 + 0 + 1) := Fin.last (k + 1 + 0)
  set wk : Fin (k + 1 + 0 + 1) := ⟨k, by omega⟩
  set w0 : Fin (k + 1 + 0 + 1) := ⟨0, by omega⟩
  have hanc1 : anc ∉ Set.range (lowEmb (k := k) (w := k + 1 + 0 + 1) (by omega)) := by
    rintro ⟨s, hs⟩
    have := congrArg Fin.val hs
    simp [anc] at this
    omega
  let a1 := snocEmb (lowEmb (k := k) (w := k + 1 + 0 + 1) (by omega)) anc hanc1
  have hak : anc ≠ wk := fun h => by simpa [anc, wk] using congrArg Fin.val h
  have hw0 : w0 ∉ Set.range (pair anc wk hak) := by
    rintro ⟨s, hs⟩
    fin_cases s
    · simp [anc, w0] at hs
    · have := congrArg Fin.val hs
      simp [wk, w0] at this
      omega
  let a2 := snocEmb (pair anc wk hak) w0 hw0
  have hwk1 : wk ∉ Set.range a1 := by
    rintro ⟨s, hs⟩
    induction s using Fin.lastCases with
    | last => exact hak (by simpa [a1] using hs)
    | cast s =>
      have := congrArg Fin.val hs
      simp [a1, wk] at this
      omega
  let U1 := placed (ctrl k (m := 1) X) a1
  let U2 := placed (ctrl 2 (m := 1) X) a2
  let P := placed (ctrl 1 W) (pt anc)
  have hU1 : U1 ∈ circuitMatrices G (k + 1 + 0 + 1) :=
    circuitMatrices_mono hG (ctrlX_mem hBBC a1 hwk1)
  have hU2 : U2 ∈ circuitMatrices G (k + 1 + 0 + 1) := by
    have : (⟨3, CCX⟩ : Gate) ∈ G := hG (by simp [toffoliGates])
    simp only [U2, ← CCX_eq_ctrl]
    exact placed_mem_circuitMatrices this a2
  have hP : P ∈ circuitMatrices G (k + 1 + 0 + 1) := ctrl1_mem hCW (by omega) _
  refine ⟨U1 * U2 * U1 * P * U1 * U2 * U1, ?_, ?_⟩
  · repeat' apply mul_mem_circuitMatrices
    all_goals assumption
  refine cleanFor_of_bvec (fun y hy0 => ?_)
  simp only [← mulVec_mulVec, U1, U2, P, placed_ctrlX_mulVec, placed_ctrl_zero_mulVec,
    mulVec_smul, stepX_stepX]
  have hsim := sim k hk y hy0 a1 a2 (fun s => by rw [snocEmb_castSucc]; rfl)
    (snocEmb_last _ _ _) (by rw [snocEmb_castSucc]; rfl) (by rw [snocEmb_castSucc]; rfl)
    (snocEmb_last _ _ _)
  have hall : (∀ t : Fin (1 + 0), stepX a1 (stepX a2 (stepX a1 y)) (pt anc t) = 1) ↔
      stepX a1 (stepX a2 (stepX a1 y)) anc = 1 := ⟨fun h => h 0, fun h _ => h⟩
  have htgt : (∀ t : Fin (k + 1 + 0), y (Fin.castAddEmb 1 t) = 1) ↔
      ∀ t : Fin (k + 1), y (Fin.castAdd 1 t) = 1 := Iff.rfl
  exact congrArg (· • bvec y) (if_congr (hall.trans (hsim.trans htgt.symm)) rfl rfl)

end MZero

/-! ## The case m ≥ 1 (the paper's circuit) -/

section MPos

/-- The wires of CW in the paper's circuit: its control on the ancilla (wire n + m), its other
m wires on W's wires n, …, n + m − 1. -/
def cwEmb (n m : ℕ) : Fin (1 + m) ↪ Fin (n + m + 1) :=
  ⟨fun i => if (i : ℕ) = 0 then Fin.last (n + m) else ⟨n + i - 1, by have := i.isLt; omega⟩, by
    intro i j h
    have hv := congrArg Fin.val h
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    dsimp only at hv
    split_ifs at hv <;> simp only [Fin.val_last] at hv <;> omega⟩

lemma cwEmb_val {n m : ℕ} (i : Fin (1 + m)) :
    ((cwEmb n m i : Fin (n + m + 1)) : ℕ) = if (i : ℕ) = 0 then n + m else n + i - 1 := by
  by_cases h : i = 0 <;> simp [cwEmb, h]

lemma cwEmb_zero {n m : ℕ} : cwEmb n m (Fin.castAdd m 0) = Fin.last (n + m) :=
  Fin.ext (by rw [cwEmb_val]; simp)

lemma cwEmb_natAdd {n m : ℕ} (j : Fin m) :
    cwEmb n m (Fin.natAdd 1 j) = Fin.castAdd 1 (Fin.natAdd n j) := by
  apply Fin.ext
  rw [cwEmb_val, ite_eq_right (by simp)]
  simp only [Fin.val_natAdd, Fin.val_castAdd]
  omega

/-- Outside CW's wires are exactly the n control wires. -/
lemma agreeOff_cwEmb {n m : ℕ} (p q : Fin (n + m + 1) → Fin 2) :
    AgreeOff (cwEmb n m) p q ↔
      ∀ t : Fin n, p (Fin.castAdd 1 (Fin.castAdd m t)) = q (Fin.castAdd 1 (Fin.castAdd m t)) := by
  constructor
  · intro h t
    apply h
    rintro ⟨i, hi⟩
    have hv := congrArg Fin.val hi
    rw [cwEmb_val] at hv
    simp only [Fin.val_castAdd] at hv
    have := t.isLt
    split_ifs at hv <;> omega
  · intro h i hi
    have hlt : (i : ℕ) < n := by
      by_contra hge
      apply hi
      have := i.isLt
      by_cases hl : (i : ℕ) = n + m
      · exact ⟨⟨0, by omega⟩, Fin.ext (by rw [cwEmb_val, ite_eq_left rfl]; exact hl.symm)⟩
      · refine ⟨⟨i - n + 1, by omega⟩, Fin.ext ?_⟩
        rw [cwEmb_val, ite_eq_right (by simp only; omega)]
        simp only
        omega
    have he : i = Fin.castAdd 1 (Fin.castAdd m ⟨i, hlt⟩) := Fin.ext (by simp)
    rw [he]
    exact h _

lemma comp_cwEmb_eq {n m : ℕ} (p q : Fin (n + m + 1) → Fin 2) :
    p ∘ cwEmb n m = q ∘ cwEmb n m ↔
      p (Fin.last (n + m)) = q (Fin.last (n + m)) ∧
        ∀ j : Fin m, p (Fin.castAdd 1 (Fin.natAdd n j)) = q (Fin.castAdd 1 (Fin.natAdd n j)) := by
  constructor
  · intro h
    refine ⟨?_, fun j => ?_⟩
    · have := congrFun h (Fin.castAdd m 0)
      simpa only [Function.comp_apply, cwEmb_zero] using this
    · have := congrFun h (Fin.natAdd 1 j)
      simpa only [Function.comp_apply, cwEmb_natAdd] using this
  · rintro ⟨h0, h1⟩
    funext i
    induction i using Fin.addCases with
    | left s =>
      have hs : s = 0 := Fin.ext (by have := s.isLt; omega)
      subst hs
      simp only [Function.comp_apply, cwEmb_zero, h0]
    | right j => simp only [Function.comp_apply, cwEmb_natAdd, h1]

lemma comp_castAdd_eq {n m : ℕ} (p q : Fin (n + m + 1) → Fin 2) :
    p ∘ Fin.castAdd 1 = q ∘ Fin.castAdd 1 ↔
      (∀ t : Fin n, p (Fin.castAdd 1 (Fin.castAdd m t)) = q (Fin.castAdd 1 (Fin.castAdd m t))) ∧
        ∀ j : Fin m, p (Fin.castAdd 1 (Fin.natAdd n j)) = q (Fin.castAdd 1 (Fin.natAdd n j)) := by
  constructor
  · intro h
    exact ⟨fun t => congrFun h (Fin.castAdd m t), fun j => congrFun h (Fin.natAdd n j)⟩
  · rintro ⟨h0, h1⟩
    funext i
    induction i using Fin.addCases with
    | left t => exact h0 t
    | right j => exact h1 j

/-- The n control wires. -/
def ctrlEmb (n m : ℕ) : Fin n ↪ Fin (n + m + 1) := (Fin.castAddEmb m).trans (Fin.castAddEmb 1)

lemma last_not_mem_range_ctrlEmb (n m : ℕ) : Fin.last (n + m) ∉ Set.range (ctrlEmb n m) := by
  rintro ⟨t, ht⟩
  have := congrArg Fin.val ht
  simp only [ctrlEmb, Function.Embedding.trans_apply, Fin.coe_castAddEmb, Fin.val_castAdd,
    Fin.val_last] at this
  omega

/-- The wires of CⁿX in the paper's circuit: the n controls, then the ancilla. -/
def a1Emb (n m : ℕ) : Fin (n + 1) ↪ Fin (n + m + 1) :=
  snocEmb (ctrlEmb n m) (Fin.last (n + m)) (last_not_mem_range_ctrlEmb n m)

lemma a1Emb_castSucc {n m : ℕ} (t : Fin n) :
    a1Emb n m (Fin.castSucc t) = Fin.castAdd 1 (Fin.castAdd m t) :=
  snocEmb_castSucc _ _ _ t

lemma a1Emb_last {n m : ℕ} : a1Emb n m (Fin.last n) = Fin.last (n + m) :=
  snocEmb_last _ _ _

lemma stepX_a1Emb_ctrl {n m : ℕ} (p : Fin (n + m + 1) → Fin 2) (t : Fin n) :
    stepX (a1Emb n m) p (Fin.castAdd 1 (Fin.castAdd m t)) = p (Fin.castAdd 1 (Fin.castAdd m t)) :=
  stepX_apply_of_ne _ _ (by
    rw [a1Emb_last]
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_last] at this
    omega)

lemma stepX_a1Emb_W {n m : ℕ} (p : Fin (n + m + 1) → Fin 2) (j : Fin m) :
    stepX (a1Emb n m) p (Fin.castAdd 1 (Fin.natAdd n j)) = p (Fin.castAdd 1 (Fin.natAdd n j)) :=
  stepX_apply_of_ne _ _ (by
    rw [a1Emb_last]
    intro h
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_last] at this
    omega)

lemma stepX_a1Emb_last {n m : ℕ} (p : Fin (n + m + 1) → Fin 2) :
    stepX (a1Emb n m) p (Fin.last (n + m)) =
      if ∀ t : Fin n, p (Fin.castAdd 1 (Fin.castAdd m t)) = 1 then p (Fin.last (n + m)) + 1
      else p (Fin.last (n + m)) := by
  unfold stepX
  simp only [a1Emb_castSucc, a1Emb_last]
  split_ifs <;> simp

/-- The entries of CⁿX · CW · CⁿX at basis strings whose ancilla bit is 0 are those of
CⁿW ⊗ I. -/
lemma bv_paper_circuit {n m : ℕ} (W : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
    (x y : Fin (n + m + 1) → Fin 2) (hy : y (Fin.last (n + m)) = 0) :
    bv (placed (ctrl 1 W) (cwEmb n m)) (stepX (a1Emb n m) x) (stepX (a1Emb n m) y) =
      bv (placed (ctrl n W) (Fin.castAddEmb 1)) x y := by
  have hW1 : ∀ p : Fin (n + m + 1) → Fin 2,
      (stepX (a1Emb n m) p ∘ cwEmb n m) ∘ Fin.natAdd 1 = (p ∘ Fin.castAdd 1) ∘ Fin.natAdd n :=
    fun p => by
      funext j
      simp only [Function.comp_apply, cwEmb_natAdd, stepX_a1Emb_W]
  have hC1 : ∀ p : Fin (n + m + 1) → Fin 2,
      (∀ t : Fin 1, (p ∘ cwEmb n m) (Fin.castAdd m t) = 1) ↔ p (Fin.last (n + m)) = 1 :=
    fun p => by
      constructor
      · intro h
        simpa only [Function.comp_apply, cwEmb_zero] using h 0
      · intro h t
        have ht : t = 0 := Fin.ext (by have := t.isLt; omega)
        subst ht
        simpa only [Function.comp_apply, cwEmb_zero] using h
  have hx1 : x (Fin.last (n + m)) ≠ 0 → x (Fin.last (n + m)) = 1 := by
    generalize x (Fin.last (n + m)) = b
    revert b
    decide
  by_cases hc : ∀ t : Fin n,
      x (Fin.castAdd 1 (Fin.castAdd m t)) = y (Fin.castAdd 1 (Fin.castAdd m t))
  · have hag : AgreeOff (cwEmb n m) (stepX (a1Emb n m) x) (stepX (a1Emb n m) y) :=
      (agreeOff_cwEmb _ _).2 (fun t => by rw [stepX_a1Emb_ctrl, stepX_a1Emb_ctrl, hc])
    rw [bv_placed_of_agree _ _ hag, bv_ctrl, hW1, hW1]
    simp only [hC1, comp_cwEmb_eq, stepX_a1Emb_W, stepX_a1Emb_last]
    have hCxy : (∀ t : Fin n, x (Fin.castAdd 1 (Fin.castAdd m t)) = 1) ↔
        ∀ t : Fin n, y (Fin.castAdd 1 (Fin.castAdd m t)) = 1 :=
      forall_congr' fun t => by rw [hc]
    by_cases hxa : x (Fin.last (n + m)) = 0
    · rw [bv_placed_of_agree _ _ ((agreeOff_castAddEmb _ _).2 (hxa.trans hy.symm)), bv_ctrl]
      simp only [Fin.coe_castAddEmb, Function.comp_apply, comp_castAdd_eq]
      by_cases hC : ∀ t : Fin n, y (Fin.castAdd 1 (Fin.castAdd m t)) = 1
      · simp [hC, hCxy.2 hC, hxa, hy]
      · simp [hC, hxa, hy, hc]
    · rw [bv_placed_of_not_agree _ _
        (fun h => hxa (((agreeOff_castAddEmb _ _).1 h).trans hy))]
      by_cases hC : ∀ t : Fin n, y (Fin.castAdd 1 (Fin.castAdd m t)) = 1
      · simp [hC, hCxy.2 hC, hx1 hxa, hy]
      · simp [hC, mt hCxy.1 hC, hx1 hxa, hy]
  · rw [bv_placed_of_not_agree _ _ (fun h => hc (fun t => by
      have := (agreeOff_cwEmb _ _).1 h t
      rwa [stepX_a1Emb_ctrl, stepX_a1Emb_ctrl] at this))]
    by_cases hag' : AgreeOff (Fin.castAddEmb 1) x y
    · rw [bv_placed_of_agree _ _ hag', bv_ctrl]
      simp only [Fin.coe_castAddEmb, Function.comp_apply, comp_castAdd_eq]
      rw [ite_eq_right (fun h => hc fun t => (h.1 t).trans (h.2 t).symm),
        ite_eq_right (fun h => hc h.1)]
    · rw [bv_placed_of_not_agree _ _ hag']

variable {G : Set Gate} {m : ℕ} {W : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}

/-- Proposition 4.2 for m ≥ 1, with the paper's circuit CⁿX · CW · CⁿX. -/
theorem clean_ctrl_pos (hBBC : BBC95) (hG : toffoliGates ⊆ G) (hm : 1 ≤ m)
    (hCW : ∃ k ≤ 1, RepresentsDirty G (1 + m) k (ctrl 1 W)) (n : ℕ) (hn : 1 ≤ n) :
    ∃ D ∈ circuitMatrices G (n + m + 1), CleanFor D (ctrl n W) := by
  -- CⁿX uses W's first wire as its dirty ancilla
  have hspare : Fin.castAdd 1 (Fin.natAdd n ⟨0, hm⟩) ∉ Set.range (a1Emb n m) := by
    rintro ⟨s, hs⟩
    induction s using Fin.lastCases with
    | last =>
      rw [a1Emb_last] at hs
      have := congrArg Fin.val hs
      simp only [Fin.val_last, Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    | cast t =>
      rw [a1Emb_castSucc] at hs
      have := congrArg Fin.val hs
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
  let V1 := placed (ctrl n (m := 1) X) (a1Emb n m)
  let V2 := placed (ctrl 1 W) (cwEmb n m)
  have hV1 : V1 ∈ circuitMatrices G (n + m + 1) :=
    circuitMatrices_mono hG (ctrlX_mem hBBC _ hspare)
  have hV2 : V2 ∈ circuitMatrices G (n + m + 1) := ctrl1_mem hCW (by omega) _
  refine ⟨V1 * V2 * V1, mul_mem_circuitMatrices (mul_mem_circuitMatrices hV1 hV2) hV1, ?_⟩
  refine cleanFor_of_bvec (fun y hy => mulVec_bvec_eq (fun x => ?_))
  rw [bv_mul_ctrlX, bv_ctrlX_mul]
  exact bv_paper_circuit W x y hy

end MPos

/-! ## Proposition 4.2 -/

theorem clean_ctrl {G : Set Gate} {m : ℕ} {W : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    (hBBC : BBC95) (hG : toffoliGates ⊆ G)
    (hCW : ∃ k ≤ 1, RepresentsDirty G (1 + m) k (ctrl 1 W)) (n : ℕ) (hn : 1 ≤ n) :
    ∃ D ∈ circuitMatrices G (n + m + 1), CleanFor D (ctrl n W) := by
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · -- n = 1: "CW can be implemented with a single dirty ancilla and thus also with a clean one"
    obtain rfl : n = 1 := by omega
    exact ⟨_, ctrl1_mem hCW (by omega) (Fin.castAddEmb 1), cleanFor_placed _⟩
  rcases m with _ | m
  · exact clean_ctrl_zero hBBC hG hCW n h2
  · exact clean_ctrl_pos hBBC hG (by omega) hCW n (by omega)

/-- Proposition 4.2 (p. 7). Let W be a 2^m × 2^m unitary matrix and let 𝒢 be a set of gates.
If CW can be exactly represented over {X, CX, CCX} ∪ 𝒢 using at most one dirty ancilla, then,
for any n ≥ 1, CⁿW can also be exactly represented over {X, CX, CCX} ∪ 𝒢. Moreover, a single
clean ancilla suffices. -/
theorem prop_4_2 (hBBC : BBC95) (G : Set Gate) (m : ℕ)
    (W : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (hW : W ∈ unitaryGroup (Fin (2 ^ m)) ℂ)
    (hCW : ∃ k ≤ 1, RepresentsDirty ({⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩} ∪ G) (1 + m) k (ctrl 1 W))
    (n : ℕ) (hn : 1 ≤ n) :
    (∃ k, RepresentsClean ({⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩} ∪ G) (n + m) k (ctrl n W)) ∧
      RepresentsClean ({⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩} ∪ G) (n + m) 1 (ctrl n W) := by
  obtain ⟨D, hD, hDW⟩ := clean_ctrl hBBC Set.subset_union_left hCW n hn
  have h := representsClean_of_cleanFor (ctrl_mem_unitaryGroup n hW) hD hDW
  exact ⟨⟨1, h⟩, h⟩

end Sol
