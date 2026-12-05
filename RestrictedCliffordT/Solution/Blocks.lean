import RestrictedCliffordT.Solution.Cor43

/-!
# Tools for the gate identities of §4 (machine-checked)

* gates on disjoint wires commute;
* matrices that keep the first n wires and act on the others by a matrix depending on their
  bits (`IsBlk`), which multiply blockwise. This turns each circuit identity of
  Propositions 4.4–4.9 into identities of small matrices, one for each value of the controls.
-/

open Matrix

namespace Sol

/-! ## Placed gates on disjoint wires -/

section Disjoint

variable {w : ℕ}

lemma placed_refl (g : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ) :
    placed g (Function.Embedding.refl (Fin w)) = g := by
  apply bv_ext
  intro x y
  rw [bv_placed_of_agree g _ (fun t ht => absurd ⟨t, rfl⟩ ht)]
  rfl

/-- The product of two gates on disjoint wires, entrywise. -/
lemma bv_placed_mul_placed {k l : ℕ} (g : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)
    (h : Matrix (Fin (2 ^ l)) (Fin (2 ^ l)) ℂ) (a : Fin k ↪ Fin w) (b : Fin l ↪ Fin w)
    (hab : ∀ s r, a s ≠ b r) (x y : Fin w → Fin 2) :
    bv (placed g a * placed h b) x y =
      if ∀ t, t ∉ Set.range a → t ∉ Set.range b → x t = y t then
        bv g (x ∘ a) (y ∘ a) * bv h (x ∘ b) (y ∘ b) else 0 := by
  rw [bv_mul, sum_agree a x _ (fun z hz => by rw [bv_placed_of_not_agree _ _ hz, zero_mul])]
  have hb : ∀ u, merge a u x ∘ b = x ∘ b := fun u => funext fun r =>
    merge_apply_of_not_mem a u x (by rintro ⟨s, hs⟩; exact hab s r hs)
  have key : ∀ u, AgreeOff b (merge a u x) y ↔
      (u = y ∘ a ∧ ∀ t, t ∉ Set.range a → t ∉ Set.range b → x t = y t) := by
    intro u
    constructor
    · intro hm
      refine ⟨funext fun s => ?_, fun t ha hbt => ?_⟩
      · have := hm (a s) (by rintro ⟨r, hr⟩; exact hab s r hr.symm)
        rwa [merge_apply_emb] at this
      · have := hm t hbt
        rwa [merge_apply_of_not_mem a u x ha] at this
    · rintro ⟨rfl, hxy⟩ t ht
      by_cases hta : t ∈ Set.range a
      · obtain ⟨s, rfl⟩ := hta
        rw [merge_apply_emb]
        rfl
      · rw [merge_apply_of_not_mem a _ x hta]
        exact hxy t hta ht
  have e1 : ∀ u, bv (placed g a) x (merge a u x) = bv g (x ∘ a) u := fun u => by
    rw [bv_placed_of_agree g a (agree_merge a u x), merge_comp]
  simp only [e1]
  rw [Finset.sum_eq_single (y ∘ a)]
  · by_cases hxy : ∀ t, t ∉ Set.range a → t ∉ Set.range b → x t = y t
    · rw [ite_eq_left hxy, bv_placed_of_agree h b ((key _).2 ⟨rfl, hxy⟩), hb]
    · rw [ite_eq_right hxy, bv_placed_of_not_agree h b (fun hh => hxy ((key _).1 hh).2),
        mul_zero]
  · intro u _ hu
    rw [bv_placed_of_not_agree h b (fun hh => hu ((key u).1 hh).1), mul_zero]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

/-- Gates on disjoint wires commute. -/
lemma placed_comm {k l : ℕ} (g : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)
    (h : Matrix (Fin (2 ^ l)) (Fin (2 ^ l)) ℂ) (a : Fin k ↪ Fin w) (b : Fin l ↪ Fin w)
    (hab : ∀ s r, a s ≠ b r) : placed g a * placed h b = placed h b * placed g a := by
  apply bv_ext
  intro x y
  rw [bv_placed_mul_placed g h a b hab, bv_placed_mul_placed h g b a (fun r s e => hab s r e.symm)]
  by_cases hxy : ∀ t, t ∉ Set.range a → t ∉ Set.range b → x t = y t
  · rw [ite_eq_left hxy, ite_eq_left (fun t h1 h2 => hxy t h2 h1), mul_comm]
  · rw [ite_eq_right hxy, ite_eq_right (fun h' => hxy (fun t h1 h2 => h' t h2 h1))]

end Disjoint

/-! ## Block matrices over the first n wires -/

section Blocks

variable {n m : ℕ}

lemma agreeOff_natAddEmb_iff (x z : Fin (n + m) → Fin 2) :
    AgreeOff (Fin.natAddEmb n : Fin m ↪ Fin (n + m)) x z ↔
      x ∘ Fin.castAdd m = z ∘ Fin.castAdd m := by
  constructor
  · intro h
    funext s
    refine h _ ?_
    rintro ⟨r, hr⟩
    have := congrArg Fin.val hr
    simp only [Fin.natAddEmb_apply, Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  · intro h t ht
    induction t using Fin.addCases with
    | left s => exact congrFun h s
    | right s => exact absurd ⟨s, rfl⟩ ht

/-- M keeps the bits of the first n wires and acts on the last m wires by f of those bits. -/
def IsBlk (M : Matrix (Fin (2 ^ (n + m))) (Fin (2 ^ (n + m))) ℂ)
    (f : (Fin n → Fin 2) → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) : Prop :=
  ∀ x y, bv M x y = if x ∘ Fin.castAdd m = y ∘ Fin.castAdd m then
    bv (f (x ∘ Fin.castAdd m)) (x ∘ Fin.natAdd n) (y ∘ Fin.natAdd n) else 0

lemma IsBlk.eq {M M' : Matrix (Fin (2 ^ (n + m))) (Fin (2 ^ (n + m))) ℂ}
    {f : (Fin n → Fin 2) → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    (h : IsBlk M f) (h' : IsBlk M' f) : M = M' :=
  bv_ext fun x y => by rw [h, h']

lemma IsBlk.congr {M : Matrix (Fin (2 ^ (n + m))) (Fin (2 ^ (n + m))) ℂ}
    {f f' : (Fin n → Fin 2) → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    (h : IsBlk M f) (hf : ∀ c, f c = f' c) : IsBlk M f' := by
  rw [show f' = f from funext fun c => (hf c).symm]
  exact h

lemma IsBlk.mul {A B : Matrix (Fin (2 ^ (n + m))) (Fin (2 ^ (n + m))) ℂ}
    {f g : (Fin n → Fin 2) → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    (hA : IsBlk A f) (hB : IsBlk B g) : IsBlk (A * B) (fun c => f c * g c) := by
  unfold IsBlk at hA hB
  intro x y
  rw [bv_mul, sum_agree (Fin.natAddEmb n : Fin m ↪ Fin (n + m)) x _ (fun z hz => by
    rw [hA, ite_eq_right (fun h => hz ((agreeOff_natAddEmb_iff x z).2 h)), zero_mul])]
  have h1 : ∀ u, merge (Fin.natAddEmb n : Fin m ↪ Fin (n + m)) u x ∘ Fin.castAdd m =
      x ∘ Fin.castAdd m := fun u =>
    ((agreeOff_natAddEmb_iff x _).1 (agree_merge _ u x)).symm
  have h2 : ∀ u, merge (Fin.natAddEmb n : Fin m ↪ Fin (n + m)) u x ∘ Fin.natAdd n = u :=
    fun u => merge_comp _ u x
  simp only [hA, hB, h1, h2, ite_true]
  by_cases hxy : x ∘ Fin.castAdd m = y ∘ Fin.castAdd m
  · simp only [hxy, ite_true, bv_mul]
  · simp only [hxy, ite_false, mul_zero, Finset.sum_const_zero]

/-- The gate g on the wires b of the last m wires. -/
lemma isBlk_placed_natAdd {k : ℕ} (g : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)
    (b : Fin k ↪ Fin m) :
    IsBlk (n := n) (placed g (b.trans (Fin.natAddEmb n))) (fun _ => placed g b) := by
  intro x y
  have hiff : AgreeOff (b.trans (Fin.natAddEmb n)) x y ↔
      (x ∘ Fin.castAdd m = y ∘ Fin.castAdd m ∧
        AgreeOff b (x ∘ Fin.natAdd n) (y ∘ Fin.natAdd n)) := by
    constructor
    · intro h
      refine ⟨funext fun s => h _ ?_, fun s hs => h _ ?_⟩
      · rintro ⟨r, hr⟩
        have := congrArg Fin.val hr
        simp only [Function.Embedding.trans_apply, Fin.natAddEmb_apply, Fin.val_natAdd,
          Fin.val_castAdd] at this
        omega
      · rintro ⟨r, hr⟩
        exact hs ⟨r, Fin.natAdd_inj n |>.1 hr⟩
    · rintro ⟨h1, h2⟩ t ht
      induction t using Fin.addCases with
      | left s => exact congrFun h1 s
      | right s => exact h2 s (fun ⟨r, hr⟩ => ht ⟨r, by simp [hr]⟩)
  by_cases h : AgreeOff (b.trans (Fin.natAddEmb n)) x y
  · obtain ⟨h1, h2⟩ := hiff.1 h
    rw [bv_placed_of_agree _ _ h, ite_eq_left h1, bv_placed_of_agree _ _ h2]
    rfl
  · rw [bv_placed_of_not_agree _ _ h]
    by_cases h1 : x ∘ Fin.castAdd m = y ∘ Fin.castAdd m
    · rw [ite_eq_left h1, bv_placed_of_not_agree _ _ (fun h2 => h (hiff.2 ⟨h1, h2⟩))]
    · rw [ite_eq_right h1]

/-- The first n wires, followed by the wires b of the last m wires. -/
def blkEmb {k : ℕ} (b : Fin k ↪ Fin m) : Fin (n + k) ↪ Fin (n + m) :=
  ⟨Fin.addCases (motive := fun _ => Fin (n + m)) (Fin.castAdd m) (fun s => Fin.natAdd n (b s)),
    by
      intro i j hij
      induction i using Fin.addCases with
      | left i =>
        induction j using Fin.addCases with
        | left j =>
          simp only [Fin.addCases_left] at hij
          exact congrArg _ (Fin.castAdd_inj.1 hij)
        | right j =>
          simp only [Fin.addCases_left, Fin.addCases_right] at hij
          have := congrArg Fin.val hij
          simp only [Fin.val_castAdd, Fin.val_natAdd] at this
          omega
      | right i =>
        induction j using Fin.addCases with
        | left j =>
          simp only [Fin.addCases_left, Fin.addCases_right] at hij
          have := congrArg Fin.val hij
          simp only [Fin.val_castAdd, Fin.val_natAdd] at this
          omega
        | right j =>
          simp only [Fin.addCases_right] at hij
          exact congrArg _ (b.injective ((Fin.natAdd_inj n).1 hij))⟩

@[simp] lemma blkEmb_castAdd {k : ℕ} (b : Fin k ↪ Fin m) (s : Fin n) :
    blkEmb b (Fin.castAdd k s) = Fin.castAdd m s := by
  change Fin.addCases (motive := fun _ => Fin (n + m)) (Fin.castAdd m)
    (fun s => Fin.natAdd n (b s)) (Fin.castAdd k s) = _
  rw [Fin.addCases_left]

@[simp] lemma blkEmb_natAdd {k : ℕ} (b : Fin k ↪ Fin m) (s : Fin k) :
    blkEmb (n := n) b (Fin.natAdd n s) = Fin.natAdd n (b s) := by
  change Fin.addCases (motive := fun _ => Fin (n + m)) (Fin.castAdd m)
    (fun s => Fin.natAdd n (b s)) (Fin.natAdd n s) = _
  rw [Fin.addCases_right]

/-- CⁿW with the n controls on the first n wires and W on the wires b of the last m wires. -/
lemma isBlk_placed_ctrl {k : ℕ} (W : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)
    (b : Fin k ↪ Fin m) :
    IsBlk (placed (ctrl n W) (blkEmb b))
      (fun c => if ∀ t, c t = 1 then placed W b else 1) := by
  intro x y
  have hc : ∀ p : Fin (n + m) → Fin 2, (p ∘ blkEmb b) ∘ Fin.castAdd k = p ∘ Fin.castAdd m :=
    fun p => funext fun s => by simp
  have hr : ∀ p : Fin (n + m) → Fin 2,
      (p ∘ blkEmb b) ∘ Fin.natAdd n = (p ∘ Fin.natAdd n) ∘ b :=
    fun p => funext fun s => by simp
  have hiff : AgreeOff (blkEmb b) x y ↔ AgreeOff b (x ∘ Fin.natAdd n) (y ∘ Fin.natAdd n) := by
    constructor
    · intro h s hs
      refine h _ ?_
      rintro ⟨r, hr⟩
      induction r using Fin.addCases with
      | left r =>
        simp only [blkEmb_castAdd] at hr
        have := congrArg Fin.val hr
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        omega
      | right r =>
        simp only [blkEmb_natAdd] at hr
        exact hs ⟨r, (Fin.natAdd_inj n).1 hr⟩
    · intro h t ht
      induction t using Fin.addCases with
      | left s => exact absurd ⟨Fin.castAdd k s, by simp⟩ ht
      | right s => exact h s (fun ⟨r, hr⟩ => ht ⟨Fin.natAdd n r, by simp [hr]⟩)
  -- x ∘ blkEmb b = y ∘ blkEmb b splits into the controls and the wires b
  have heq : (x ∘ blkEmb b = y ∘ blkEmb b) ↔
      (x ∘ Fin.castAdd m = y ∘ Fin.castAdd m ∧
        (x ∘ Fin.natAdd n) ∘ b = (y ∘ Fin.natAdd n) ∘ b) := by
    constructor
    · intro h
      exact ⟨by rw [← hc x, ← hc y, h], by rw [← hr x, ← hr y, h]⟩
    · rintro ⟨h1, h2⟩
      funext t
      induction t using Fin.addCases with
      | left s => simpa using congrFun h1 s
      | right s => simpa using congrFun h2 s
  by_cases hag : AgreeOff (blkEmb b) x y
  · have hag' := hiff.1 hag
    rw [bv_placed_of_agree _ _ hag, bv_ctrl]
    simp only [hr, Function.comp_apply, blkEmb_castAdd]
    by_cases h1 : x ∘ Fin.castAdd m = y ∘ Fin.castAdd m
    · rw [ite_eq_left h1]
      by_cases hall : ∀ t, x (Fin.castAdd m t) = 1
      · have hall' : ∀ t, y (Fin.castAdd m t) = 1 := fun t => by
          rw [← hall t]
          exact (congrFun h1 t).symm
        rw [ite_eq_left ⟨hall, hall'⟩, ite_eq_left hall,
          bv_placed_of_agree _ _ hag']
        rfl
      · rw [ite_eq_right (fun h => hall h.1), ite_eq_right hall, bv_one]
        have hb : (x ∘ Fin.natAdd n = y ∘ Fin.natAdd n) ↔
            ((x ∘ Fin.natAdd n) ∘ b = (y ∘ Fin.natAdd n) ∘ b) := by
          constructor
          · intro h
            rw [h]
          · intro h
            rw [eq_merge_of_agree hag', ← h, merge_self]
        by_cases h2 : (x ∘ Fin.natAdd n) ∘ b = (y ∘ Fin.natAdd n) ∘ b
        · rw [ite_eq_left (heq.2 ⟨h1, h2⟩), ite_eq_left (hb.2 h2)]
        · rw [ite_eq_right (fun h => h2 (heq.1 h).2), ite_eq_right (fun h => h2 (hb.1 h))]
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (funext fun t => by
        rw [Function.comp_apply, Function.comp_apply, h.1 t, h.2 t])),
        ite_eq_right (fun h => h1 (heq.1 h).1)]
  · rw [bv_placed_of_not_agree _ _ hag]
    by_cases h1 : x ∘ Fin.castAdd m = y ∘ Fin.castAdd m
    · rw [ite_eq_left h1]
      beta_reduce
      by_cases hall : ∀ t, (x ∘ Fin.castAdd m) t = 1
      · rw [ite_eq_left hall, bv_placed_of_not_agree _ _ (fun h => hag (hiff.2 h))]
      · rw [ite_eq_right hall, bv_one, ite_eq_right]
        intro h
        exact hag (hiff.2 (fun s _ => congrFun h s))
    · rw [ite_eq_right h1]

end Blocks

end Sol
