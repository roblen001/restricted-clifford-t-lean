import RestrictedCliffordT.Solution.BBC95

/-!
# E2: Gray codes ([NC, Sec. 4.5.2]) (machine-checked)

A two-level X gate X_[a,b] on k + 1 qubits is a circuit over X and CᵏX without ancillas.

X_[a,b] swaps the basis states |u⟩ and |v⟩, where u and v are the bit strings of a and b.
[NC, Sec. 4.5.2] (quoted from the PDF; the book has no LaTeX source): "A Gray code connecting
s and t is a sequence of binary numbers, starting with s and concluding with t, such that
adjacent members of the list differ in exactly one bit." With g₁ = u, …, gₘ = v such a code,
the swap is done by swapping g₁ ↔ g₂, …, gₘ₋₂ ↔ gₘ₋₁, then gₘ₋₁ ↔ gₘ, then undoing the first
swaps. Each swap of neighbours is "a controlled bit flip on the ith qubit, conditional on the
values of the other qubits being identical to those in both g₁ and g₂": a CᵏX whose controls
fire on the bits of g₁, i.e. CᵏX with X gates before and after on the wires where g₁ has a 0.

Here the Gray code is built by flipping one differing bit at a time: with c the string u with
a differing bit j flipped, swap(u, v) = swap(u, c) · swap(c, v) · swap(u, c), and swap(c, v)
is handled the same way. Unfolded, this is exactly the sequence of swaps above.
-/

open Matrix

namespace Sol

/-! ## Circuits as maps on bit strings -/

/-- The circuit matrices over G on w wires include one that maps each basis string y to f y. -/
def Realizes (G : Set Gate) (w : ℕ) (f : (Fin w → Fin 2) → (Fin w → Fin 2)) : Prop :=
  ∃ D ∈ circuitMatrices G w, ∀ y, D *ᵥ bvec y = bvec (f y)

lemma realizes_id (G : Set Gate) (w : ℕ) : Realizes G w id :=
  ⟨1, one_mem_circuitMatrices G w, fun y => by rw [one_mulVec]; rfl⟩

lemma Realizes.comp {G : Set Gate} {w : ℕ} {f g : (Fin w → Fin 2) → (Fin w → Fin 2)}
    (hf : Realizes G w f) (hg : Realizes G w g) : Realizes G w (g ∘ f) := by
  obtain ⟨Df, hDf, hf⟩ := hf
  obtain ⟨Dg, hDg, hg⟩ := hg
  refine ⟨Dg * Df, mul_mem_circuitMatrices hDg hDf, fun y => ?_⟩
  rw [← mulVec_mulVec, hf, hg]
  rfl

lemma Realizes.congr {G : Set Gate} {w : ℕ} {f g : (Fin w → Fin 2) → (Fin w → Fin 2)}
    (hf : Realizes G w f) (h : f = g) : Realizes G w g := h ▸ hf

lemma realizes_stepX {G : Set Gate} {k w : ℕ} {a : Fin (k + 1) ↪ Fin w}
    (h : placed (ctrl k (m := 1) X) a ∈ circuitMatrices G w) : Realizes G w (stepX a) :=
  ⟨_, h, placed_ctrlX_mulVec a⟩

/-! ## X gates on a set of wires -/

/-- Flip the bits on the wires in Z. -/
def flipSet {w : ℕ} (Z : Finset (Fin w)) (y : Fin w → Fin 2) : Fin w → Fin 2 :=
  fun i => if i ∈ Z then y i + 1 else y i

lemma fin2_add_one_add_one (b : Fin 2) : b + 1 + 1 = b := by
  revert b
  decide

lemma realizes_flipSet {G : Set Gate} {w : ℕ} (hX : (⟨1, X⟩ : Gate) ∈ G) (Z : Finset (Fin w)) :
    Realizes G w (flipSet Z) := by
  induction Z using Finset.induction_on with
  | empty =>
    refine (realizes_id G w).congr ?_
    funext y i
    simp [flipSet]
  | insert i Z hiZ ih =>
    have hi : placed (ctrl 0 (m := 1) X) (pt i) ∈ circuitMatrices G w := by
      rw [ctrl0_X]
      exact placed_mem_circuitMatrices hX (pt i)
    refine (ih.comp (realizes_stepX hi)).congr ?_
    funext y l
    simp only [Function.comp_apply, flipSet, stepX_apply, Finset.mem_insert,
      IsEmpty.forall_iff, and_true]
    by_cases hl : l = i
    · subst hl
      simp [hiZ]
    · simp [hl]

/-! ## Swapping two bit strings that differ in one bit -/

/-- The swap of u and the string c = u with bit j flipped: flip bit j of y exactly when y
agrees with u off j. -/
lemma swap_one_apply {w : ℕ} (u : Fin w → Fin 2) (j : Fin w) (y : Fin w → Fin 2) :
    Equiv.swap u (Function.update u j (u j + 1)) y =
      if ∀ i, i ≠ j → y i = u i then Function.update y j (y j + 1) else y := by
  set c := Function.update u j (u j + 1) with hc
  by_cases h : ∀ i, i ≠ j → y i = u i
  · rw [ite_eq_left h]
    by_cases hj : y j = u j
    · have hy : y = u := funext fun i => if hi : i = j then hi ▸ hj else h i hi
      subst hy
      rw [Equiv.swap_apply_left]
    · have hy : y = c := funext fun i => by
        by_cases hi : i = j
        · subst hi
          rw [hc, Function.update_self]
          exact (fin2_ne _ _).1 hj
        · rw [hc, Function.update_of_ne hi]
          exact h i hi
      subst hy
      rw [Equiv.swap_apply_right, hc, Function.update_self, Function.update_idem,
        fin2_add_one_add_one, Function.update_eq_self]
  · rw [ite_eq_right h]
    refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
    · rintro rfl
      exact h fun _ _ => rfl
    · rintro rfl
      exact h fun i hi => Function.update_of_ne hi _ _

/-- The wires of CᵏX for a swap on bit j: target j, controls all other wires. -/
def swapEmb {k : ℕ} (j : Fin (k + 1)) : Fin (k + 1) ↪ Fin (k + 1) :=
  (Equiv.swap (Fin.last k) j).toEmbedding

lemma swapEmb_last {k : ℕ} (j : Fin (k + 1)) : swapEmb j (Fin.last k) = j :=
  Equiv.swap_apply_left _ _

lemma forall_swapEmb_castSucc {k : ℕ} (j : Fin (k + 1)) (P : Fin (k + 1) → Prop) :
    (∀ t : Fin k, P (swapEmb j (Fin.castSucc t))) ↔ ∀ i, i ≠ j → P i := by
  constructor
  · intro h i hi
    have hs : Equiv.swap (Fin.last k) j i ≠ Fin.last k := by
      intro hs
      apply hi
      rw [← Equiv.swap_apply_self (Fin.last k) j i, hs, Equiv.swap_apply_left]
    obtain ⟨t, ht⟩ := Fin.exists_castSucc_eq.2 hs
    have := h t
    simp only [swapEmb, Equiv.coe_toEmbedding] at this
    rwa [ht, Equiv.swap_apply_self] at this
  · intro h t
    apply h
    intro ht
    exact Fin.castSucc_ne_last t ((swapEmb j).injective (ht.trans (swapEmb_last j).symm))

/-- The swap of two strings that differ only in bit j: X gates on the other wires where u has
a 0, CᵏX with target j and controls all other wires, and the X gates again. -/
lemma swap_one_eq {k : ℕ} (u : Fin (k + 1) → Fin 2) (j : Fin (k + 1)) :
    ⇑(Equiv.swap u (Function.update u j (u j + 1))) =
      flipSet (Finset.univ.filter fun i => i ≠ j ∧ u i = 0) ∘ stepX (swapEmb j) ∘
        flipSet (Finset.univ.filter fun i => i ≠ j ∧ u i = 0) := by
  set Z := Finset.univ.filter fun i => i ≠ j ∧ u i = 0 with hZ
  funext y
  rw [swap_one_apply]
  -- the controls of CᵏX are all 1 after the X gates iff y agrees with u off j
  have hcond : (∀ t : Fin k, flipSet Z y (swapEmb j (Fin.castSucc t)) = 1) ↔
      ∀ i, i ≠ j → y i = u i := by
    rw [forall_swapEmb_castSucc j (fun i => flipSet Z y i = 1)]
    refine forall_congr' fun i => imp_congr_right fun hi => ?_
    simp only [flipSet, hZ, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, hi,
      not_false_eq_true]
    generalize y i = p
    generalize u i = r
    revert p r
    decide
  have hjZ : j ∉ Z := by simp [hZ]
  funext i
  simp only [Function.comp_apply]
  unfold flipSet
  rw [stepX_apply, swapEmb_last]
  by_cases h : ∀ i, i ≠ j → y i = u i
  · rw [ite_eq_left h]
    have h' := hcond.2 h
    unfold flipSet at h'
    by_cases hi : i = j
    · subst hi
      simp [hjZ, h']
    · simp only [hi, false_and, ite_false, Function.update_of_ne hi]
      split_ifs <;> simp [fin2_add_one_add_one]
  · rw [ite_eq_right h]
    have h' : ¬ ∀ t : Fin k, flipSet Z y (swapEmb j (Fin.castSucc t)) = 1 := fun h' =>
      h (hcond.1 h')
    unfold flipSet at h'
    simp only [h', and_false, ite_false]
    split_ifs <;> simp [fin2_add_one_add_one]

/-! ## The Gray code -/

/-- The number of bits in which u and v differ. -/
def hamming {w : ℕ} (u v : Fin w → Fin 2) : ℕ :=
  (Finset.univ.filter fun i => u i ≠ v i).card

lemma hamming_update {w : ℕ} {u v : Fin w → Fin 2} {j : Fin w} (hj : u j ≠ v j) :
    hamming (Function.update u j (u j + 1)) v + 1 = hamming u v := by
  have hv : v j = u j + 1 := by
    have := (fin2_ne _ _).1 (Ne.symm hj)
    exact this
  have hset : (Finset.univ.filter fun i => Function.update u j (u j + 1) i ≠ v i) =
      (Finset.univ.filter fun i => u i ≠ v i).erase j := by
    ext i
    by_cases hi : i = j
    · subst hi
      simp [hv]
    · simp [hi]
  unfold hamming
  rw [hset, Finset.card_erase_add_one]
  simpa using hj

/-- Every swap of two bit strings on k + 1 wires is a circuit over X and CᵏX. -/
lemma realizes_swap {k : ℕ} {G : Set Gate} (hX : (⟨1, X⟩ : Gate) ∈ G)
    (hC : (⟨k + 1, ctrl k (m := 1) X⟩ : Gate) ∈ G) :
    ∀ (n : ℕ) (u v : Fin (k + 1) → Fin 2), hamming u v = n →
      Realizes G (k + 1) (Equiv.swap u v) := by
  have hone : ∀ (u : Fin (k + 1) → Fin 2) (j : Fin (k + 1)),
      Realizes G (k + 1) (Equiv.swap u (Function.update u j (u j + 1))) := by
    intro u j
    rw [swap_one_eq]
    exact ((realizes_flipSet hX _).comp
      (realizes_stepX (placed_mem_circuitMatrices hC _))).comp (realizes_flipSet hX _)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u v huv
    by_cases hEq : u = v
    · subst hEq
      exact (realizes_id G (k + 1)).congr (by funext y; simp)
    · obtain ⟨j, hj⟩ : ∃ j, u j ≠ v j := Function.ne_iff.1 hEq
      set c := Function.update u j (u j + 1) with hc
      by_cases hcv : c = v
      · rw [← hcv]
        exact hone u j
      · -- swap(u, v) = swap(u, c) · swap(c, v) · swap(u, c)
        have hcu : c ≠ u := by
          intro h
          have := congrFun h j
          rw [hc, Function.update_self] at this
          revert this
          generalize u j = p
          revert p
          decide
        have hvu : v ≠ u := Ne.symm hEq
        have hlt : hamming c v < n := by
          have := hamming_update (v := v) hj
          rw [← hc] at this
          omega
        have hrec := ih _ hlt c v rfl
        have hperm : Equiv.swap u v = Equiv.swap u c * Equiv.swap c v * Equiv.swap u c := by
          have := Equiv.swap_apply_apply (Equiv.swap u c) c v
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hvu (Ne.symm hcv),
            Equiv.swap_inv] at this
          exact this
        rw [hperm]
        exact (((hone u j).comp hrec).comp (hone u j)).congr rfl

/-- The two indices of a two-level X gate as `pair`. -/
lemma emb2_eq_pair {N : ℕ} (a : Fin 2 ↪ Fin N) :
    a = pair (a 0) (a 1) (fun h => absurd (a.injective h) (by decide)) := by
  ext i
  fin_cases i <;> rfl

/-- E2 (Gray code): every two-level X gate on k + 1 qubits is a circuit over X and CᵏX. -/
theorem multiLevel_X_mem_gray : GrayCode := by
  intro k a
  set u := bits (a 0)
  set v := bits (a 1)
  obtain ⟨D, hD, hDy⟩ := realizes_swap (G := {⟨1, X⟩, ⟨k + 1, ctrl k (m := 1) X⟩})
    (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl) _ u v rfl
  convert hD using 1
  apply ext_of_mulVec_single
  intro i
  obtain ⟨y, rfl⟩ := bits.symm.surjective i
  have hbits : bits.symm (Equiv.swap u v y) = Equiv.swap (a 0) (a 1) (bits.symm y) := by
    simp only [Equiv.swap_apply_def, u, v]
    split_ifs <;> simp_all [Equiv.symm_apply_eq]
  change _ = D *ᵥ bvec y
  rw [hDy, emb2_eq_pair a, X_pair_mulVec]
  funext l
  simp only [Function.comp_apply, bvec, Pi.single_apply, hbits]
  exact if_congr Equiv.swap_apply_eq_iff rfl rfl

end Sol
