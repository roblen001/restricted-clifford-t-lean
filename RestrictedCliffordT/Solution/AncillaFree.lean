import RestrictedCliffordT.Solution.GrayCode
import RestrictedCliffordT.Solution.Characterizations
import RestrictedCliffordT.Solution.Prop46

/-!
# Appendix A: ancilla-free circuits (machine-checked)

An ancilla-free circuit is a circuit on the n wires alone (`representsClean_zero_iff`).
Two-level operators at any two levels come from the fully controlled ones by conjugation
(`twoLevel_of_hamming_one`). Products of controlled gates with a common target are compared
pointwise in the control bits (`onTarget`).

Appendix A.1 ({X, CX, CCX, F}): Cᵏ(ZX), Cᵏ(XZ) on k + 1 ≥ 2 wires and Cᵏ(ZF), Cᵏ(FZ) on
k + 1 ≥ 3 wires. The paper's circuit for XZ gives ZX in time order; XZ = (ZX)³.
Appendix A.2 ({X, CX, CCX, ωH, S}): Cᵏ(iX), Cᵏ(iZ) for all k, and Cᵏ(ωSH), Cᵏ(ωHS) on
k + 1 ≥ 3 wires.
-/

open Matrix

namespace Sol

/-! ## Ancilla-free circuits -/

section AncillaFree

variable {G : Set Gate} {n : ℕ}

/-- An ancilla-free circuit (m = 0 clean ancillas) is a circuit on the n wires alone. -/
lemma representsClean_zero_iff {V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} :
    RepresentsClean G n 0 V ↔ V ∈ unitaryGroup (Fin (2 ^ n)) ℂ ∧ V ∈ circuitMatrices G n := by
  constructor
  · intro h
    obtain ⟨D, hD, hM⟩ := entries_of_representsClean h
    have hDM : D = V := by
      ext i j
      rw [hM i j, joinIdx_zero, joinIdx_zero]
    exact ⟨h.1, hDM ▸ hD⟩
  · rintro ⟨hU, hV⟩
    exact representsClean_of_cleanFor hU (placed_mem_of_mem hV (Fin.castAddEmb 0))
      (cleanFor_placed V)

end AncillaFree

/-! ## Two-level matrices acting on vectors -/

section TwoLevel

variable {N : ℕ}

lemma mL_pair_mulVec (W : Matrix (Fin 2) (Fin 2) ℂ) {p q : Fin N} (h : p ≠ q) (x : Fin N → ℂ)
    (i : Fin N) :
    (multiLevel W (pair p q h) *ᵥ x) i =
      if i = p then W 0 0 * x p + W 0 1 * x q
      else if i = q then W 1 0 * x p + W 1 1 * x q else x i := by
  rcases eq_or_ne i p with rfl | hp
  · have := mL_mulVec_emb W (pair i q h) x 0
    simp only [pair_zero] at this
    rw [this]
    simp [mulVec, dotProduct, Fin.sum_univ_two]
  · rcases eq_or_ne i q with rfl | hq
    · have := mL_mulVec_emb W (pair p i h) x 1
      simp only [pair_one] at this
      rw [this]
      simp [mulVec, dotProduct, Fin.sum_univ_two, hp]
    · rw [mL_mulVec_of_not_mem]
      · simp [hp, hq]
      · rintro ⟨j, hj⟩
        fin_cases j
        · exact hp hj.symm
        · exact hq hj.symm

/-- Conjugating a two-level matrix on the levels (a, c) by the signed swap of c and b (a matrix
!![0, s; 1, 0] on the levels (c, b), s = ±1) moves it to the levels (a, b). -/
lemma swap_conj_pair (s : ℂ) (hs : s * s = 1) (W : Matrix (Fin 2) (Fin 2) ℂ) {a b c : Fin N}
    (hab : a ≠ b) (hac : a ≠ c) (hcb : c ≠ b) :
    multiLevel !![0, s; 1, 0] (pair c b hcb) * multiLevel W (pair a c hac) *
      multiLevel !![0, 1; s, 0] (pair c b hcb) = multiLevel W (pair a b hab) := by
  apply ext_mulVec
  intro x
  funext i
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  simp only [mL_pair_mulVec, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one, head_cons, head_fin_const]
  by_cases hia : i = a
  · subst hia
    simp [hab, hac, hcb, hab.symm, hac.symm, hcb.symm]
  · by_cases hib : i = b
    · subst hib
      simp [hab, hac, hcb, hab.symm, hac.symm, hcb.symm, hia]
    · by_cases hic : i = c
      · subst hic
        simp [hab, hac, hcb, hab.symm, hac.symm, hcb.symm, hia, hib]
        linear_combination (x i) * hs
      · simp [hab, hac, hcb, hab.symm, hac.symm, hcb.symm, hia, hib, hic]

end TwoLevel

/-! ## Two-level matrices at levels whose bit strings differ in one bit -/

section HammingOne

lemma bv_mL_pair {w : ℕ} (W : Matrix (Fin 2) (Fin 2) ℂ) {p q : Fin (2 ^ w)} (h : p ≠ q)
    (x y : Fin w → Fin 2) :
    bv (multiLevel W (pair p q h)) x y =
      if (x = bits p ∨ x = bits q) ∧ (y = bits p ∨ y = bits q) then
        W (if x = bits p then 0 else 1) (if y = bits p then 0 else 1)
      else if x = y then 1 else 0 := by
  have hpq : bits p ≠ bits q := fun e => h (bits.injective e)
  have key : ∀ z : Fin w → Fin 2, (z = bits p ∨ z = bits q) →
      bits.symm z = pair p q h (if z = bits p then 0 else 1) := by
    rintro z (rfl | rfl)
    · simp
    · simp [Ne.symm hpq]
  have hnot : ∀ z : Fin w → Fin 2, ¬ (z = bits p ∨ z = bits q) →
      bits.symm z ∉ Set.range (pair p q h) := by
    rintro z hz ⟨j, hj⟩
    apply hz
    fin_cases j
    · left
      simp only [Fin.zero_eta, pair_zero] at hj
      rw [hj, Equiv.apply_symm_apply]
    · right
      simp only [Fin.mk_one, pair_one] at hj
      rw [hj, Equiv.apply_symm_apply]
  unfold bv
  by_cases hx : x = bits p ∨ x = bits q
  · by_cases hy : y = bits p ∨ y = bits q
    · rw [ite_eq_left ⟨hx, hy⟩, key x hx, key y hy, mL_apply_emb]
    · rw [ite_eq_right (fun hh => hy hh.2), mL_apply_right _ _ _ (hnot y hy)]
      refine Matrix.one_apply.trans ?_
      simp [bits.symm.injective.eq_iff]
  · rw [ite_eq_right (fun hh => hx hh.1), mL_apply_left _ _ (hnot x hx)]
    refine Matrix.one_apply.trans ?_
    simp [bits.symm.injective.eq_iff]

lemma bits_symm_one (s : Fin 1 → Fin 2) : (bits.symm s : Fin (2 ^ 1)) = s 0 := by
  apply Fin.ext
  rw [bits_symm_val]
  simp

lemma bv_placed_ctrl_swapEmb {k : ℕ} (W : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin (k + 1))
    (x y : Fin (k + 1) → Fin 2) :
    bv (placed (ctrl k (m := 1) W) (swapEmb j)) x y =
      if (∀ i, i ≠ j → x i = 1) ∧ (∀ i, i ≠ j → y i = 1) then W (x j) (y j)
      else if x = y then 1 else 0 := by
  have hagree : AgreeOff (swapEmb j) x y := by
    intro t ht
    exact absurd ⟨Equiv.swap (Fin.last k) j t, by simp [swapEmb]⟩ ht
  rw [bv_placed_of_agree _ _ hagree, bv_ctrl]
  have hc : ∀ z : Fin (k + 1) → Fin 2,
      (∀ t : Fin k, (z ∘ swapEmb j) (Fin.castAdd 1 t) = 1) ↔ ∀ i, i ≠ j → z i = 1 := fun z =>
    forall_swapEmb_castSucc j (fun i => z i = 1)
  have hlast : ∀ z : Fin (k + 1) → Fin 2,
      (bits.symm ((z ∘ swapEmb j) ∘ Fin.natAdd k) : Fin (2 ^ 1)) = z j := fun z => by
    rw [bits_symm_one]
    simp only [Function.comp_apply]
    congr 1
    exact swapEmb_last j
  have hinj : ∀ z z' : Fin (k + 1) → Fin 2, z ∘ swapEmb j = z' ∘ swapEmb j ↔ z = z' := by
    intro z z'
    constructor
    · intro hz
      funext i
      have := congrFun hz (Equiv.swap (Fin.last k) j i)
      simpa [swapEmb] using this
    · rintro rfl
      rfl
  simp only [hc, hlast, hinj]

/-- Conjugating by a circuit D that permutes the basis strings by an involution f. -/
lemma bv_conj_flip {w : ℕ} {D : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ}
    {f : (Fin w → Fin 2) → (Fin w → Fin 2)} (hf : ∀ y, f (f y) = y)
    (hD : ∀ y, D *ᵥ bvec y = bvec (f y)) (M : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ)
    (x y : Fin w → Fin 2) : bv (D * M * D) x y = bv M (f x) (f y) := by
  have hDe : ∀ x z, bv D x z = if f x = z then 1 else 0 := fun x z => by
    have h := congrFun (hD z) (bits.symm x)
    simp only [bvec] at h
    rw [mulVec_single_one] at h
    simp only [Pi.single_apply, bits.symm.injective.eq_iff] at h
    change D (bits.symm x) (bits.symm z) = _
    rw [show D (bits.symm x) (bits.symm z) = D.col (bits.symm z) (bits.symm x) from rfl, h]
    exact if_congr ⟨fun e => by rw [e, hf], fun e => by rw [← e, hf]⟩ rfl rfl
  rw [bv_mul, Finset.sum_eq_single (f y)]
  · rw [bv_mul, Finset.sum_eq_single (f x)]
    · rw [hDe, hDe, ite_eq_left rfl, ite_eq_left (hf y), one_mul, mul_one]
    · intro z _ hz
      rw [hDe, ite_eq_right (fun h => hz h.symm), zero_mul]
    · simp
  · intro z _ hz
    rw [hDe z y, ite_eq_right (fun h => hz (by rw [← h, hf])), mul_zero]
  · simp

end HammingOne


/-! ## Two-level matrices at any levels, without ancillas -/

section AnyLevels

lemma hamming_comm {w : ℕ} (u v : Fin w → Fin 2) : hamming u v = hamming v u := by
  unfold hamming
  congr 1
  ext i
  simp [eq_comm]

lemma hamming_eq_one_iff {w : ℕ} {u v : Fin w → Fin 2} :
    hamming u v = 1 ↔ ∃ j, u j ≠ v j ∧ ∀ i, i ≠ j → u i = v i := by
  unfold hamming
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_, fun i hi => ?_⟩
    · have : j ∈ Finset.univ.filter fun i => u i ≠ v i := by rw [hj]; simp
      simpa using this
    · by_contra hne
      have : i ∈ Finset.univ.filter fun i => u i ≠ v i := by simpa using hne
      rw [hj] at this
      exact hi (Finset.mem_singleton.1 this)
  · rintro ⟨j, hj, hrest⟩
    refine ⟨j, ?_⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hi
      by_contra h
      exact hi (hrest i h)
    · rintro rfl
      exact hj

lemma hamming_update_self {w : ℕ} (v : Fin w → Fin 2) (j : Fin w) :
    hamming (Function.update v j (v j + 1)) v = 1 := by
  rw [hamming_eq_one_iff]
  refine ⟨j, ?_, fun i hi => Function.update_of_ne hi _ _⟩
  rw [Function.update_self]
  generalize v j = b
  revert b
  decide

lemma flipSet_flipSet {w : ℕ} (Z : Finset (Fin w)) (y : Fin w → Fin 2) :
    flipSet Z (flipSet Z y) = y := by
  funext i
  unfold flipSet
  split_ifs <;> simp [fin2_add_one_add_one]

variable {G : Set Gate} {k : ℕ}

/-- A two-level matrix W on two levels whose bit strings differ in exactly one bit j: X gates,
then CᵏW with target j and controls all other wires, then the X gates again. -/
theorem twoLevel_hamming_one (hX : (⟨1, X⟩ : Gate) ∈ G) (W : Matrix (Fin 2) (Fin 2) ℂ)
    (hC : ctrl k (m := 1) W ∈ circuitMatrices G (k + 1)) {u v : Fin (2 ^ (k + 1))} (h : u ≠ v)
    (h1 : hamming (bits u) (bits v) = 1) :
    multiLevel W (pair u v h) ∈ circuitMatrices G (k + 1) := by
  obtain ⟨j, hj, hrest⟩ := hamming_eq_one_iff.1 h1
  set x₀ := bits u with hx₀
  set y₀ := bits v with hy₀
  set Z : Finset (Fin (k + 1)) :=
    Finset.univ.filter fun i => (i ≠ j ∧ x₀ i = 0) ∨ (i = j ∧ x₀ i = 1) with hZ
  obtain ⟨D, hD, hDf⟩ := realizes_flipSet hX Z
  have hP : placed (ctrl k (m := 1) W) (swapEmb j) ∈ circuitMatrices G (k + 1) :=
    placed_mem_of_mem hC _
  have key : multiLevel W (pair u v h) = D * placed (ctrl k (m := 1) W) (swapEmb j) * D := by
    apply bv_ext
    intro x y
    rw [bv_conj_flip (flipSet_flipSet Z) hDf, bv_placed_ctrl_swapEmb, bv_mL_pair]
    -- the flipped strings, off j and at j
    have hoff : ∀ z : Fin (k + 1) → Fin 2, ∀ i, i ≠ j → (flipSet Z z i = 1 ↔ z i = x₀ i) := by
      intro z i hi
      simp only [flipSet, hZ, Finset.mem_filter, Finset.mem_univ, true_and, hi, ne_eq,
        not_false_eq_true, true_and, false_and, or_false]
      generalize z i = p
      generalize x₀ i = r
      revert p r
      decide
    have hat : ∀ z : Fin (k + 1) → Fin 2, flipSet Z z j = if z j = x₀ j then 0 else 1 := by
      intro z
      simp only [flipSet, hZ, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
        not_true_eq_false, false_and, true_and, false_or]
      generalize z j = p
      generalize x₀ j = r
      revert p r
      decide
    have hy₀j : y₀ j = x₀ j + 1 := ((fin2_ne _ _).1 (Ne.symm hj))
    have hmem : ∀ z : Fin (k + 1) → Fin 2,
        (∀ i, i ≠ j → flipSet Z z i = 1) ↔ (z = x₀ ∨ z = y₀) := by
      intro z
      constructor
      · intro hz
        have hz' : ∀ i, i ≠ j → z i = x₀ i := fun i hi => (hoff z i hi).1 (hz i hi)
        by_cases hzj : z j = x₀ j
        · left
          funext i
          by_cases hi : i = j
          · rw [hi]; exact hzj
          · exact hz' i hi
        · right
          funext i
          by_cases hi : i = j
          · rw [hi, hy₀j]; exact (fin2_ne _ _).1 hzj
          · rw [hz' i hi, hrest i hi]
      · rintro (rfl | rfl) i hi
        · exact (hoff _ i hi).2 rfl
        · exact (hoff _ i hi).2 (hrest i hi).symm
    have hidx : ∀ z : Fin (k + 1) → Fin 2, (z = x₀ ∨ z = y₀) →
        flipSet Z z j = if z = x₀ then 0 else 1 := by
      rintro z (rfl | rfl)
      · rw [hat, ite_eq_left rfl, ite_eq_left rfl]
      · have hne : y₀ ≠ x₀ := fun e => hj (by rw [e])
        rw [hat, ite_eq_right (by rw [hy₀j]; generalize x₀ j = b; revert b; decide),
          ite_eq_right hne]
    have hinj : flipSet Z x = flipSet Z y ↔ x = y := by
      constructor
      · intro e
        rw [← flipSet_flipSet Z x, e, flipSet_flipSet]
      · rintro rfl
        rfl
    by_cases hc : (x = x₀ ∨ x = y₀) ∧ (y = x₀ ∨ y = y₀)
    · have h2 : (∀ i, i ≠ j → flipSet Z x i = 1) ∧ (∀ i, i ≠ j → flipSet Z y i = 1) :=
        ⟨(hmem x).2 hc.1, (hmem y).2 hc.2⟩
      rw [ite_eq_left hc, ite_eq_left h2, hidx x hc.1, hidx y hc.2]
    · have h2 : ¬ ((∀ i, i ≠ j → flipSet Z x i = 1) ∧ (∀ i, i ≠ j → flipSet Z y i = 1)) :=
        fun hh => hc ⟨(hmem x).1 hh.1, (hmem y).1 hh.2⟩
      rw [ite_eq_right hc, ite_eq_right h2]
      exact if_congr hinj.symm rfl rfl
  rw [key]
  exact mul_mem_circuitMatrices (mul_mem_circuitMatrices hD hP) hD

/-- Every two-level W is a circuit, given two-level W and a signed swap !![0, s; 1, 0] (with its
inverse) on every pair of levels whose bit strings differ in one bit: conjugating by signed
swaps moves the levels one bit at a time, as in the Gray code construction. -/
theorem twoLevel_of_hamming_one (W : Matrix (Fin 2) (Fin 2) ℂ) (s : ℂ) (hs : s * s = 1)
    (hW : ∀ u v (h : u ≠ v), hamming (bits u) (bits v) = 1 →
      multiLevel W (pair u v h) ∈ circuitMatrices G (k + 1))
    (hS : ∀ u v (h : u ≠ v), hamming (bits u) (bits v) = 1 →
      multiLevel !![0, s; 1, 0] (pair u v h) ∈ circuitMatrices G (k + 1))
    (hS' : ∀ u v (h : u ≠ v), hamming (bits u) (bits v) = 1 →
      multiLevel !![0, 1; s, 0] (pair u v h) ∈ circuitMatrices G (k + 1)) :
    ∀ a : Fin 2 ↪ Fin (2 ^ (k + 1)), multiLevel W a ∈ circuitMatrices G (k + 1) := by
  have main : ∀ (d : ℕ) (u v : Fin (2 ^ (k + 1))) (h : u ≠ v),
      hamming (bits u) (bits v) = d → multiLevel W (pair u v h) ∈ circuitMatrices G (k + 1) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro u v h hd
      have hd0 : d ≠ 0 := by
        rintro rfl
        apply h
        apply bits.injective
        funext i
        by_contra hi
        have : i ∈ Finset.univ.filter fun i => bits u i ≠ bits v i := by simpa using hi
        unfold hamming at hd
        rw [Finset.card_eq_zero] at hd
        rw [hd] at this
        exact absurd this (Finset.notMem_empty i)
      by_cases hd1 : d = 1
      · exact hW u v h (hd ▸ hd1)
      · obtain ⟨j, hj⟩ : ∃ j, bits u j ≠ bits v j :=
          Function.ne_iff.1 (fun e => h (bits.injective e))
        obtain ⟨c, hc⟩ : ∃ c : Fin (2 ^ (k + 1)),
            c = bits.symm (Function.update (bits v) j (bits v j + 1)) := ⟨_, rfl⟩
        have hcv1 : hamming (bits c) (bits v) = 1 := by
          rw [hc, Equiv.apply_symm_apply]
          exact hamming_update_self _ j
        have hcv : c ≠ v := by
          rintro rfl
          simp [hamming] at hcv1
        have huc : hamming (bits u) (bits c) + 1 = d := by
          rw [hamming_comm, hc, Equiv.apply_symm_apply, hamming_update (Ne.symm hj),
            hamming_comm, hd]
        have huc' : u ≠ c := by
          rintro rfl
          have : hamming (bits u) (bits u) = 0 := by simp [hamming]
          omega
        have hrec := ih _ (by omega) u c huc' rfl
        rw [← swap_conj_pair s hs W h huc' hcv]
        exact mul_mem_circuitMatrices
          (mul_mem_circuitMatrices (hS c v hcv hcv1) hrec) (hS' c v hcv hcv1)
  intro a
  rw [emb2_eq_pair a]
  exact main _ _ _ _ rfl

end AnyLevels


/-! ## Gates that change only the bit on one wire -/

section OnTarget

variable {w : ℕ}

/-- A matrix that changes only the bit on wire t: on basis strings x and y that agree off t its
entry is Φ x̄ (x t) (y t), where x̄ is x with the bit on t set to 0. So Φ x̄ is the 2 × 2 matrix
applied to wire t, and it may depend on the other bits (the controls). -/
noncomputable def onTarget (t : Fin w) (Φ : (Fin w → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ :=
  fun i j => if ∀ s, s ≠ t → bits i s = bits j s then
    Φ (Function.update (bits i) t 0) (bits i t) (bits j t) else 0

lemma bv_onTarget (t : Fin w) (Φ : (Fin w → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (x y : Fin w → Fin 2) :
    bv (onTarget t Φ) x y =
      if ∀ s, s ≠ t → x s = y s then Φ (Function.update x t 0) (x t) (y t) else 0 := by
  simp [bv, onTarget]

lemma merge_pt (t : Fin w) (u : Fin 1 → Fin 2) (x : Fin w → Fin 2) :
    merge (pt t) u x = Function.update x t (u 0) := by
  funext s
  by_cases hs : s = t
  · subst hs
    rw [Function.update_self]
    exact merge_apply_emb (pt s) u x 0
  · rw [Function.update_of_ne hs]
    exact merge_apply_of_not_mem _ _ _ (by rintro ⟨_, h⟩; exact hs h.symm)

lemma agreeOff_pt_iff {t : Fin w} {x z : Fin w → Fin 2} :
    AgreeOff (pt t) x z ↔ ∀ s, s ≠ t → x s = z s := by
  constructor
  · intro h s hs
    exact h s (by rintro ⟨_, h'⟩; exact hs h'.symm)
  · intro h s hs
    exact h s (fun e => hs ⟨0, e.symm⟩)

lemma onTarget_mul (t : Fin w) (Φ Ψ : (Fin w → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    onTarget t Φ * onTarget t Ψ = onTarget t (fun z => Φ z * Ψ z) := by
  apply bv_ext
  intro x y
  rw [bv_mul, sum_agree (pt t) x _ (fun z hz => by
    rw [bv_onTarget, ite_eq_right (fun h => hz (agreeOff_pt_iff.2 h)), zero_mul])]
  have h1 : ∀ b : Fin 2, ∀ s, s ≠ t → x s = Function.update x t b s := fun b s hs => by
    rw [Function.update_of_ne hs]
  have h2 : ∀ b : Fin 2,
      (∀ s, s ≠ t → Function.update x t b s = y s) ↔ ∀ s, s ≠ t → x s = y s :=
    fun b => forall_congr' fun s => imp_congr_right fun hs => by rw [Function.update_of_ne hs]
  simp only [merge_pt, bv_onTarget, Function.update_idem, Function.update_self, h2]
  have h1' : ∀ u : Fin 1 → Fin 2, ∀ s, s ≠ t → x s = Function.update x t (u 0) s :=
    fun u => h1 (u 0)
  by_cases hxy : ∀ s, s ≠ t → x s = y s
  · rw [ite_eq_left hxy, Matrix.mul_apply]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ _ (fun u => ?_)
    rw [ite_eq_left (h1' u), ite_eq_left hxy]
    rfl
  · rw [ite_eq_right hxy]
    refine Finset.sum_eq_zero (fun u _ => ?_)
    rw [ite_eq_right hxy, mul_zero]

lemma onTarget_one (t : Fin w) : onTarget t (fun _ => 1) = 1 := by
  apply bv_ext
  intro x y
  rw [bv_onTarget, bv_one]
  by_cases h : ∀ s, s ≠ t → x s = y s
  · rw [ite_eq_left h, Matrix.one_apply]
    refine if_congr ⟨fun e => funext fun s => ?_, fun (e : x = y) => by rw [e]⟩ rfl rfl
    by_cases hs : s = t
    · rw [hs]; exact e
    · exact h s hs
  · rw [ite_eq_right h, ite_eq_right (fun (e : x = y) => h (fun s _ => by rw [e]))]

lemma onTarget_congr {t : Fin w} {Φ Ψ : (Fin w → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ x, x t = 0 → Φ x = Ψ x) : onTarget t Φ = onTarget t Ψ := by
  ext i j
  simp only [onTarget]
  rw [h _ (Function.update_self ..)]

lemma onTarget_pow (t : Fin w) (Φ : (Fin w → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) (e : ℕ) :
    onTarget t Φ ^ e = onTarget t (fun z => Φ z ^ e) := by
  induction e with
  | zero => simp only [pow_zero]; exact (onTarget_one t).symm
  | succ e ih => rw [pow_succ, ih, onTarget_mul]; simp only [pow_succ]

/-- A single-qubit gate on wire t. -/
lemma placed_pt_eq_onTarget (g : Matrix (Fin 2) (Fin 2) ℂ) (t : Fin w) :
    placed (k := 1) g (pt t) = onTarget t (fun _ => g) := by
  apply bv_ext
  intro x y
  rw [bv_onTarget]
  by_cases h : ∀ s, s ≠ t → x s = y s
  · rw [bv_placed_of_agree _ _ (agreeOff_pt_iff.2 h), ite_eq_left h]
    simp only [bv, bits_symm_one]
    rfl
  · rw [bv_placed_of_not_agree _ _ (fun h' => h (agreeOff_pt_iff.1 h')), ite_eq_right h]

/-- A controlled gate CᵏW on the wires a: W on the target a (last) when the controls are 1. -/
lemma placed_ctrl_eq_onTarget {k : ℕ} (W : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin (k + 1) ↪ Fin w) :
    placed (ctrl k (m := 1) W) a = onTarget (a (Fin.last k))
      (fun x => if ∀ i : Fin k, x (a (Fin.castSucc i)) = 1 then W else 1) := by
  apply bv_ext
  intro x y
  set t := a (Fin.last k) with ht
  have hne : ∀ i : Fin k, a (Fin.castSucc i) ≠ t := fun i h =>
    Fin.castSucc_ne_last i (a.injective h)
  have hupd : ∀ i : Fin k, Function.update x t 0 (a (Fin.castSucc i)) = x (a (Fin.castSucc i)) :=
    fun i => Function.update_of_ne (hne i) _ _
  rw [bv_onTarget]
  simp only [hupd]
  have hlast : ∀ z : Fin w → Fin 2, (bits.symm ((z ∘ a) ∘ Fin.natAdd k) : Fin (2 ^ 1)) = z t :=
    fun z => by
      rw [bits_symm_one]
      simp only [Function.comp_apply, ht]
      congr 2
  -- agreeing off t gives agreeing off the wires a
  have hoff : (∀ s, s ≠ t → x s = y s) → AgreeOff a x y := fun h s hs =>
    h s (fun e => hs ⟨_, ht.symm.trans e.symm⟩)
  by_cases hag : AgreeOff a x y
  · rw [bv_placed_of_agree _ _ hag, bv_ctrl]
    simp only [hlast]
    change (if (∀ i : Fin k, x (a (Fin.castSucc i)) = 1) ∧
        (∀ i : Fin k, y (a (Fin.castSucc i)) = 1) then W (x t) (y t)
        else if x ∘ a = y ∘ a then 1 else 0) = _
    -- agreeing off t, given agreement off a and on the controls
    have hon : (∀ i : Fin k, x (a (Fin.castSucc i)) = y (a (Fin.castSucc i))) →
        ∀ s, s ≠ t → x s = y s := by
      intro hc s hs
      by_cases hsa : s ∈ Set.range a
      · obtain ⟨j, rfl⟩ := hsa
        obtain ⟨i, rfl⟩ : ∃ i : Fin k, Fin.castSucc i = j :=
          Fin.exists_castSucc_eq.2 (fun e => hs (by rw [e]))
        exact hc i
      · exact hag s hsa
    by_cases hcx : ∀ i : Fin k, x (a (Fin.castSucc i)) = 1
    · by_cases hcy : ∀ i : Fin k, y (a (Fin.castSucc i)) = 1
      · rw [ite_eq_left ⟨hcx, hcy⟩, ite_eq_left (hon fun i => (hcx i).trans (hcy i).symm),
          ite_eq_left hcx]
      · rw [ite_eq_right (fun h => hcy h.2)]
        have hxy : x ∘ a ≠ y ∘ a := fun e => hcy fun i => by
          rw [← hcx i]
          exact (congrFun e (Fin.castSucc i)).symm
        rw [ite_eq_right hxy]
        by_cases hoff' : ∀ s, s ≠ t → x s = y s
        · exact absurd (fun i => (hoff' _ (hne i)).symm.trans (hcx i)) hcy
        · rw [ite_eq_right hoff']
    · rw [ite_eq_right (fun h => hcx h.1)]
      by_cases hoff' : ∀ s, s ≠ t → x s = y s
      · rw [ite_eq_left hoff', ite_eq_right hcx, Matrix.one_apply]
        refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
        · exact congrFun e (Fin.last k)
        · funext j
          by_cases hj : j = Fin.last k
          · rw [hj]; exact e
          · exact hoff' _ (fun h => hj (a.injective h))
      · rw [ite_eq_right hoff', ite_eq_right]
        intro e
        apply hoff'
        apply hon
        intro i
        exact congrFun e (Fin.castSucc i)
  · rw [bv_placed_of_not_agree _ _ hag, ite_eq_right (fun h => hag (hoff h))]

lemma ctrl_eq_onTarget {k : ℕ} (W : Matrix (Fin 2) (Fin 2) ℂ) :
    ctrl k (m := 1) W = onTarget (Fin.last k)
      (fun x => if ∀ i : Fin k, x (Fin.castSucc i) = 1 then W else 1) := by
  have := placed_ctrl_eq_onTarget W (Function.Embedding.refl (Fin (k + 1)))
  rwa [placed_refl] at this

lemma ctrl_mul' {k : ℕ} (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ctrl k (m := 1) (A * B) = ctrl k (m := 1) A * ctrl k (m := 1) B := by
  rw [ctrl_eq_onTarget, ctrl_eq_onTarget, ctrl_eq_onTarget, onTarget_mul]
  apply onTarget_congr
  intro x _
  split_ifs <;> simp

lemma ctrl_pow' {k : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ) (e : ℕ) :
    ctrl k (m := 1) (A ^ e) = ctrl k (m := 1) A ^ e := by
  rw [ctrl_eq_onTarget, ctrl_eq_onTarget, onTarget_pow]
  apply onTarget_congr
  intro x _
  split_ifs <;> simp

/-- A matrix that is diagonal in the basis, with the entry d x at x. -/
lemma eq_of_bv_diag {M N : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ} (d : (Fin w → Fin 2) → ℂ)
    (hM : ∀ x y, bv M x y = if x = y then d x else 0)
    (hN : ∀ x y, bv N x y = if x = y then d x else 0) : M = N :=
  bv_ext fun x y => by rw [hM, hN]

lemma bv_onTarget_scalar (t : Fin w) (d : (Fin w → Fin 2) → ℂ)
    (hd : ∀ x b, d (Function.update x t b) = d x) (x y : Fin w → Fin 2) :
    bv (onTarget t (fun z => d z • (1 : Matrix (Fin 2) (Fin 2) ℂ))) x y =
      if x = y then d x else 0 := by
  rw [bv_onTarget]
  have hdx : d (Function.update x t 0) = d x := hd x 0
  by_cases h : ∀ s, s ≠ t → x s = y s
  · rw [ite_eq_left h, hdx]
    show d x * (1 : Matrix (Fin 2) (Fin 2) ℂ) (x t) (y t) = _
    rw [Matrix.one_apply, mul_ite, mul_one, mul_zero]
    refine if_congr ⟨fun e => funext fun s => ?_, fun (e : x = y) => by rw [e]⟩ rfl rfl
    by_cases hs : s = t
    · rw [hs]; exact e
    · exact h s hs
  · rw [ite_eq_right h, ite_eq_right (fun (e : x = y) => h (fun s _ => by rw [e]))]

/-- A diagonal single-qubit gate diag(1, c) on a wire u other than t, seen from t. -/
lemma placed_phase_eq_onTarget (c : ℂ) {u t : Fin w} (hut : u ≠ t) :
    placed (k := 1) !![1, 0; 0, c] (pt u) =
      onTarget t (fun x => (if x u = 1 then c else 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  apply eq_of_bv_diag (fun x => if x u = 1 then c else 1)
  · intro x y
    rw [placed_pt_eq_onTarget, bv_onTarget]
    by_cases h : ∀ s, s ≠ u → x s = y s
    · rw [ite_eq_left h]
      by_cases hxy : x = y
      · subst hxy
        rw [ite_eq_left rfl]
        generalize x u = b
        fin_cases b <;> simp
      · rw [ite_eq_right hxy]
        have hu : x u ≠ y u := fun e => hxy (funext fun s => by
          by_cases hs : s = u
          · rw [hs]; exact e
          · exact h s hs)
        revert hu
        generalize x u = b
        generalize y u = b'
        fin_cases b <;> fin_cases b' <;> simp
    · rw [ite_eq_right h, ite_eq_right (fun (e : x = y) => h (fun s _ => by rw [e]))]
  · intro x y
    exact bv_onTarget_scalar t _ (fun x b => by rw [Function.update_of_ne hut]) x y

end OnTarget


/-! ## Controlled gates as conjugates -/

section Conj

variable {w : ℕ}

/-- CᵏW' = A · CᵏW · B on the target, when A B = 1 and A W B = W'. -/
lemma placed_ctrl_conj {k : ℕ} {A B W W' : Matrix (Fin 2) (Fin 2) ℂ} (hAB : A * B = 1)
    (hW : A * W * B = W') (a : Fin (k + 1) ↪ Fin w) :
    placed (ctrl k (m := 1) W') a =
      placed (k := 1) A (pt (a (Fin.last k))) * placed (ctrl k (m := 1) W) a *
        placed (k := 1) B (pt (a (Fin.last k))) := by
  rw [placed_pt_eq_onTarget, placed_pt_eq_onTarget, placed_ctrl_eq_onTarget,
    placed_ctrl_eq_onTarget, onTarget_mul, onTarget_mul]
  apply onTarget_congr
  intro x _
  split_ifs
  · exact hW.symm
  · rw [mul_one, hAB]

end Conj

/-! ## Appendix A.1: the gate set {X, CX, CCX, F} -/

section AppendixA1

lemma Zg_mul_Zg : Zg * Zg = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Zg, Matrix.mul_apply, Fin.sum_univ_two]

/-- The single-qubit gate ZXF of Appendix A.1. -/
noncomputable def ZXF : Matrix (Fin 2) (Fin 2) ℂ := Zg * X * F

lemma ZXF_def : ZXF = Zg * X * F := rfl

/-- (ZXF)² = I. -/
lemma ZXF_mul_ZXF : ZXF * ZXF = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ZXF, X, Zg, F, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp only [Complex.I_sq, sqrt2_sq_c] <;> ring_nf

/-- X(ZXF)X(ZXF)X = ZXF. -/
lemma X_ZXF_X_ZXF_X : X * ZXF * X * ZXF * X = ZXF := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ZXF, X, Zg, F, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp only [Complex.I_sq, sqrt2_sq_c] <;> ring_nf

/-- (ZXF)X(ZXF)X = −ZF. -/
lemma ZXF_X_ZXF_X : ZXF * X * ZXF * X = -(Zg * F) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ZXF, X, Zg, F, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp only [Complex.I_sq, sqrt2_sq_c] <;> ring_nf

/-- F⁶(XZ)X(ZXF)X(ZXF)F² = FZ. -/
lemma FZ_circuit_on : F ^ 6 * (X * Zg) * X * ZXF * X * ZXF * F ^ 2 = F * Zg := by
  have hA : X * ZXF * X * ZXF = ZXF * X := by
    have h := congrArg (· * X) X_ZXF_X_ZXF_X
    simp only [mul_assoc, X_mul_X, mul_one] at h
    simpa only [mul_assoc] using h
  have h6 : F ^ 6 * F = F * F ^ 6 := by rw [← pow_succ, pow_succ']
  calc F ^ 6 * (X * Zg) * X * ZXF * X * ZXF * F ^ 2
      = F ^ 6 * X * Zg * (X * ZXF * X * ZXF) * F ^ 2 := by simp only [mul_assoc]
    _ = F ^ 6 * X * (Zg * Zg) * X * F * X * F ^ 2 := by rw [hA]; simp only [ZXF_def, mul_assoc]
    _ = F ^ 6 * F * X * F ^ 2 := by
          rw [Zg_mul_Zg, mul_one, mul_assoc (F ^ 6) X X, X_mul_X, mul_one]
    _ = F * (F ^ 6 * X * F ^ 2) := by rw [h6]; simp only [mul_assoc]
    _ = F * Zg := by rw [F6XF2]

lemma ZX_pow_three : (Zg * X) ^ 3 = X * Zg := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [X, Zg, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]

lemma placed_gatesF_X {w : ℕ} (t : Fin w) : placed (k := 1) X (pt t) ∈ circuitMatrices gatesF w :=
  X_mem_gatesF _

lemma placed_gatesF_ZXF {w : ℕ} (t : Fin w) :
    placed (k := 1) ZXF (pt t) ∈ circuitMatrices gatesF w := by
  rw [ZXF_def, placed_mul, placed_mul]
  exact mul_mem_circuitMatrices (mul_mem_circuitMatrices (Zg_mem_gatesF _) (X_mem_gatesF _))
    (F_mem_gatesF' _)

/-- CᵏX with a free wire as its dirty ancilla ([BBC95]). -/
lemma ctrlX_mem_gatesF {k w : ℕ} (a : Fin (k + 1) ↪ Fin w) {t : Fin w}
    (ht : t ∉ Set.range a) : placed (ctrl k (m := 1) X) a ∈ circuitMatrices gatesF w :=
  circuitMatrices_mono toffoliGates_sub_gatesF (ctrlX_mem_toffoli k a ht)

/-- Lemma (Appendix A.1): CᵏZ from CᵏX, as F⁶ · CᵏX · F² on the target. -/
lemma ctrlZ_mem_gatesF {k w : ℕ} (a : Fin (k + 1) ↪ Fin w)
    (hX : placed (ctrl k (m := 1) X) a ∈ circuitMatrices gatesF w) :
    placed (ctrl k (m := 1) Zg) a ∈ circuitMatrices gatesF w := by
  rw [placed_ctrl_conj F6F2 F6XF2 a]
  exact mul_mem_circuitMatrices (mul_mem_circuitMatrices (F_mem_gatesF _ 6) hX) (F_mem_gatesF _ 2)

/-- Lemma (Appendix A.1): Cᵏ(ZXF) from CᵏX, as X(ZXF) · CᵏX · (ZXF)X on the target, using
(ZXF)² = I and X(ZXF)X(ZXF)X = ZXF. -/
lemma ctrlZXF_mem_gatesF {k w : ℕ} (a : Fin (k + 1) ↪ Fin w)
    (hX : placed (ctrl k (m := 1) X) a ∈ circuitMatrices gatesF w) :
    placed (ctrl k (m := 1) ZXF) a ∈ circuitMatrices gatesF w := by
  have hAB : X * ZXF * (ZXF * X) = 1 := by
    rw [mul_assoc, ← mul_assoc ZXF, ZXF_mul_ZXF, one_mul, X_mul_X]
  have hW : X * ZXF * X * (ZXF * X) = ZXF := by
    rw [← mul_assoc, X_ZXF_X_ZXF_X]
  rw [placed_ctrl_conj hAB hW a]
  rw [placed_mul (k := 1) X ZXF, placed_mul (k := 1) ZXF X]
  exact mul_mem_circuitMatrices (mul_mem_circuitMatrices
    (mul_mem_circuitMatrices (placed_gatesF_X _) (placed_gatesF_ZXF _)) hX)
    (mul_mem_circuitMatrices (placed_gatesF_ZXF _) (placed_gatesF_X _))

end AppendixA1


/-! ## Wires for the circuits on c + 2 wires -/

section Wires

variable {N k : ℕ}

lemma not_mem_range_snocEmb {a : Fin k ↪ Fin N} {t : Fin N} (ht : t ∉ Set.range a) {u : Fin N}
    (hu : u ∉ Set.range a) (hut : u ≠ t) : u ∉ Set.range (snocEmb a t ht) := by
  rintro ⟨i, hi⟩
  induction i using Fin.lastCases with
  | last => rw [snocEmb_last] at hi; exact hut hi.symm
  | cast i => rw [snocEmb_castSucc] at hi; exact hu ⟨i, hi⟩

lemma placed_cf_eq_onTarget (W : Matrix (Fin 2) (Fin 2) ℂ) {p q : Fin N} (h : p ≠ q) :
    placed (ctrl 1 (m := 1) W) (pair p q h) = onTarget q (fun x => if x p = 1 then W else 1) := by
  rw [placed_ctrl_eq_onTarget]
  simp only [Fin.forall_fin_one]
  rfl

end Wires

section Wires2

variable (c : ℕ)

/-- The target wire, the last one. -/
abbrev tW : Fin (c + 2) := Fin.last (c + 1)

/-- The last control wire. -/
abbrev qW : Fin (c + 2) := Fin.castSucc (Fin.last c)

lemma ccs_ne_last (i : Fin c) : Fin.castSucc (Fin.castSucc i) ≠ tW c :=
  Fin.castSucc_ne_last _

lemma ccs_ne_q (i : Fin c) : Fin.castSucc (Fin.castSucc i) ≠ qW c := fun h =>
  Fin.castSucc_ne_last i (Fin.castSucc_injective _ h)

lemma qW_ne_tW : qW c ≠ tW c := Fin.castSucc_ne_last _

lemma tW_not_mem_cc : tW c ∉ Set.range (Fin.castSuccEmb.trans Fin.castSuccEmb : Fin c ↪ Fin (c + 2)) := by
  rintro ⟨i, hi⟩
  exact ccs_ne_last c i hi

lemma qW_not_mem_cc : qW c ∉ Set.range (Fin.castSuccEmb.trans Fin.castSuccEmb : Fin c ↪ Fin (c + 2)) := by
  rintro ⟨i, hi⟩
  exact ccs_ne_q c i hi

lemma tW_not_mem_cs : tW c ∉ Set.range ((Fin.succEmb c).trans Fin.castSuccEmb : Fin c ↪ Fin (c + 2)) := by
  rintro ⟨i, hi⟩
  exact Fin.castSucc_ne_last _ hi

/-- Controls: all but the last control; target: the target wire. -/
def embP : Fin (c + 1) ↪ Fin (c + 2) := snocEmb _ (tW c) (tW_not_mem_cc c)

/-- Controls: all but the first control; target: the target wire. -/
def embR : Fin (c + 1) ↪ Fin (c + 2) := snocEmb _ (tW c) (tW_not_mem_cs c)

/-- Controls: all but the last control; target: the last control wire. -/
def embZ : Fin (c + 1) ↪ Fin (c + 2) := snocEmb _ (qW c) (qW_not_mem_cc c)

/-- Control: the last control wire; target: the target wire. -/
def embQT : Fin 2 ↪ Fin (c + 2) := pair (qW c) (tW c) (qW_ne_tW c)

lemma zero_ne_tW : (0 : Fin (c + 2)) ≠ tW c := by
  intro h
  have := congrArg Fin.val h
  simp at this

/-- Control: the first control wire; target: the target wire. -/
def emb0T : Fin 2 ↪ Fin (c + 2) := pair 0 (tW c) (zero_ne_tW c)

lemma qW_not_mem_embP : qW c ∉ Set.range (embP c) :=
  not_mem_range_snocEmb _ (qW_not_mem_cc c) (qW_ne_tW c)

lemma zero_not_mem_embR : (0 : Fin (c + 2)) ∉ Set.range (embR c) := by
  refine not_mem_range_snocEmb _ ?_ (zero_ne_tW c)
  rintro ⟨i, hi⟩
  have := congrArg Fin.val hi
  simp at this

lemma tW_not_mem_embZ : tW c ∉ Set.range (embZ c) :=
  not_mem_range_snocEmb _ (tW_not_mem_cc c) (qW_ne_tW c).symm

end Wires2

/-! ## Appendix A.1: the two-level operators on c + 2 ≥ 2 wires -/

section A1Circuits

variable (c : ℕ)

lemma cfF_placed {w : ℕ} (e : Fin 2 ↪ Fin w) (n : ℕ) :
    placed (ctrl 1 (m := 1) (F ^ n)) e ∈ circuitMatrices gatesF w := by
  rw [ctrl_pow', placed_pow]
  exact pow_mem_circuitMatrices (placed_mem_of_mem cfF_mem e) n

/-- Proposition (Appendix A.1): the fully controlled ZX (the paper's circuit for XZ, which in
time order is CᶜX, CF², CᶜX, CF⁶, i.e. Cⁿ⁻²X with n = c + 2, and so gives F⁶XF²X = ZX) on c + 2
wires. -/
lemma ctrl_ZX_eq : ctrl (c + 1) (m := 1) (Zg * X) =
    placed (ctrl 1 (m := 1) (F ^ 6)) (embQT c) * placed (ctrl c (m := 1) X) (embP c) *
      placed (ctrl 1 (m := 1) (F ^ 2)) (embQT c) * placed (ctrl c (m := 1) X) (embP c) := by
  rw [ctrl_eq_onTarget, embQT, placed_cf_eq_onTarget, placed_cf_eq_onTarget,
    placed_ctrl_eq_onTarget]
  simp only [embP, snocEmb_last, snocEmb_castSucc]
  rw [onTarget_mul, onTarget_mul, onTarget_mul]
  apply onTarget_congr
  intro x _
  simp only [Fin.forall_fin_succ', Function.Embedding.trans_apply, Fin.castSuccEmb_apply, qW]
  by_cases hP : ∀ i : Fin c, x (Fin.castSucc (Fin.castSucc i)) = 1 <;>
    by_cases hq : x (Fin.castSucc (Fin.last c)) = 1
  · rw [if_pos ⟨hP, hq⟩, if_pos hq, if_pos hP, if_pos hq, F6XF2]
  · rw [if_neg (fun h => hq h.2), if_neg hq, if_pos hP, if_neg hq, one_mul, mul_one, X_mul_X]
  · rw [if_neg (fun h => hP h.1), if_pos hq, if_neg hP, if_pos hq, mul_one, mul_one, F6F2]
  · rw [if_neg (fun h => hq h.2), if_neg hq, if_neg hP, if_neg hq, one_mul, one_mul, one_mul]

lemma ctrl_ZX_mem : ctrl (c + 1) (m := 1) (Zg * X) ∈ circuitMatrices gatesF (c + 2) := by
  rw [ctrl_ZX_eq]
  have hX := ctrlX_mem_gatesF (embP c) (qW_not_mem_embP c)
  exact mul_mem_circuitMatrices (mul_mem_circuitMatrices (mul_mem_circuitMatrices
    (cfF_placed _ 6) hX) (cfF_placed _ 2)) hX

lemma ctrl_XZ_mem : ctrl (c + 1) (m := 1) (X * Zg) ∈ circuitMatrices gatesF (c + 2) := by
  rw [← ZX_pow_three, ctrl_pow']
  exact pow_mem_circuitMatrices (ctrl_ZX_mem c) 3

end A1Circuits


/-! ## A controlled phase seen from a free wire -/

section CtrlPhase

variable {w k : ℕ}

/-- A controlled diag(1, c) acts on any wire t outside its wires as the scalar c when all its
controls and its target are 1. -/
lemma placed_ctrlphase_eq_onTarget (c : ℂ) (a : Fin (k + 1) ↪ Fin w) {t : Fin w}
    (ht : t ∉ Set.range a) :
    placed (ctrl k (m := 1) !![1, 0; 0, c]) a =
      onTarget t (fun x => (if (∀ i : Fin k, x (a (Fin.castSucc i)) = 1) ∧ x (a (Fin.last k)) = 1
        then c else 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hne : ∀ j, a j ≠ t := fun j h => ht ⟨j, h⟩
  have hcl : ∀ i : Fin k, a (Fin.castSucc i) ≠ a (Fin.last k) :=
    fun i => a.injective.ne (Fin.castSucc_ne_last i)
  apply eq_of_bv_diag (fun x => if (∀ i : Fin k, x (a (Fin.castSucc i)) = 1) ∧
    x (a (Fin.last k)) = 1 then c else 1)
  · intro x y
    rw [placed_ctrl_eq_onTarget, bv_onTarget]
    have hc : (∀ i : Fin k, Function.update x (a (Fin.last k)) 0 (a (Fin.castSucc i)) = 1) ↔
        ∀ i : Fin k, x (a (Fin.castSucc i)) = 1 :=
      forall_congr' fun i => by rw [Function.update_of_ne (hcl i)]
    by_cases h : ∀ s, s ≠ a (Fin.last k) → x s = y s
    · rw [ite_eq_left h]
      by_cases hP : ∀ i : Fin k, x (a (Fin.castSucc i)) = 1
      · rw [if_pos (hc.2 hP)]
        by_cases hxy : x = y
        · subst hxy
          rw [ite_eq_left rfl]
          generalize x (a (Fin.last k)) = b
          fin_cases b <;> simp [hP]
        · rw [ite_eq_right hxy]
          have hu : x (a (Fin.last k)) ≠ y (a (Fin.last k)) := fun e => hxy (funext fun s => by
            by_cases hs : s = a (Fin.last k)
            · rw [hs]; exact e
            · exact h s hs)
          revert hu
          generalize x (a (Fin.last k)) = b
          generalize y (a (Fin.last k)) = b'
          fin_cases b <;> fin_cases b' <;> simp
      · rw [if_neg (fun h' => hP (hc.1 h'))]
        by_cases hxy : x = y
        · subst hxy
          rw [ite_eq_left rfl, if_neg (fun h' => hP h'.1), Matrix.one_apply_eq]
        · rw [ite_eq_right hxy]
          have hu : x (a (Fin.last k)) ≠ y (a (Fin.last k)) := fun e => hxy (funext fun s => by
            by_cases hs : s = a (Fin.last k)
            · rw [hs]; exact e
            · exact h s hs)
          exact Matrix.one_apply_ne hu
    · rw [ite_eq_right h, ite_eq_right (fun (e : x = y) => h (fun s _ => by rw [e]))]
  · intro x y
    exact bv_onTarget_scalar t _ (fun x b => by
      simp only [Function.update_of_ne (hne _)]) x y

end CtrlPhase

/-! ## Appendix A.1: ZF and FZ on c + 3 ≥ 3 wires -/

section A1ZF

variable (c : ℕ)

lemma zero_not_mem_embR' : (0 : Fin (c + 3)) ∉ Set.range (embR (c + 1)) :=
  zero_not_mem_embR (c + 1)

lemma qW_not_mem_emb0T : qW (c + 1) ∉ Set.range (emb0T (c + 1)) := by
  rintro ⟨i, hi⟩
  fin_cases i
  · change (0 : Fin (c + 3)) = qW (c + 1) at hi
    have := congrArg Fin.val hi
    simp at this
  · exact qW_ne_tW (c + 1) hi.symm

lemma CX_emb0T_mem : placed (ctrl 1 (m := 1) X) (emb0T (c + 1)) ∈ circuitMatrices gatesF (c + 3) := by
  rw [ctrl1_X]
  exact CX_mem_gatesF _

/-- The three control conditions of the ZF and FZ circuits, with A = {first control} and
B = the other controls. -/
lemma conds (x : Fin (c + 3) → Fin 2) :
    ((∀ i : Fin (c + 2), x (Fin.castSucc i) = 1) ↔
      x 0 = 1 ∧ ∀ i : Fin (c + 1), x (Fin.castSucc (Fin.succ i)) = 1) ∧
    (((∀ i : Fin (c + 1), x (Fin.castSucc (Fin.castSucc i)) = 1) ∧
      x (Fin.castSucc (Fin.last (c + 1))) = 1) ↔
      x 0 = 1 ∧ ∀ i : Fin (c + 1), x (Fin.castSucc (Fin.succ i)) = 1) := by
  have h1 : (∀ i : Fin (c + 2), x (Fin.castSucc i) = 1) ↔
      x 0 = 1 ∧ ∀ i : Fin (c + 1), x (Fin.castSucc (Fin.succ i)) = 1 := by
    rw [Fin.forall_fin_succ, Fin.castSucc_zero]
  refine ⟨h1, ?_⟩
  rw [← h1, Fin.forall_fin_succ' (P := fun i => x (Fin.castSucc i) = 1)]

/-- Proposition (Appendix A.1): the fully controlled ZF on c + 3 wires, as
Cᴬᴮ'Z · Cᴮ(ZXF) · Cᴬ X · Cᴮ(ZXF) · Cᴬ X. -/
lemma ctrl_ZF_eq : ctrl (c + 2) (m := 1) (Zg * F) =
    placed (ctrl (c + 1) (m := 1) Zg) (embZ (c + 1)) *
      placed (ctrl (c + 1) (m := 1) ZXF) (embR (c + 1)) *
      placed (ctrl 1 (m := 1) X) (emb0T (c + 1)) *
      placed (ctrl (c + 1) (m := 1) ZXF) (embR (c + 1)) *
      placed (ctrl 1 (m := 1) X) (emb0T (c + 1)) := by
  rw [ctrl_eq_onTarget, show Zg = !![1, 0; 0, -1] from rfl,
    placed_ctrlphase_eq_onTarget (-1) (embZ (c + 1)) (tW_not_mem_embZ (c + 1)),
    ← show Zg = !![1, 0; 0, -1] from rfl, emb0T, placed_cf_eq_onTarget,
    placed_ctrl_eq_onTarget]
  simp only [embZ, embR, snocEmb_last, snocEmb_castSucc, Function.Embedding.trans_apply,
    Fin.castSuccEmb_apply, Fin.coe_succEmb, qW]
  rw [onTarget_mul, onTarget_mul, onTarget_mul, onTarget_mul]
  apply onTarget_congr
  intro x _
  by_cases hA : x 0 = 1 <;> by_cases hB : ∀ i : Fin (c + 1), x (Fin.castSucc (Fin.succ i)) = 1
  · rw [if_pos ((conds c x).1.2 ⟨hA, hB⟩), if_pos ((conds c x).2.2 ⟨hA, hB⟩), if_pos hB, if_pos hA, smul_mul_assoc, one_mul,
      smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, ZXF_X_ZXF_X, neg_smul, one_smul, neg_neg]
  · rw [if_neg (fun h => hB ((conds c x).1.1 h).2), if_neg (fun h => hB ((conds c x).2.1 h).2), if_neg hB, if_pos hA, one_smul,
      one_mul, one_mul, mul_one, X_mul_X]
  · rw [if_neg (fun h => hA ((conds c x).1.1 h).1), if_neg (fun h => hA ((conds c x).2.1 h).1), if_pos hB, if_neg hA, one_smul,
      one_mul, mul_one, mul_one, ZXF_mul_ZXF]
  · rw [if_neg (fun h => hA ((conds c x).1.1 h).1), if_neg (fun h => hA ((conds c x).2.1 h).1), if_neg hB, if_neg hA, one_smul,
      one_mul, one_mul, one_mul, one_mul]

lemma ctrl_ZF_mem : ctrl (c + 2) (m := 1) (Zg * F) ∈ circuitMatrices gatesF (c + 3) := by
  rw [ctrl_ZF_eq]
  have hZ := ctrlZ_mem_gatesF _ (ctrlX_mem_gatesF (embZ (c + 1)) (tW_not_mem_embZ (c + 1)))
  have hR := ctrlZXF_mem_gatesF _ (ctrlX_mem_gatesF (embR (c + 1)) (zero_not_mem_embR' c))
  exact mul_mem_circuitMatrices (mul_mem_circuitMatrices (mul_mem_circuitMatrices
    (mul_mem_circuitMatrices hZ hR) (CX_emb0T_mem c)) hR) (CX_emb0T_mem c)

/-- Proposition (Appendix A.1): the fully controlled FZ on c + 3 wires, as
F⁶ · Cᴬᴮ(XZ) · Cᴬ X · Cᴮ(ZXF) · Cᴬ X · Cᴮ(ZXF) · F² on the target. -/
lemma ctrl_FZ_eq : ctrl (c + 2) (m := 1) (F * Zg) =
    placed (k := 1) (F ^ 6) (pt (tW (c + 1))) * ctrl (c + 2) (m := 1) (X * Zg) *
      placed (ctrl 1 (m := 1) X) (emb0T (c + 1)) *
      placed (ctrl (c + 1) (m := 1) ZXF) (embR (c + 1)) *
      placed (ctrl 1 (m := 1) X) (emb0T (c + 1)) *
      placed (ctrl (c + 1) (m := 1) ZXF) (embR (c + 1)) *
      placed (k := 1) (F ^ 2) (pt (tW (c + 1))) := by
  rw [ctrl_eq_onTarget, ctrl_eq_onTarget, placed_pt_eq_onTarget, placed_pt_eq_onTarget, emb0T,
    placed_cf_eq_onTarget, placed_ctrl_eq_onTarget]
  simp only [embR, snocEmb_last, snocEmb_castSucc, Function.Embedding.trans_apply,
    Fin.castSuccEmb_apply, Fin.coe_succEmb]
  rw [onTarget_mul, onTarget_mul, onTarget_mul, onTarget_mul, onTarget_mul, onTarget_mul]
  apply onTarget_congr
  intro x _
  by_cases hA : x 0 = 1 <;> by_cases hB : ∀ i : Fin (c + 1), x (Fin.castSucc (Fin.succ i)) = 1
  · rw [if_pos ((conds c x).1.2 ⟨hA, hB⟩), if_pos ((conds c x).1.2 ⟨hA, hB⟩), if_pos hB, if_pos hA, FZ_circuit_on]
  · rw [if_neg (fun h => hB ((conds c x).1.1 h).2), if_neg (fun h => hB ((conds c x).1.1 h).2), if_neg hB, if_pos hA]
    simp only [mul_one]
    rw [mul_assoc (F ^ 6), X_mul_X, mul_one, F6F2]
  · rw [if_neg (fun h => hA ((conds c x).1.1 h).1), if_neg (fun h => hA ((conds c x).1.1 h).1), if_pos hB, if_neg hA, mul_one,
      mul_one, mul_one, mul_assoc (F ^ 6), ZXF_mul_ZXF, mul_one, F6F2]
  · rw [if_neg (fun h => hA ((conds c x).1.1 h).1), if_neg (fun h => hA ((conds c x).1.1 h).1), if_neg hB, if_neg hA, mul_one,
      mul_one, mul_one, mul_one, mul_one, F6F2]

lemma ctrl_FZ_mem : ctrl (c + 2) (m := 1) (F * Zg) ∈ circuitMatrices gatesF (c + 3) := by
  rw [ctrl_FZ_eq]
  have hR := ctrlZXF_mem_gatesF _ (ctrlX_mem_gatesF (embR (c + 1)) (zero_not_mem_embR' c))
  exact mul_mem_circuitMatrices (mul_mem_circuitMatrices (mul_mem_circuitMatrices
    (mul_mem_circuitMatrices (mul_mem_circuitMatrices (mul_mem_circuitMatrices
      (F_mem_gatesF _ 6) (ctrl_XZ_mem (c + 1))) (CX_emb0T_mem c)) hR) (CX_emb0T_mem c)) hR)
    (F_mem_gatesF _ 2)

end A1ZF


/-! ## Appendix A.2: 2 × 2 identities -/

section A2Ids

open Complex in
lemma iX_cube : (I • X) ^ 3 = (-I) • X := by
  rw [smul_pow, show I ^ 3 = -I by rw [pow_succ, I_sq]; ring,
    show X ^ 3 = X by rw [pow_succ, sq, X_mul_X, one_mul]]

open Complex in
lemma iX_pow_four : (I • X) ^ 4 = 1 := by
  rw [smul_pow, Complex.I_pow_four, one_smul, show 4 = 2 * 2 from rfl, pow_mul, sq X, X_mul_X,
    one_pow]

lemma S_mul_S_pow_three : S * S ^ 3 = 1 := by
  rw [← pow_succ', pow_succ, S_pow_three_mul_S]

/-- Brute force on 2 × 2 matrices over ℤ[i]/2. -/
macro "brute2" : tactic => `(tactic| (
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, omegaH_apply,
    Matrix.neg_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [S, X, Zg, σ] <;> ring_nf <;> simp [Complex.I_sq] <;>
    ring_nf))

lemma iX_one : omegaH * S ^ 2 * omegaH = Complex.I • X := by
  rw [sq]; brute2

lemma iX_AB : omegaH ^ 7 * (Complex.I • X) ^ 3 * S * (Complex.I • X) * S ^ 3 * omegaH =
    Complex.I • X := by
  rw [omegaH_pow_seven, iX_cube, S_pow_three]; brute2

lemma iX_A : omegaH ^ 7 * S * S ^ 3 * omegaH = 1 := by
  rw [mul_assoc (omegaH ^ 7) S, S_mul_S_pow_three, mul_one, omegaH_pow_seven_mul]

lemma iX_B : omegaH ^ 7 * (Complex.I • X) ^ 3 * (Complex.I • X) * omegaH = 1 := by
  rw [mul_assoc (omegaH ^ 7), ← pow_succ, iX_pow_four, mul_one, omegaH_pow_seven_mul]

lemma iZ_conj : omegaH ^ 7 * (Complex.I • X) * omegaH = Complex.I • Zg := by
  rw [omegaH_pow_seven]; brute2

lemma Z_conj_WS : omegaH ^ 7 * X * omegaH = Zg := by
  rw [omegaH_pow_seven]; brute2

lemma cw_on : Zg * omegaH ^ 7 * S * omegaH * S = S * omegaH := by
  rw [omegaH_pow_seven]; brute2

lemma wSH_pow_three : (S * omegaH) ^ 3 = -1 := by
  rw [pow_succ, sq]; brute2

lemma wSH_pow_six : (S * omegaH) ^ 6 = 1 := by
  rw [show 6 = 3 * 2 from rfl, pow_mul, wSH_pow_three, neg_one_sq]

lemma wSH_step : Complex.I • Zg * S * (S * omegaH) * S ^ 3 * (S * omegaH) ^ 5 = S * omegaH := by
  rw [show (S * omegaH) ^ 5 = -((S * omegaH) * (S * omegaH)) by
    rw [show 5 = 3 + 2 from rfl, pow_add, wSH_pow_three, sq, neg_one_mul], S_pow_three]
  brute2

lemma wSH_A : S * omegaH * (S * omegaH) ^ 5 = 1 := by
  rw [← pow_succ', wSH_pow_six]

lemma wHS_conj : omegaH ^ 7 * (S * omegaH) * omegaH = omegaH * S := by
  rw [omegaH_pow_seven]; brute2

end A2Ids


/-! ## Appendix A.2: the circuits over {X, CX, CCX, ωH, S} -/

section A2Circuits

variable {w : ℕ}

/-- CS on two wires a, with a free wire r as its dirty ancilla (Proposition 4.6). -/
lemma cs_mem_gen (a : Fin 2 ↪ Fin w) {r : Fin w} (hr : r ∉ Set.range a) (e : ℕ) :
    placed (ctrl 1 (m := 1) (S ^ e)) a ∈ circuitMatrices gatesWS w := by
  have h0 : a 0 ≠ a 1 := a.injective.ne (by decide)
  have ea : a = (Fin.castAddEmb 1 : Fin (1 + 1) ↪ Fin (1 + 1 + 1)).trans
      (emb3 (a 0) (a 1) r h0 (fun h => hr ⟨0, h⟩) (fun h => hr ⟨1, h⟩)) := by
    ext i
    fin_cases i <;> rfl
  rw [ctrl_pow', placed_pow, ea, ← placed_placed]
  exact pow_mem_circuitMatrices (placed_mem_of_mem cs_mem _) e

lemma ctrlX_mem_gatesWS {k : ℕ} (a : Fin (k + 1) ↪ Fin w) {t : Fin w}
    (ht : t ∉ Set.range a) : placed (ctrl k (m := 1) X) a ∈ circuitMatrices gatesWS w :=
  circuitMatrices_mono toffoliGates_sub_gatesWS (ctrlX_mem_toffoli k a ht)

lemma cx_mem_gatesWS (a : Fin 2 ↪ Fin w) :
    placed (ctrl 1 (m := 1) X) a ∈ circuitMatrices gatesWS w := by
  rw [ctrl1_X]
  exact CX_mem_gatesWS a

/-- Lemma (Appendix A.2): CᵏZ from CᵏX, as (ωH)† · CᵏX · ωH on the target. -/
lemma ctrlZ_mem_gatesWS {k : ℕ} (a : Fin (k + 1) ↪ Fin w)
    (hX : placed (ctrl k (m := 1) X) a ∈ circuitMatrices gatesWS w) :
    placed (ctrl k (m := 1) Zg) a ∈ circuitMatrices gatesWS w := by
  rw [placed_ctrl_conj omegaH_pow_seven_mul Z_conj_WS a]
  exact mul_mem_circuitMatrices (mul_mem_circuitMatrices (omegaH_mem_gatesWS _ 7) hX)
    (omegaH_mem_gatesWS' _)

lemma ctrl_zero_eq_placed (W : Matrix (Fin 2) (Fin 2) ℂ) :
    ctrl 0 (m := 1) W = placed (k := 1) W (pt (Fin.last 0)) := by
  rw [ctrl_eq_onTarget, placed_pt_eq_onTarget]
  apply onTarget_congr
  intro x _
  exact if_pos (fun i => i.elim0)

/-- iX on one qubit: (ωH) S² (ωH). -/
lemma ctrl_iX_zero : ctrl 0 (m := 1) (Complex.I • X) ∈ circuitMatrices gatesWS (0 + 1) := by
  rw [ctrl_zero_eq_placed, ← iX_one, placed_mul (k := 1) (omegaH * S ^ 2) omegaH,
    placed_mul (k := 1) omegaH (S ^ 2)]
  exact mul_mem_circuitMatrices (mul_mem_circuitMatrices (omegaH_mem_gatesWS' _)
    (S_mem_gatesWS _ 2)) (omegaH_mem_gatesWS' _)

/-- C(iX) on two qubits: S on the control, then CX. -/
lemma ctrl_iX_one_eq : ctrl 1 (m := 1) (Complex.I • X) =
    ctrl 1 (m := 1) X * placed (k := 1) S (pt 0) := by
  rw [ctrl_eq_onTarget, ctrl_eq_onTarget, show S = !![1, 0; 0, Complex.I] from rfl,
    placed_phase_eq_onTarget Complex.I (u := 0) (t := Fin.last 1) (by decide), onTarget_mul]
  apply onTarget_congr
  intro x _
  have hc : (∀ i : Fin 1, x (Fin.castSucc i) = 1) ↔ x 0 = 1 := by
    rw [Fin.forall_fin_one]; rfl
  by_cases h : x 0 = 1
  · rw [if_pos (hc.2 h), if_pos (hc.2 h), if_pos h, mul_smul_comm, mul_one]
  · rw [if_neg (fun h' => h (hc.1 h')), if_neg (fun h' => h (hc.1 h')), if_neg h, one_smul,
      mul_one]

lemma ctrl_iX_one : ctrl 1 (m := 1) (Complex.I • X) ∈ circuitMatrices gatesWS (1 + 1) := by
  rw [ctrl_iX_one_eq]
  have hX := cx_mem_gatesWS (Function.Embedding.refl (Fin (1 + 1)))
  rw [placed_refl] at hX
  exact mul_mem_circuitMatrices hX (S_mem_gatesWS' _)

variable (c : ℕ)

lemma zero_ne_qW : (0 : Fin (c + 3)) ≠ qW (c + 1) := by
  intro h
  have := congrArg Fin.val h
  simp at this

lemma zero_not_mem_embQT : (0 : Fin (c + 3)) ∉ Set.range (embQT (c + 1)) := by
  rintro ⟨i, hi⟩
  fin_cases i
  · exact zero_ne_qW c hi.symm
  · exact zero_ne_tW (c + 1) hi.symm

/-- Proposition (Appendix A.2): Cᵏ(iX) for k ≥ 2, as
(ωH)† · Cᴮ(−iX) · Cᴬ S · Cᴮ(iX) · Cᴬ S† · ωH with A = {first control}. -/
lemma ctrl_iX_step_eq : ctrl (c + 2) (m := 1) (Complex.I • X) =
    placed (k := 1) (omegaH ^ 7) (pt (tW (c + 1))) *
      placed (ctrl (c + 1) (m := 1) ((Complex.I • X) ^ 3)) (embR (c + 1)) *
      placed (ctrl 1 (m := 1) S) (emb0T (c + 1)) *
      placed (ctrl (c + 1) (m := 1) (Complex.I • X)) (embR (c + 1)) *
      placed (ctrl 1 (m := 1) (S ^ 3)) (emb0T (c + 1)) *
      placed (k := 1) omegaH (pt (tW (c + 1))) := by
  rw [ctrl_eq_onTarget, placed_pt_eq_onTarget, placed_pt_eq_onTarget, emb0T,
    placed_cf_eq_onTarget, placed_cf_eq_onTarget, placed_ctrl_eq_onTarget,
    placed_ctrl_eq_onTarget]
  simp only [embR, snocEmb_last, snocEmb_castSucc, Function.Embedding.trans_apply,
    Fin.castSuccEmb_apply, Fin.coe_succEmb]
  rw [onTarget_mul, onTarget_mul, onTarget_mul, onTarget_mul, onTarget_mul]
  apply onTarget_congr
  intro x _
  by_cases hA : x 0 = 1 <;> by_cases hB : ∀ i : Fin (c + 1), x (Fin.castSucc (Fin.succ i)) = 1
  · rw [if_pos ((conds c x).1.2 ⟨hA, hB⟩), if_pos hB, if_pos hB, if_pos hA, if_pos hA]
    exact iX_AB.symm
  · rw [if_neg (fun h => hB ((conds c x).1.1 h).2), if_neg hB, if_neg hB, if_pos hA, if_pos hA]
    simp only [mul_one]
    exact iX_A.symm
  · rw [if_neg (fun h => hA ((conds c x).1.1 h).1), if_pos hB, if_pos hB, if_neg hA, if_neg hA]
    simp only [mul_one]
    exact iX_B.symm
  · rw [if_neg (fun h => hA ((conds c x).1.1 h).1), if_neg hB, if_neg hB, if_neg hA, if_neg hA]
    simp only [mul_one]
    exact omegaH_pow_seven_mul.symm

lemma ctrl_iX_step (h : ctrl (c + 1) (m := 1) (Complex.I • X) ∈ circuitMatrices gatesWS (c + 2)) :
    ctrl (c + 2) (m := 1) (Complex.I • X) ∈ circuitMatrices gatesWS (c + 3) := by
  rw [ctrl_iX_step_eq]
  have hB := placed_mem_of_mem h (embR (c + 1))
  have hB3 : placed (ctrl (c + 1) (m := 1) ((Complex.I • X) ^ 3)) (embR (c + 1)) ∈
      circuitMatrices gatesWS (c + 3) := by
    rw [ctrl_pow', placed_pow]
    exact pow_mem_circuitMatrices hB 3
  have hS1 := cs_mem_gen (emb0T (c + 1)) (qW_not_mem_emb0T c) 1
  have hS3 := cs_mem_gen (emb0T (c + 1)) (qW_not_mem_emb0T c) 3
  rw [pow_one] at hS1
  exact mul_mem_circuitMatrices (mul_mem_circuitMatrices (mul_mem_circuitMatrices
    (mul_mem_circuitMatrices (mul_mem_circuitMatrices (omegaH_mem_gatesWS _ 7) hB3) hS1) hB)
      hS3) (omegaH_mem_gatesWS' _)

/-- Proposition (Appendix A.2): the n-qubit two-level iX, as Cⁿ⁻¹(iX), without ancillas. -/
theorem ctrl_iX_mem : ∀ k, ctrl k (m := 1) (Complex.I • X) ∈ circuitMatrices gatesWS (k + 1)
  | 0 => ctrl_iX_zero
  | 1 => ctrl_iX_one
  | c + 2 => ctrl_iX_step c (ctrl_iX_mem (c + 1))

/-- Proposition (Appendix A.2): Cᵏ(iZ) = (ωH)† · Cᵏ(iX) · ωH on the target. -/
theorem ctrl_iZ_mem (k : ℕ) :
    ctrl k (m := 1) (Complex.I • Zg) ∈ circuitMatrices gatesWS (k + 1) := by
  rw [← placed_refl (ctrl k (m := 1) (Complex.I • Zg)),
    placed_ctrl_conj omegaH_pow_seven_mul iZ_conj]
  exact mul_mem_circuitMatrices (mul_mem_circuitMatrices (omegaH_mem_gatesWS _ 7)
    (placed_mem_of_mem (ctrl_iX_mem k) _)) (omegaH_mem_gatesWS' _)

end A2Circuits


/-! ## Appendix A.2: ωSH and ωHS on n ≥ 3 qubits -/

section A2wSH

variable {w : ℕ}

/-- The 2-qubit circuit of Appendix A.2: C(ωSH) = CZ · (ωH)† · CS · ωH · CS on the target. -/
lemma cw2_eq (a : Fin 2 ↪ Fin w) :
    placed (ctrl 1 (m := 1) (S * omegaH)) a =
      placed (ctrl 1 (m := 1) Zg) a * placed (k := 1) (omegaH ^ 7) (pt (a (Fin.last 1))) *
        placed (ctrl 1 (m := 1) S) a * placed (k := 1) omegaH (pt (a (Fin.last 1))) *
        placed (ctrl 1 (m := 1) S) a := by
  rw [placed_ctrl_eq_onTarget, placed_ctrl_eq_onTarget, placed_ctrl_eq_onTarget,
    placed_pt_eq_onTarget, placed_pt_eq_onTarget, onTarget_mul, onTarget_mul, onTarget_mul,
    onTarget_mul]
  apply onTarget_congr
  intro x _
  by_cases h : ∀ i : Fin 1, x (a (Fin.castSucc i)) = 1
  · rw [if_pos h, if_pos h, if_pos h]
    exact cw_on.symm
  · rw [if_neg h, if_neg h, if_neg h]
    simp only [mul_one, one_mul]
    exact omegaH_pow_seven_mul.symm

/-- With a free wire r as dirty ancilla, C(ωSH) on two wires a is a circuit. -/
lemma cw2_mem (a : Fin 2 ↪ Fin w) {r : Fin w} (hr : r ∉ Set.range a) :
    placed (ctrl 1 (m := 1) (S * omegaH)) a ∈ circuitMatrices gatesWS w := by
  rw [cw2_eq]
  have hS := cs_mem_gen a hr 1
  rw [pow_one] at hS
  exact mul_mem_circuitMatrices (mul_mem_circuitMatrices (mul_mem_circuitMatrices
    (mul_mem_circuitMatrices (ctrlZ_mem_gatesWS a (cx_mem_gatesWS a)) (omegaH_mem_gatesWS _ 7))
      hS) (omegaH_mem_gatesWS' _)) hS

variable (c : ℕ)

/-- Proposition (Appendix A.2): Cᵏ(ωSH) for k ≥ 2, as
Cᵏ(iZ) · Cᶜ S · Cᴬ(ωSH) · Cᶜ S† · Cᴬ(ωSH)† with c the last control and A the others. -/
lemma ctrl_wSH_step_eq : ctrl (c + 2) (m := 1) (S * omegaH) =
    ctrl (c + 2) (m := 1) (Complex.I • Zg) * placed (ctrl 1 (m := 1) S) (embQT (c + 1)) *
      placed (ctrl (c + 1) (m := 1) (S * omegaH)) (embP (c + 1)) *
      placed (ctrl 1 (m := 1) (S ^ 3)) (embQT (c + 1)) *
      placed (ctrl (c + 1) (m := 1) ((S * omegaH) ^ 5)) (embP (c + 1)) := by
  rw [ctrl_eq_onTarget, ctrl_eq_onTarget, embQT, placed_cf_eq_onTarget, placed_cf_eq_onTarget,
    placed_ctrl_eq_onTarget, placed_ctrl_eq_onTarget]
  simp only [embP, snocEmb_last, snocEmb_castSucc]
  rw [onTarget_mul, onTarget_mul, onTarget_mul, onTarget_mul]
  apply onTarget_congr
  intro x _
  simp only [Function.Embedding.trans_apply, Fin.castSuccEmb_apply, qW]
  have hc : (∀ i : Fin (c + 2), x (Fin.castSucc i) = 1) ↔
      (∀ i : Fin (c + 1), x (Fin.castSucc (Fin.castSucc i)) = 1) ∧
        x (Fin.castSucc (Fin.last (c + 1))) = 1 := Fin.forall_fin_succ'
  by_cases hP : ∀ i : Fin (c + 1), x (Fin.castSucc (Fin.castSucc i)) = 1 <;>
    by_cases hq : x (Fin.castSucc (Fin.last (c + 1))) = 1
  · rw [if_pos (hc.2 ⟨hP, hq⟩), if_pos (hc.2 ⟨hP, hq⟩), if_pos hq, if_pos hq, if_pos hP, if_pos hP]
    exact wSH_step.symm
  · rw [if_neg (fun h => hq (hc.1 h).2), if_neg (fun h => hq (hc.1 h).2), if_neg hq, if_neg hq, if_pos hP,
      if_pos hP]
    simp only [mul_one, one_mul]
    exact wSH_A.symm
  · rw [if_neg (fun h => hP (hc.1 h).1), if_neg (fun h => hP (hc.1 h).1), if_pos hq, if_pos hq, if_neg hP,
      if_neg hP]
    simp only [mul_one, one_mul]
    exact S_mul_S_pow_three.symm
  · rw [if_neg (fun h => hP (hc.1 h).1), if_neg (fun h => hP (hc.1 h).1), if_neg hq, if_neg hq, if_neg hP,
      if_neg hP]
    simp only [mul_one]

lemma ctrl_wSH_step
    (hA : placed (ctrl (c + 1) (m := 1) (S * omegaH)) (embP (c + 1)) ∈
      circuitMatrices gatesWS (c + 3)) :
    ctrl (c + 2) (m := 1) (S * omegaH) ∈ circuitMatrices gatesWS (c + 3) := by
  rw [ctrl_wSH_step_eq]
  have hA5 : placed (ctrl (c + 1) (m := 1) ((S * omegaH) ^ 5)) (embP (c + 1)) ∈
      circuitMatrices gatesWS (c + 3) := by
    rw [ctrl_pow', placed_pow]
    exact pow_mem_circuitMatrices hA 5
  have hS1 := cs_mem_gen (embQT (c + 1)) (zero_not_mem_embQT c) 1
  have hS3 := cs_mem_gen (embQT (c + 1)) (zero_not_mem_embQT c) 3
  rw [pow_one] at hS1
  exact mul_mem_circuitMatrices (mul_mem_circuitMatrices (mul_mem_circuitMatrices
    (mul_mem_circuitMatrices (ctrl_iZ_mem (c + 2)) hS1) hA) hS3) hA5

/-- Proposition (Appendix A.2): the n-qubit two-level ωSH, as Cⁿ⁻¹(ωSH), without ancillas,
for n ≥ 3. -/
theorem ctrl_wSH_mem : ∀ c : ℕ,
    ctrl (c + 2) (m := 1) (S * omegaH) ∈ circuitMatrices gatesWS (c + 3)
  | 0 => ctrl_wSH_step 0 (cw2_mem (embP 1) (qW_not_mem_embP 1))
  | c + 1 => ctrl_wSH_step (c + 1) (placed_mem_of_mem (ctrl_wSH_mem c) (embP (c + 2)))

/-- Proposition (Appendix A.2): the n-qubit two-level ωHS, as (ωH)† · Cⁿ⁻¹(ωSH) · ωH on the
target, for n ≥ 3. -/
theorem ctrl_wHS_mem :
    ctrl (c + 2) (m := 1) (omegaH * S) ∈ circuitMatrices gatesWS (c + 3) := by
  rw [← placed_refl (ctrl (c + 2) (m := 1) (omegaH * S)),
    placed_ctrl_conj omegaH_pow_seven_mul wHS_conj]
  exact mul_mem_circuitMatrices (mul_mem_circuitMatrices (omegaH_mem_gatesWS _ 7)
    (placed_mem_of_mem (ctrl_wSH_mem c) _)) (omegaH_mem_gatesWS' _)

end A2wSH

end Sol
