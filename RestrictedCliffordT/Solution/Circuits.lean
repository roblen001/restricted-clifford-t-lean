import RestrictedCliffordT.Solution.Permutations

/-!
# Circuits (machine-checked)

Algebra of the circuit model of `Spec/Circuits.lean`: matrix entries indexed by bit strings,
gates placed on wires (products, the identity, placing a placed gate), and closure
properties of `circuitMatrices`.
-/

open Matrix

namespace Sol

/-! ## Entries indexed by bit strings -/

section BitView

variable {w : ℕ}

/-- The entry of a matrix on w wires at the basis states with bit strings x and y. -/
def bv (M : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ) (x y : Fin w → Fin 2) : ℂ :=
  M (bits.symm x) (bits.symm y)

lemma bv_ext {M N : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ} (h : ∀ x y, bv M x y = bv N x y) :
    M = N := by
  ext i j
  simpa [bv] using h (bits i) (bits j)

lemma bv_mul (M N : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ) (x y : Fin w → Fin 2) :
    bv (M * N) x y = ∑ z, bv M x z * bv N z y := by
  simp only [bv, Matrix.mul_apply]
  exact (Equiv.sum_comp bits.symm (fun k => M (bits.symm x) k * N k (bits.symm y))).symm

lemma bv_one (x y : Fin w → Fin 2) :
    bv (1 : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ) x y = if x = y then 1 else 0 := by
  simp [bv, Matrix.one_apply]

lemma bv_smul (c : ℂ) (M : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ) (x y : Fin w → Fin 2) :
    bv (c • M) x y = c * bv M x y := rfl

end BitView

/-! ## Agreeing outside some wires -/

section Agree

variable {w k : ℕ}

/-- x and y agree on every wire outside the range of a. This is the condition in `placed`. -/
def AgreeOff (a : Fin k ↪ Fin w) (x y : Fin w → Fin 2) : Prop :=
  ∀ t, t ∉ Set.range a → x t = y t

lemma AgreeOff.refl (a : Fin k ↪ Fin w) (x : Fin w → Fin 2) : AgreeOff a x x :=
  fun _ _ => rfl

lemma AgreeOff.symm {a : Fin k ↪ Fin w} {x y : Fin w → Fin 2} (h : AgreeOff a x y) :
    AgreeOff a y x :=
  fun t ht => (h t ht).symm

lemma AgreeOff.trans {a : Fin k ↪ Fin w} {x y z : Fin w → Fin 2} (h₁ : AgreeOff a x y)
    (h₂ : AgreeOff a y z) : AgreeOff a x z :=
  fun t ht => (h₁ t ht).trans (h₂ t ht)

/-- The bit string equal to u on the wires a and to x elsewhere. -/
noncomputable abbrev merge (a : Fin k ↪ Fin w) (u : Fin k → Fin 2) (x : Fin w → Fin 2) :
    Fin w → Fin 2 :=
  Function.extend a u x

lemma merge_apply_emb (a : Fin k ↪ Fin w) (u : Fin k → Fin 2) (x : Fin w → Fin 2) (s : Fin k) :
    merge a u x (a s) = u s :=
  a.injective.extend_apply u x s

lemma merge_comp (a : Fin k ↪ Fin w) (u : Fin k → Fin 2) (x : Fin w → Fin 2) :
    merge a u x ∘ a = u :=
  Function.extend_comp a.injective u x

lemma merge_apply_of_not_mem (a : Fin k ↪ Fin w) (u : Fin k → Fin 2) (x : Fin w → Fin 2)
    {t : Fin w} (ht : t ∉ Set.range a) : merge a u x t = x t :=
  Function.extend_apply' u x t ht

lemma agree_merge (a : Fin k ↪ Fin w) (u : Fin k → Fin 2) (x : Fin w → Fin 2) :
    AgreeOff a x (merge a u x) :=
  fun _ ht => (merge_apply_of_not_mem a u x ht).symm

lemma eq_merge_of_agree {a : Fin k ↪ Fin w} {x z : Fin w → Fin 2} (h : AgreeOff a x z) :
    z = merge a (z ∘ a) x := by
  funext t
  by_cases ht : t ∈ Set.range a
  · obtain ⟨s, rfl⟩ := ht
    rw [merge_apply_emb]
    rfl
  · rw [merge_apply_of_not_mem a _ x ht, h t ht]

/-- A sum over bit strings whose terms vanish unless z agrees with x outside the wires a is
a sum over the bits on the wires a. -/
lemma sum_agree (a : Fin k ↪ Fin w) (x : Fin w → Fin 2) (f : (Fin w → Fin 2) → ℂ)
    (hf : ∀ z, ¬ AgreeOff a x z → f z = 0) :
    ∑ z, f z = ∑ u, f (merge a u x) := by
  symm
  refine Fintype.sum_of_injective (fun u => merge a u x) ?_ _ _ ?_ (fun u => rfl)
  · intro u v huv
    have h := congrArg (· ∘ a) huv
    simpa only [merge_comp] using h
  · intro z hz
    apply hf
    intro hxz
    exact hz ⟨z ∘ a, (eq_merge_of_agree hxz).symm⟩

end Agree

/-! ## Placed gates -/

section Placed

variable {w k : ℕ}

lemma bv_placed_of_agree (g : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) (a : Fin k ↪ Fin w)
    {x y : Fin w → Fin 2} (h : AgreeOff a x y) :
    bv (placed g a) x y = bv g (x ∘ a) (y ∘ a) := by
  simp only [bv, placed, Equiv.apply_symm_apply]
  exact ite_eq_left h

lemma bv_placed_of_not_agree (g : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) (a : Fin k ↪ Fin w)
    {x y : Fin w → Fin 2} (h : ¬ AgreeOff a x y) :
    bv (placed g a) x y = 0 := by
  simp only [bv, placed, Equiv.apply_symm_apply]
  exact ite_eq_right h

lemma placed_mul (g h : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) (a : Fin k ↪ Fin w) :
    placed (g * h) a = placed g a * placed h a := by
  apply bv_ext
  intro x y
  rw [bv_mul]
  by_cases hxy : AgreeOff a x y
  · rw [bv_placed_of_agree _ _ hxy, bv_mul,
      sum_agree a x (fun z => bv (placed g a) x z * bv (placed h a) z y)
        (fun z hz => by rw [bv_placed_of_not_agree _ _ hz, zero_mul])]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have h₁ : AgreeOff a x (merge a u x) := agree_merge a u x
    have h₂ : AgreeOff a (merge a u x) y := h₁.symm.trans hxy
    rw [bv_placed_of_agree _ _ h₁, bv_placed_of_agree _ _ h₂, merge_comp]
  · rw [bv_placed_of_not_agree _ _ hxy]
    symm
    refine Finset.sum_eq_zero (fun z _ => ?_)
    by_cases hxz : AgreeOff a x z
    · have hzy : ¬ AgreeOff a z y := fun hzy => hxy (hxz.trans hzy)
      rw [bv_placed_of_not_agree _ _ hzy, mul_zero]
    · rw [bv_placed_of_not_agree _ _ hxz, zero_mul]

lemma placed_one (a : Fin k ↪ Fin w) :
    placed (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) a = 1 := by
  apply bv_ext
  intro x y
  rw [bv_one]
  by_cases hxy : AgreeOff a x y
  · rw [bv_placed_of_agree _ _ hxy, bv_one]
    have hiff : x ∘ a = y ∘ a ↔ x = y := by
      refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
      funext t
      by_cases ht : t ∈ Set.range a
      · obtain ⟨s, rfl⟩ := ht
        exact congrFun h s
      · exact hxy t ht
    simp only [hiff]
  · rw [bv_placed_of_not_agree _ _ hxy, ite_eq_right]
    rintro rfl
    exact hxy (AgreeOff.refl a x)

lemma placed_smul (c : ℂ) (g : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) (a : Fin k ↪ Fin w) :
    placed (c • g) a = c • placed g a := by
  apply bv_ext
  intro x y
  rw [bv_smul]
  by_cases hxy : AgreeOff a x y
  · rw [bv_placed_of_agree _ _ hxy, bv_placed_of_agree _ _ hxy, bv_smul]
  · rw [bv_placed_of_not_agree _ _ hxy, bv_placed_of_not_agree _ _ hxy, mul_zero]

/-- Placing a placed gate: the wires compose. -/
lemma placed_placed {v : ℕ} (g : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) (b : Fin k ↪ Fin w)
    (e : Fin w ↪ Fin v) : placed (placed g b) e = placed g (b.trans e) := by
  apply bv_ext
  intro x y
  have hiff : (AgreeOff e x y ∧ AgreeOff b (x ∘ e) (y ∘ e)) ↔ AgreeOff (b.trans e) x y := by
    constructor
    · rintro ⟨h₁, h₂⟩ t ht
      by_cases hte : t ∈ Set.range e
      · obtain ⟨s, rfl⟩ := hte
        have hs : s ∉ Set.range b := by
          rintro ⟨r, rfl⟩
          exact ht ⟨r, rfl⟩
        exact h₂ s hs
      · exact h₁ t hte
    · intro h
      refine ⟨fun t ht => h t (fun ⟨r, hr⟩ => ht ⟨b r, hr⟩), fun s hs => h (e s) ?_⟩
      rintro ⟨r, hr⟩
      exact hs ⟨r, e.injective hr⟩
  by_cases h₁ : AgreeOff e x y
  · rw [bv_placed_of_agree _ _ h₁]
    by_cases h₂ : AgreeOff b (x ∘ e) (y ∘ e)
    · rw [bv_placed_of_agree _ _ h₂, bv_placed_of_agree _ _ (hiff.1 ⟨h₁, h₂⟩)]
      rfl
    · rw [bv_placed_of_not_agree _ _ h₂,
        bv_placed_of_not_agree _ _ (fun h => h₂ (hiff.2 h).2)]
  · rw [bv_placed_of_not_agree _ _ h₁,
      bv_placed_of_not_agree _ _ (fun h => h₁ (hiff.2 h).1)]

lemma placed_list_prod (L : List (Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)) (a : Fin k ↪ Fin w) :
    placed L.prod a = (L.map (fun M => placed M a)).prod := by
  induction L with
  | nil => simp [placed_one]
  | cons M L ih => simp [placed_mul, ih]

lemma placed_pow (g : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) (a : Fin k ↪ Fin w) (e : ℕ) :
    placed (g ^ e) a = placed g a ^ e := by
  induction e with
  | zero => simp [placed_one]
  | succ e ih => rw [pow_succ, pow_succ, placed_mul, ih]

end Placed

/-! ## Closure properties of `circuitMatrices` -/

section CircuitMatrices

variable {G G' : Set Gate} {w : ℕ}

lemma one_mem_circuitMatrices (G : Set Gate) (w : ℕ) :
    (1 : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ) ∈ circuitMatrices G w :=
  ⟨[], by simp, by simp⟩

lemma mul_mem_circuitMatrices {M N : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ}
    (hM : M ∈ circuitMatrices G w) (hN : N ∈ circuitMatrices G w) :
    M * N ∈ circuitMatrices G w := by
  obtain ⟨L₁, h₁, rfl⟩ := hM
  obtain ⟨L₂, h₂, rfl⟩ := hN
  refine ⟨L₁ ++ L₂, fun M hM => ?_, by simp⟩
  rcases List.mem_append.1 hM with h | h
  · exact h₁ M h
  · exact h₂ M h

lemma list_prod_mem_circuitMatrices {L : List (Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ)}
    (hL : ∀ M ∈ L, M ∈ circuitMatrices G w) : L.prod ∈ circuitMatrices G w := by
  induction L with
  | nil => exact one_mem_circuitMatrices G w
  | cons M L ih =>
    rw [List.prod_cons]
    exact mul_mem_circuitMatrices (hL M (by simp)) (ih (fun N hN => hL N (by simp [hN])))

lemma pow_mem_circuitMatrices {M : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ}
    (hM : M ∈ circuitMatrices G w) (e : ℕ) : M ^ e ∈ circuitMatrices G w := by
  induction e with
  | zero => simpa using one_mem_circuitMatrices G w
  | succ e ih => rw [pow_succ]; exact mul_mem_circuitMatrices ih hM

lemma placed_mem_circuitMatrices {k : ℕ} {g : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ}
    (hg : (⟨k, g⟩ : Gate) ∈ G) (a : Fin k ↪ Fin w) : placed g a ∈ circuitMatrices G w :=
  ⟨[placed g a], fun M hM => by
    rw [List.mem_singleton.1 hM]
    exact ⟨⟨k, g⟩, hg, a, rfl⟩, by simp⟩

/-- A circuit placed on some wires of a larger circuit is still a circuit. -/
lemma placed_mem_of_mem {v : ℕ} {M : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ}
    (hM : M ∈ circuitMatrices G w) (e : Fin w ↪ Fin v) :
    placed M e ∈ circuitMatrices G v := by
  obtain ⟨L, hL, rfl⟩ := hM
  refine ⟨L.map (fun M => placed M e), ?_, placed_list_prod L e⟩
  intro N hN
  obtain ⟨M, hM, rfl⟩ := List.mem_map.1 hN
  obtain ⟨g, hg, a, rfl⟩ := hL M hM
  exact ⟨g, hg, a.trans e, placed_placed g.2 a e⟩

lemma circuitMatrices_mono (h : G ⊆ G') : circuitMatrices G w ⊆ circuitMatrices G' w := by
  rintro M ⟨L, hL, rfl⟩
  refine ⟨L, fun M hM => ?_, rfl⟩
  obtain ⟨g, hg, a, rfl⟩ := hL M hM
  exact ⟨g, h hg, a, rfl⟩

/-- If every gate of G is a circuit over G', then every circuit over G is one over G'. -/
lemma circuitMatrices_of_gates (h : ∀ g ∈ G, g.2 ∈ circuitMatrices G' g.1) :
    circuitMatrices G w ⊆ circuitMatrices G' w := by
  rintro M ⟨L, hL, rfl⟩
  refine list_prod_mem_circuitMatrices (fun M hM => ?_)
  obtain ⟨g, hg, a, rfl⟩ := hL M hM
  exact placed_mem_of_mem (h g hg) a

end CircuitMatrices

end Sol
