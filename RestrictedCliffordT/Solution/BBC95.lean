import RestrictedCliffordT.Solution.Controlled

/-!
# E3: [BBC95] (machine-checked)

The fully controlled X gate CᵏX with one dirty ancilla over {X, CX, CCX}, by repeated use of
Lemma 7.3 of [BBC95] with m = n − 3. In [BBC95] ∧ₖ(σₓ) is CᵏX, and an n-bit network is a
circuit on n wires.

[BBC95], Lemma 7.3: "For any n ≥ 5, and m ∈ {2,…,n−3} a ∧_{n−2}(σ_x) gate can be simulated
by a network consisting of two ∧_m(σ_x) gates and two ∧_{n−m−1}(σ_x) gates". Its proof is
"By inspection."; `lemma73_bits` is that inspection. The figure (n = 9, m = 5) shows, in time
order: ∧_m(σ_x) from the first m controls onto the free wire, ∧_{n−m−1}(σ_x) from the other
controls and the free wire onto the target, and both again.

With m = n − 3 the second gate is CCX, and the first is ∧_{n−3}(σ_x) on n − 1 wires, which
Lemma 7.3 handles again (the target wire of the whole gate is free for it). The recursion
stops at CCX. [BBC95] notes that its constructions work "independent of the initial state" of
the other bits, which "are reset to their initial values": a dirty ancilla.
-/

open Matrix

namespace Sol

/-- CᵏX placed on the wires a flips the target bit when all control bits are 1. -/
lemma stepX_apply {k w : ℕ} (a : Fin (k + 1) ↪ Fin w) (y : Fin w → Fin 2) (i : Fin w) :
    stepX a y i =
      if i = a (Fin.last k) ∧ ∀ t : Fin k, y (a (Fin.castSucc t)) = 1 then y i + 1 else y i := by
  unfold stepX
  split_ifs with h1 h2 h2
  · rw [h2.1, Function.update_self]
  · exact Function.update_of_ne (fun hi => h2 ⟨hi, h1⟩) _ _
  · exact absurd h2.2 h1
  · rfl

lemma stepX_target {k w : ℕ} (a : Fin (k + 1) ↪ Fin w) (y : Fin w → Fin 2) :
    stepX a y (a (Fin.last k)) =
      if ∀ t : Fin k, y (a (Fin.castSucc t)) = 1 then y (a (Fin.last k)) + 1
      else y (a (Fin.last k)) := by
  rw [stepX_apply]
  simp only [true_and]

/-- Three distinct wires, as an embedding of Fin 3. -/
def emb3 {N : ℕ} (x y z : Fin N) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : Fin 3 ↪ Fin N :=
  ⟨![x, y, z], by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]⟩

/-- [BBC95], Lemma 7.3 with m = n − 3, on bit strings. Cᵏ⁺¹X on the wires a (controls
a(castSucc ·), target T = a(last)) equals, in time order: CᵏX from the first k controls onto the
free wire t (wires b), CCX from the last control and t onto T (wires c), and both again. -/
lemma lemma73_bits {k N : ℕ} (a : Fin (k + 2) ↪ Fin N) (b : Fin (k + 1) ↪ Fin N)
    (c : Fin 3 ↪ Fin N)
    (hb : ∀ j : Fin k, b (Fin.castSucc j) = a (Fin.castSucc (Fin.castSucc j)))
    (ht : b (Fin.last k) ∉ Set.range a)
    (hc0 : c 0 = a (Fin.castSucc (Fin.last k))) (hc1 : c 1 = b (Fin.last k))
    (hc2 : c 2 = a (Fin.last (k + 1))) (y : Fin N → Fin 2) :
    stepX (k := 2) c (stepX b (stepX (k := 2) c (stepX b y))) = stepX a y := by
  set t := b (Fin.last k) with ht_def
  set T := a (Fin.last (k + 1)) with hT_def
  set q := a (Fin.castSucc (Fin.last k)) with hq_def
  have htT : t ≠ T := fun h => ht ⟨_, h.symm⟩
  have htq : t ≠ q := fun h => ht ⟨_, h.symm⟩
  have hqT : q ≠ T := fun h => Fin.castSucc_ne_last _ (a.injective h)
  have hbT : ∀ j : Fin k, b (Fin.castSucc j) ≠ T := fun j h => by
    rw [hb] at h
    exact Fin.castSucc_ne_last _ (a.injective h)
  have hbt : ∀ j : Fin k, b (Fin.castSucc j) ≠ t := fun j h =>
    Fin.castSucc_ne_last _ (b.injective h)
  have hcl : c (Fin.last 2) = T := hc2
  have hcc : ∀ z : Fin N → Fin 2,
      (∀ j : Fin 2, z (c (Fin.castSucc j)) = 1) ↔ z q = 1 ∧ z t = 1 := by
    intro z
    rw [Fin.forall_fin_two]
    have e0 : c (Fin.castSucc (0 : Fin 2)) = q := hc0
    have e1 : c (Fin.castSucc (1 : Fin 2)) = t := hc1
    rw [e0, e1]
  -- the step on the wires b: only t changes
  have sb_o : ∀ z : Fin N → Fin 2, ∀ i, i ≠ t → stepX b z i = z i :=
    fun z i hi => stepX_apply_of_ne b z hi
  have sb_t : ∀ z : Fin N → Fin 2, stepX b z t =
      if ∀ j : Fin k, z (b (Fin.castSucc j)) = 1 then z t + 1 else z t :=
    fun z => stepX_target b z
  -- the step on the wires c: only T changes
  have sc_o : ∀ z : Fin N → Fin 2, ∀ i, i ≠ T → stepX (k := 2) c z i = z i :=
    fun z i hi => stepX_apply_of_ne (k := 2) c z (by rw [hcl]; exact hi)
  have sc_T : ∀ z : Fin N → Fin 2, stepX (k := 2) c z T =
      if z q = 1 ∧ z t = 1 then z T + 1 else z T := by
    intro z
    have := stepX_target (k := 2) c z
    rw [hcl] at this
    exact this.trans (if_congr (hcc z) rfl rfl)
  -- the controls of b
  set P := ∀ j : Fin k, y (b (Fin.castSucc j)) = 1 with hP_def
  have Pb : ∀ z : Fin N → Fin 2, (∀ j, b (Fin.castSucc j) ≠ T → b (Fin.castSucc j) ≠ t →
      z (b (Fin.castSucc j)) = y (b (Fin.castSucc j))) →
      ((∀ j : Fin k, z (b (Fin.castSucc j)) = 1) ↔ P) := by
    intro z hz
    exact forall_congr' fun j => by rw [hz j (hbT j) (hbt j)]
  -- the controls of a
  have hPa : (∀ j : Fin (k + 1), y (a (Fin.castSucc j)) = 1) ↔ P ∧ y q = 1 := by
    rw [Fin.forall_fin_succ']
    exact and_congr (forall_congr' fun j => by rw [hb]) Iff.rfl
  have sa_T : stepX a y T = if P ∧ y q = 1 then y T + 1 else y T := by
    exact (stepX_target a y).trans (if_congr hPa rfl rfl)
  -- the four intermediate strings
  set y1 := stepX b y with hy1
  set y2 := stepX (k := 2) c y1 with hy2
  set y3 := stepX b y2 with hy3
  have P1 : (∀ j : Fin k, y2 (b (Fin.castSucc j)) = 1) ↔ P := Pb y2 (fun j h1 h2 => by
    rw [hy2, sc_o _ _ h1, hy1, sb_o _ _ h2])
  have e1t : y1 t = if P then y t + 1 else y t := sb_t y
  have e3t : y3 t = if P then y2 t + 1 else y2 t := by
    rw [hy3, sb_t, if_congr P1 rfl rfl]
  have e2t : y2 t = y1 t := sc_o _ _ htT
  have e1q : y1 q = y q := sb_o _ _ htq.symm
  have e3q : y3 q = y q := by rw [hy3, sb_o _ _ htq.symm, hy2, sc_o _ _ hqT, e1q]
  have e1T : y1 T = y T := sb_o _ _ htT.symm
  have e3T : y3 T = y2 T := sb_o _ _ htT.symm
  have e2T : y2 T = if y q = 1 ∧ y1 t = 1 then y1 T + 1 else y1 T := by
    rw [hy2, sc_T, e1q]
  funext i
  by_cases hiT : i = T
  · rw [hiT, sc_T, e3q, e3T, e2T, e3t, e2t, e1t, e1T, sa_T]
    by_cases hP : P
    · simp only [hP, true_and, ite_true]
      generalize y q = u
      generalize y t = v
      generalize y T = w
      revert u v w
      decide
    · simp only [hP, false_and, ite_false]
      generalize y q = u
      generalize y t = v
      generalize y T = w
      revert u v w
      decide
  · rw [sc_o _ _ hiT, stepX_apply_of_ne a y (show i ≠ a (Fin.last (k + 1)) from hiT)]
    by_cases hit : i = t
    · rw [hit, e3t, e2t, e1t]
      by_cases hP : P
      · simp only [hP, ite_true]
        generalize y t = v
        revert v
        decide
      · simp only [hP, ite_false]
    · rw [hy3, sb_o _ _ hit, hy2, sc_o _ _ hiT, hy1, sb_o _ _ hit]

/-- [BBC95], Lemma 7.3 with m = n − 3, as a matrix identity. The gates act right to left, so
the first gate in time is the rightmost factor. -/
lemma lemma73 {k N : ℕ} (a : Fin (k + 2) ↪ Fin N) (b : Fin (k + 1) ↪ Fin N)
    (c : Fin 3 ↪ Fin N)
    (hb : ∀ j : Fin k, b (Fin.castSucc j) = a (Fin.castSucc (Fin.castSucc j)))
    (ht : b (Fin.last k) ∉ Set.range a)
    (hc0 : c 0 = a (Fin.castSucc (Fin.last k))) (hc1 : c 1 = b (Fin.last k))
    (hc2 : c 2 = a (Fin.last (k + 1))) :
    placed (ctrl (k + 1) (m := 1) X) a =
      placed (ctrl 2 (m := 1) X) c * placed (ctrl k (m := 1) X) b *
        placed (ctrl 2 (m := 1) X) c * placed (ctrl k (m := 1) X) b := by
  apply ext_of_mulVec_single
  intro j
  obtain ⟨y, rfl⟩ := bits.symm.surjective j
  change _ *ᵥ bvec y = _ *ᵥ bvec y
  simp only [← mulVec_mulVec, placed_ctrlX_mulVec]
  rw [lemma73_bits a b c hb ht hc0 hc1 hc2 y]

lemma ctrl0_X : ctrl 0 (m := 1) X = X := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma ctrl1_X : ctrl 1 (m := 1) X = CX := by
  ext i j
  rfl

/-- CᵏX on any k + 1 wires is a circuit over {X, CX, CCX} when one more wire t is free to
serve as a dirty ancilla. For k ≤ 2 it is the gate X, CX or CCX itself; for k ≥ 3 it is
[BBC95], Lemma 7.3 with m = n − 3 (here n = k + 2 ≥ 5 wires), applied recursively. -/
theorem ctrlX_mem_toffoli :
    ∀ (k : ℕ) {N : ℕ} (a : Fin (k + 1) ↪ Fin N) {t : Fin N}, t ∉ Set.range a →
      placed (ctrl k (m := 1) X) a ∈ circuitMatrices toffoliGates N
  | 0, N, a, t, _ => by
    rw [ctrl0_X]
    exact placed_mem_circuitMatrices (by simp [toffoliGates]) a
  | 1, N, a, t, _ => by
    rw [ctrl1_X]
    exact placed_mem_circuitMatrices (by simp [toffoliGates]) a
  | 2, N, a, t, _ => by
    rw [← CCX_eq_ctrl]
    exact placed_mem_circuitMatrices (by simp [toffoliGates]) a
  | k + 3, N, a, t, ht => by
    -- the first k + 2 controls, then the free wire t as target
    let a' : Fin (k + 2) ↪ Fin N := (Fin.castSuccEmb.trans Fin.castSuccEmb).trans a
    have ht' : t ∉ Set.range a' := fun ⟨s, hs⟩ => ht ⟨_, hs⟩
    let b : Fin (k + 3) ↪ Fin N := snocEmb a' t ht'
    let q := a (Fin.castSucc (Fin.last (k + 2)))
    let T := a (Fin.last (k + 3))
    have htq : q ≠ t := fun h => ht ⟨_, h⟩
    have hqT : q ≠ T := fun h => Fin.castSucc_ne_last _ (a.injective h)
    have htT : t ≠ T := fun h => ht ⟨_, h.symm⟩
    let c : Fin 3 ↪ Fin N := emb3 q t T htq hqT htT
    have hb : ∀ j : Fin (k + 2), b (Fin.castSucc j) = a (Fin.castSucc (Fin.castSucc j)) :=
      fun j => snocEmb_castSucc a' t ht' j
    have hbl : b (Fin.last (k + 2)) = t := snocEmb_last a' t ht'
    have hTb : T ∉ Set.range b := by
      rintro ⟨s, hs⟩
      induction s using Fin.lastCases with
      | last => exact htT (hbl.symm.trans hs)
      | cast j =>
        rw [hb] at hs
        exact Fin.castSucc_ne_last _ (a.injective hs)
    rw [lemma73 a b c hb (by rw [hbl]; exact ht) rfl hbl.symm rfl]
    have hB := ctrlX_mem_toffoli (k + 2) b hTb
    have hC : placed (ctrl 2 (m := 1) X) c ∈ circuitMatrices toffoliGates N := by
      rw [← CCX_eq_ctrl]
      exact placed_mem_circuitMatrices (by simp [toffoliGates]) c
    exact mul_mem_circuitMatrices (mul_mem_circuitMatrices
      (mul_mem_circuitMatrices hC hB) hC) hB

/-- E3 ([BBC95]): CᵏX on k + 1 qubits is exactly represented over {X, CX, CCX} with one dirty
ancilla. -/
theorem representsDirty_ctrlX : BBC95 := fun k =>
  ⟨ctrl_mem_unitaryGroup k X_unitary, _,
    ctrlX_mem_toffoli k (Fin.castAddEmb 1) (last_not_mem_range_castAdd (k + 1)),
    fun ψ φ _ _ => placed_castAdd_mulVec_kronVec _ ψ φ⟩

end Sol
