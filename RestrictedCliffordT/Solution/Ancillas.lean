import RestrictedCliffordT.Solution.Circuits

/-!
# Ancillas (machine-checked)

States |ψ⟩|φ⟩ (`kronVec`), gates on the data wires acting on them, and the clean and dirty
ancilla conditions of `Spec/Circuits.lean`.
-/

open Matrix

namespace Sol

/-! ## Matrices acting on vectors, in terms of bit strings -/

section Action

variable {w k : ℕ}

lemma mulVec_eq_sum_bv (M : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ) (v : Fin (2 ^ w) → ℂ)
    (x : Fin w → Fin 2) : (M *ᵥ v) (bits.symm x) = ∑ z, bv M x z * v (bits.symm z) := by
  simp only [mulVec, dotProduct, bv]
  exact (Equiv.sum_comp bits.symm (fun j => M (bits.symm x) j * v j)).symm

/-- A placed gate acts on the bits of its wires and leaves the other bits unchanged. -/
lemma placed_mulVec (g : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) (a : Fin k ↪ Fin w)
    (v : Fin (2 ^ w) → ℂ) (x : Fin w → Fin 2) :
    (placed g a *ᵥ v) (bits.symm x) = ∑ u, bv g (x ∘ a) u * v (bits.symm (merge a u x)) := by
  rw [mulVec_eq_sum_bv, sum_agree a x (fun z => bv (placed g a) x z * v (bits.symm z))
    (fun z hz => by rw [bv_placed_of_not_agree _ _ hz, zero_mul])]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [bv_placed_of_agree _ _ (agree_merge a u x), merge_comp]

lemma ext_of_mulVec_single {A B : Matrix (Fin w) (Fin w) ℂ}
    (h : ∀ j, A *ᵥ Pi.single j 1 = B *ᵥ Pi.single j 1) : A = B := by
  ext i j
  simpa [mulVec_single_one] using congrFun (h j) i

lemma isState_single {N : ℕ} (j : Fin N) : IsState (Pi.single j (1 : ℂ)) := by
  simp [IsState, dotProduct_single]

end Action

/-! ## The basis states |i⟩|k⟩ -/

section Join

variable {n m : ℕ}

/-- The basis index of |i⟩|k⟩: the bits of i on the first n wires, those of k on the last m. -/
def joinIdx (i : Fin (2 ^ n)) (k : Fin (2 ^ m)) : Fin (2 ^ (n + m)) :=
  bits.symm (Fin.append (bits i) (bits k))

lemma bits_joinIdx_castAdd (i : Fin (2 ^ n)) (k : Fin (2 ^ m)) (t : Fin n) :
    bits (joinIdx i k) (Fin.castAdd m t) = bits i t := by
  simp [joinIdx, Fin.append_left]

lemma bits_joinIdx_natAdd (i : Fin (2 ^ n)) (k : Fin (2 ^ m)) (t : Fin m) :
    bits (joinIdx i k) (Fin.natAdd n t) = bits k t := by
  simp [joinIdx]

lemma joinIdx_split (j : Fin (2 ^ (n + m))) :
    joinIdx (bits.symm fun t => bits j (Fin.castAdd m t))
      (bits.symm fun t => bits j (Fin.natAdd n t)) = j := by
  simp [joinIdx, Fin.append_castAdd_natAdd]

lemma joinIdx_inj {i i' : Fin (2 ^ n)} {k k' : Fin (2 ^ m)} (h : joinIdx i k = joinIdx i' k') :
    i = i' ∧ k = k' := by
  constructor
  · apply bits.injective
    funext t
    rw [← bits_joinIdx_castAdd i k t, h, bits_joinIdx_castAdd]
  · apply bits.injective
    funext t
    rw [← bits_joinIdx_natAdd i k t, h, bits_joinIdx_natAdd]

lemma kronVec_joinIdx (ψ : Fin (2 ^ n) → ℂ) (φ : Fin (2 ^ m) → ℂ) (i : Fin (2 ^ n))
    (k : Fin (2 ^ m)) : kronVec ψ φ (joinIdx i k) = ψ i * φ k := by
  simp only [kronVec, bits_joinIdx_castAdd, bits_joinIdx_natAdd]
  simp

lemma kronVec_bits (ψ : Fin (2 ^ n) → ℂ) (φ : Fin (2 ^ m) → ℂ) (z : Fin (n + m) → Fin 2) :
    kronVec ψ φ (bits.symm z) =
      ψ (bits.symm (z ∘ Fin.castAdd m)) * φ (bits.symm (z ∘ Fin.natAdd n)) := by
  simp only [kronVec, Equiv.apply_symm_apply]
  rfl

lemma kronVec_single (i : Fin (2 ^ n)) (k : Fin (2 ^ m)) :
    kronVec (Pi.single i (1 : ℂ)) (Pi.single k 1) = Pi.single (joinIdx i k) 1 := by
  funext l
  obtain ⟨i', k', rfl⟩ : ∃ i' k', l = joinIdx i' k' := ⟨_, _, (joinIdx_split l).symm⟩
  rw [kronVec_joinIdx]
  by_cases h : i' = i ∧ k' = k
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · rw [Pi.single_eq_of_ne (fun h' => h (joinIdx_inj h'))]
    by_cases hi : i' = i
    · rw [Pi.single_eq_of_ne (fun hk => h ⟨hi, hk⟩), mul_zero]
    · rw [Pi.single_eq_of_ne hi, zero_mul]

lemma natAdd_not_mem_range_castAdd (t : Fin m) :
    Fin.natAdd n t ∉ Set.range (Fin.castAddEmb m : Fin n ↪ Fin (n + m)) := by
  rintro ⟨s, hs⟩
  have h := congrArg Fin.val hs
  simp only [Fin.coe_castAddEmb, Fin.val_castAdd, Fin.val_natAdd] at h
  omega

/-- A gate on the data wires acts on |ψ⟩|φ⟩ as W ⊗ I. -/
lemma placed_castAdd_mulVec_kronVec (W : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (ψ : Fin (2 ^ n) → ℂ) (φ : Fin (2 ^ m) → ℂ) :
    placed W (Fin.castAddEmb m) *ᵥ kronVec ψ φ = kronVec (W *ᵥ ψ) φ := by
  funext i
  rw [← bits.symm_apply_apply i, placed_mulVec, kronVec_bits, mulVec_eq_sum_bv, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  have h₁ : merge (Fin.castAddEmb m) u (bits i) ∘ Fin.castAdd m = u :=
    merge_comp (Fin.castAddEmb m) u (bits i)
  have h₂ : merge (Fin.castAddEmb m) u (bits i) ∘ Fin.natAdd n = bits i ∘ Fin.natAdd n := by
    funext t
    exact merge_apply_of_not_mem _ u _ (natAdd_not_mem_range_castAdd t)
  rw [kronVec_bits, h₁, h₂, mul_assoc]
  rfl

end Join

/-! ## Dirty and clean ancillas -/

section Represents

variable {G : Set Gate} {n m : ℕ}

/-- A dirty representation means exactly that W ⊗ I is a circuit. -/
lemma placed_mem_of_representsDirty {W : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (h : RepresentsDirty G n m W) :
    placed W (Fin.castAddEmb m) ∈ circuitMatrices G (n + m) := by
  obtain ⟨-, D, hD, hDW⟩ := h
  have hDeq : D = placed W (Fin.castAddEmb m) := by
    apply ext_of_mulVec_single
    intro j
    obtain ⟨i, k, rfl⟩ : ∃ i k, j = joinIdx i k := ⟨_, _, (joinIdx_split j).symm⟩
    rw [← kronVec_single, hDW _ _ (isState_single i) (isState_single k),
      placed_castAdd_mulVec_kronVec]
  rw [← hDeq]
  exact hD

/-- D acts as W on the data wires whenever the ancillas start in |0⟩ (for every vector ψ,
not only states). -/
def CleanFor (D : Matrix (Fin (2 ^ (n + m))) (Fin (2 ^ (n + m))) ℂ)
    (W : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : Prop :=
  ∀ ψ, D *ᵥ kronVec ψ (zeroState m) = kronVec (W *ᵥ ψ) (zeroState m)

lemma CleanFor.mul {D₁ D₂ : Matrix (Fin (2 ^ (n + m))) (Fin (2 ^ (n + m))) ℂ}
    {W₁ W₂ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (h₁ : CleanFor D₁ W₁)
    (h₂ : CleanFor D₂ W₂) : CleanFor (D₁ * D₂) (W₁ * W₂) := by
  intro ψ
  rw [← mulVec_mulVec, h₂, h₁, mulVec_mulVec]

lemma cleanFor_one : CleanFor (1 : Matrix (Fin (2 ^ (n + m))) (Fin (2 ^ (n + m))) ℂ)
    (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
  intro ψ
  simp

lemma cleanFor_placed (W : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    CleanFor (placed W (Fin.castAddEmb m)) W :=
  fun ψ => placed_castAdd_mulVec_kronVec W ψ _

lemma representsClean_of_cleanFor {W : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    {D : Matrix (Fin (2 ^ (n + m))) (Fin (2 ^ (n + m))) ℂ}
    (hW : W ∈ unitaryGroup (Fin (2 ^ n)) ℂ) (hD : D ∈ circuitMatrices G (n + m))
    (h : CleanFor D W) : RepresentsClean G n m W :=
  ⟨hW, D, hD, fun ψ _ => h ψ⟩

/-- The entries of a cleanly represented W are entries of the circuit, at the basis states
with the ancillas in |0⟩. -/
lemma entries_of_representsClean {V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (h : RepresentsClean G n m V) :
    ∃ D ∈ circuitMatrices G (n + m), ∀ i j,
      V i j = D (joinIdx i ⟨0, by positivity⟩) (joinIdx j ⟨0, by positivity⟩) := by
  obtain ⟨-, D, hD, hDV⟩ := h
  refine ⟨D, hD, fun i j => ?_⟩
  have h := congrFun (hDV (Pi.single j 1) (isState_single j)) (joinIdx i ⟨0, by positivity⟩)
  rw [zeroState, kronVec_single, kronVec_joinIdx, mulVec_single_one, mulVec_single_one] at h
  simpa using h.symm

end Represents

end Sol
