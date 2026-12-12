import RestrictedCliffordT.Solution.AncillaFreeChar

/-!
# Background statements of §3–§4 and remarks (machine-checked)

Statements of the paper that are not main theorems in `Spec/Challenge.lean` and that no main
theorem depends on: numbered results of §3 and Appendix A, claims in the running text, and
unnumbered remarks.

* Prop 3.4 (p. 5) as the paper states it, R/(r) = {…}: every element is congruent to one of
  the listed residues, and the listed residues are pairwise incongruent. (The case files use
  the coordinate criteria from the paper's proof.)
* §4 (p. 7): "a clean ancilla can always be used in place of a dirty ancilla".
* The remark after Lemma 5.8 (p. 11), with the counterexample and the corrected reading
  (FINDINGS.md, I13).
* §3: the congruence examples (ℤ/(2), ℤ/(4)), "u ≡ v (mod 2) gives u ± v ≡ 0 (mod 2)" for
  subrings of ℂ and for any commutative ring, Definition 3.8 for a general ring and
  denominator, form (1), and the claims that H is not over D and that D[i] is "slightly
  smaller" than the Gaussian Clifford+T matrices.
* §5.2–§5.4: matrices over D[√2], D[i√2] and D[i] have the forms (6), (8) and (11).
* Lemmas A.1, A.2, A.5 and A.6 (pp. 19–21), on any pair of levels. The proofs of the
  propositions of Appendix A use the fully controlled forms in `AncillaFree.lean`.
* The small n that Propositions A.3, A.4 and A.9 cover but their proofs leave out, and the
  n = 2 claim in the proof of Proposition A.9 that without CS only Clifford operators are
  reachable.
-/

open Matrix

namespace Sol

local notation "s2" => ((Real.sqrt 2 : ℝ) : ℂ)
local notation "r2" => (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ))
local notation "𝐢" => Complex.I

/-! ## Prop 3.4: rings of residues -/

/-- R/(r) = S, for a ring R ⊆ ℂ and the congruence `cong` modulo r: S ⊆ R, every element of R
is congruent to an element of S, and distinct elements of S are not congruent. -/
def ResidueSystem (R : Set ℂ) (cong : ℂ → ℂ → Prop) (S : Set ℂ) : Prop :=
  S ⊆ R ∧ (∀ u ∈ R, ∃ s ∈ S, cong u s) ∧ ∀ s ∈ S, ∀ s' ∈ S, cong s s' → s = s'

/-- A residue system from coordinates: R = {e x y}, congruence compares x mod p and y mod q,
and S = {e a b | 0 ≤ a < p, 0 ≤ b < q}. -/
lemma residueSystem_of_coords {R : Set ℂ} {cong : ℂ → ℂ → Prop} {S : Set ℂ} (e : ℤ → ℤ → ℂ)
    {p q : ℤ} (hp : 0 < p) (hq : 0 < q) (hmem : ∀ x y, e x y ∈ R)
    (hcov : ∀ u ∈ R, ∃ x y, u = e x y)
    (hcong : ∀ x y x' y', cong (e x y) (e x' y') ↔ (x - x') % p = 0 ∧ (y - y') % q = 0)
    (hS1 : ∀ s ∈ S, ∃ a b, 0 ≤ a ∧ a < p ∧ 0 ≤ b ∧ b < q ∧ s = e a b)
    (hS2 : ∀ a b, 0 ≤ a → a < p → 0 ≤ b → b < q → e a b ∈ S) :
    ResidueSystem R cong S := by
  refine ⟨fun s hs => ?_, fun u hu => ?_, fun s hs s' hs' h => ?_⟩
  · obtain ⟨a, b, -, -, -, -, rfl⟩ := hS1 s hs
    exact hmem a b
  · obtain ⟨x, y, rfl⟩ := hcov u hu
    refine ⟨e (x % p) (y % q), hS2 _ _ (Int.emod_nonneg _ hp.ne') (Int.emod_lt_of_pos _ hp)
      (Int.emod_nonneg _ hq.ne') (Int.emod_lt_of_pos _ hq), (hcong _ _ _ _).2 ⟨?_, ?_⟩⟩
    · rw [Int.emod_def x p, sub_sub_cancel]
      exact Int.mul_emod_right _ _
    · rw [Int.emod_def y q, sub_sub_cancel]
      exact Int.mul_emod_right _ _
  · obtain ⟨a, b, ha0, hap, hb0, hbq, rfl⟩ := hS1 s hs
    obtain ⟨a', b', ha0', hap', hb0', hbq', rfl⟩ := hS1 s' hs'
    obtain ⟨h1, h2⟩ := (hcong _ _ _ _).1 h
    have ea : a = a' := by
      have := (Int.emod_emod_of_dvd a (dvd_refl p))
      rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.emod_eq_of_lt ha0 hap,
        Int.emod_eq_of_lt ha0' hap'] at h1
      exact h1
    have eb : b = b' := by
      rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.emod_eq_of_lt hb0 hbq,
        Int.emod_eq_of_lt hb0' hbq'] at h2
      exact h2
    rw [ea, eb]

/-- Prop 3.4 (p. 5), first item: ℤ[√2]/(2) = {0, 1, √2, 1+√2}. -/
theorem prop_3_4_a : ResidueSystem ZSqrt2 (ModZS2 2) {0, 1, s2, 1 + s2} := by
  refine residueSystem_of_coords (fun x y : ℤ => (x : ℂ) + y * s2) (p := 2) (q := 2)
    (by norm_num) (by norm_num) ZSqrt2_mk (fun u hu => ?_) modZS2_two_iff ?_ ?_
  · obtain ⟨x, y, rfl⟩ := hu
    exact ⟨x, y, rfl⟩
  · intro s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · intro a b ha0 hap hb0 hbq
    interval_cases a <;> interval_cases b <;> simp

/-- Prop 3.4 (p. 5), second item: ℤ[i√2]/(2) = {0, 1, i√2, 1+i√2}. -/
theorem prop_3_4_b : ResidueSystem ZISqrt2 (ModZIS2 2) {0, 1, r2, 1 + r2} := by
  refine residueSystem_of_coords (fun x y : ℤ => (x : ℂ) + y * r2) (p := 2) (q := 2)
    (by norm_num) (by norm_num) ZISqrt2_mk (fun u hu => ?_) modZIS2_two_iff ?_ ?_
  · obtain ⟨x, y, rfl⟩ := hu
    exact ⟨x, y, rfl⟩
  · intro s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · intro a b ha0 hap hb0 hbq
    interval_cases a <;> interval_cases b <;> simp

/-- Prop 3.4 (p. 5), third item: ℤ[i√2]/(2i√2) =
{0, 1, 2, 3, i√2, 1+i√2, 2+i√2, 3+i√2}. -/
theorem prop_3_4_c : ResidueSystem ZISqrt2 (ModZIS2 (2 * r2))
    {0, 1, 2, 3, r2, 1 + r2, 2 + r2, 3 + r2} := by
  refine residueSystem_of_coords (fun x y : ℤ => (x : ℂ) + y * r2) (p := 4) (q := 2)
    (by norm_num) (by norm_num) ZISqrt2_mk (fun u hu => ?_) modZIS2_two_r2_iff ?_ ?_
  · obtain ⟨x, y, rfl⟩ := hu
    exact ⟨x, y, rfl⟩
  · intro s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨2, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨3, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨2, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · intro a b ha0 hap hb0 hbq
    interval_cases a <;> interval_cases b <;> simp

/-- Prop 3.4 (p. 5), fourth item: ℤ[i]/(2) = {0, 1, i, 1+i}. -/
theorem prop_3_4_d : ResidueSystem ZI (ModZI 2) {0, 1, 𝐢, 1 + 𝐢} := by
  refine residueSystem_of_coords (fun x y : ℤ => (x : ℂ) + y * 𝐢) (p := 2) (q := 2)
    (by norm_num) (by norm_num) ZI_mk (fun u hu => ?_) modZI_two_iff ?_ ?_
  · obtain ⟨x, y, rfl⟩ := hu
    exact ⟨x, y, rfl⟩
  · intro s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · intro a b ha0 hap hb0 hbq
    interval_cases a <;> interval_cases b <;> simp

/-! ## §4: a clean ancilla can replace a dirty one -/

/-- §4 (p. 7): "Note that a clean ancilla can always be used in place of a dirty ancilla." -/
theorem representsClean_of_representsDirty {G : Set Gate} {n m : ℕ}
    {W : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (h : RepresentsDirty G n m W) :
    RepresentsClean G n m W := by
  obtain ⟨hW, D, hD, hDW⟩ := h
  exact ⟨hW, D, hD, fun ψ hψ => hDW ψ (zeroState m) hψ (isState_single _)⟩

/-! ## §3.1: congruences and residues in the running text -/

/-- §3.1 (p. 5): s ≡ s′ (mod r) in a ring R if s − s′ belongs to the ideal (r). -/
def ModIn (R : Set ℂ) (r a b : ℂ) : Prop := ∃ t ∈ R, a - b = r * t

/-- §3.1 (p. 5): "ℤ/(2) = {0, 1}". -/
theorem Z_mod_two : ResidueSystem Zint (ModIn Zint 2) {0, 1} := by
  refine residueSystem_of_coords (fun x _ : ℤ => (x : ℂ)) (p := 2) (q := 1)
    (by norm_num) (by norm_num) (fun x _ => ⟨x, rfl⟩) (fun u hu => ?_) (fun x _ x' _ => ?_) ?_ ?_
  · obtain ⟨x, rfl⟩ := hu
    exact ⟨x, 0, rfl⟩
  · constructor
    · rintro ⟨_, ⟨t, rfl⟩, ht⟩
      have ht' : ((x - x' : ℤ) : ℂ) = ((2 * t : ℤ) : ℂ) := by push_cast; exact ht
      have : x - x' = 2 * t := by exact_mod_cast ht'
      omega
    · rintro ⟨h, -⟩
      exact ⟨((x - x') / 2 : ℤ), ⟨_, rfl⟩, by
        have : x - x' = 2 * ((x - x') / 2) := by omega
        exact_mod_cast this⟩
  · intro s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl
    · exact ⟨0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · intro a b ha0 hap _ _
    interval_cases a <;> simp

/-- §3.1 (p. 5): "ℤ/(4) = {0, 1, 2, 3}". -/
theorem Z_mod_four : ResidueSystem Zint (ModIn Zint 4) {0, 1, 2, 3} := by
  refine residueSystem_of_coords (fun x _ : ℤ => (x : ℂ)) (p := 4) (q := 1)
    (by norm_num) (by norm_num) (fun x _ => ⟨x, rfl⟩) (fun u hu => ?_) (fun x _ x' _ => ?_) ?_ ?_
  · obtain ⟨x, rfl⟩ := hu
    exact ⟨x, 0, rfl⟩
  · constructor
    · rintro ⟨_, ⟨t, rfl⟩, ht⟩
      have ht' : ((x - x' : ℤ) : ℂ) = ((4 * t : ℤ) : ℂ) := by push_cast; exact ht
      have : x - x' = 4 * t := by exact_mod_cast ht'
      omega
    · rintro ⟨h, -⟩
      exact ⟨((x - x') / 4 : ℤ), ⟨_, rfl⟩, by
        have : x - x' = 4 * ((x - x') / 4) := by omega
        exact_mod_cast this⟩
  · intro s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨2, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · exact ⟨3, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
  · intro a b ha0 hap _ _
    interval_cases a <;> simp

/-- §3.1 (p. 5): "if u and v are two elements of a ring R and u ≡ v (mod 2), then
u ± v ≡ 0 (mod 2)". -/
theorem add_sub_cong_zero (R : Subring ℂ) {u v : ℂ} (hv : v ∈ R) (h : ModIn R 2 u v) :
    ModIn R 2 (u + v) 0 ∧ ModIn R 2 (u - v) 0 := by
  obtain ⟨t, ht, e⟩ := h
  exact ⟨⟨t + v, R.add_mem ht hv, by linear_combination e⟩, ⟨t, ht, by linear_combination e⟩⟩

/-- §3.1 (p. 5), for any commutative ring R: "if u and v are two elements of a ring R and
u ≡ v (mod 2), then u ± v ≡ 0 (mod 2)", with congruence modulo the ideal (2): "Two elements s
and s′ of R are congruent modulo r if s − s′ belongs to the ideal (r)". -/
theorem add_sub_cong_zero_ring {R : Type*} [CommRing R] {u v : R}
    (h : u ≡ v [SMOD Ideal.span {(2 : R)}]) :
    u + v ≡ 0 [SMOD Ideal.span {(2 : R)}] ∧ u - v ≡ 0 [SMOD Ideal.span {(2 : R)}] := by
  rw [SModEq.sub_mem] at h
  rw [SModEq.sub_mem, SModEq.sub_mem, sub_zero, sub_zero]
  refine ⟨?_, h⟩
  rw [show u + v = (u - v) + v * 2 by ring]
  exact Ideal.add_mem _ h (Ideal.mul_mem_left _ v (Ideal.subset_span rfl))

/-- §3.1 (p. 5): "an integer u ∈ ℤ is odd if and only if u² ≡ 1 (mod 4)". -/
theorem odd_iff_sq_mod_four (u : ℤ) : Odd u ↔ u ^ 2 ≡ 1 [ZMOD 4] := by
  rw [Int.ModEq, Int.odd_iff]
  have h := Int.emod_emod_of_dvd u (by norm_num : (2 : ℤ) ∣ 4)
  have h4 : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 := by omega
  rcases h4 with h4 | h4 | h4 | h4 <;>
    simp [pow_two, Int.mul_emod, h4] <;> omega

/-- §3.1 (p. 5): "for an integer u ∈ ℤ, we have u ≡ 3 (mod 4) if and only if −u ≡ 1 (mod 4)". -/
theorem three_iff_neg_one_mod_four (u : ℤ) : u ≡ 3 [ZMOD 4] ↔ -u ≡ 1 [ZMOD 4] := by
  simp only [Int.ModEq]
  omega

/-! ## Def 3.8 and form (1) in general -/

/-- Form (1) (p. 6): V = W/p^q where W is a matrix over R and q ∈ ℕ. -/
def HasForm (R : Set ℂ) (p : ℂ) {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℂ) : Prop :=
  ∃ (q : ℕ) (W : Matrix (Fin m) (Fin n) ℂ), (∀ i j, W i j ∈ R) ∧ V = (1 / p ^ q) • W

/-- Def 3.8 (p. 6): q′ is a p-denominator exponent of V if p^{q′} V ∈ R^{m×n}. -/
def IsDenomExpR (R : Set ℂ) (p : ℂ) {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℂ) (q' : ℕ) : Prop :=
  ∀ i j, p ^ q' * V i j ∈ R

/-- Def 3.8 (p. 6): the least p-denominator exponent lde_p(V). -/
noncomputable def ldeR (R : Set ℂ) (p : ℂ) {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℂ) : ℕ :=
  sInf {q | IsDenomExpR R p V q}

/-- If V has a p-denominator exponent, then lde_p(V) is defined: it is a p-denominator exponent
and at most every other one. This covers p = 0 too, where V = W with q = 0 is form (1). -/
theorem ldeR_spec_of_exists {R : Set ℂ} {p : ℂ} {m n : ℕ} {V : Matrix (Fin m) (Fin n) ℂ}
    (h : ∃ q, IsDenomExpR R p V q) :
    IsDenomExpR R p V (ldeR R p V) ∧ ∀ q, IsDenomExpR R p V q → ldeR R p V ≤ q :=
  ⟨Nat.sInf_mem (s := {k | IsDenomExpR R p V k}) h, fun _ hk => Nat.sInf_le hk⟩

/-- A matrix of form (1) with p ≠ 0 has q as a p-denominator exponent, so lde_p(V) is defined:
it is a p-denominator exponent and at most every other one. -/
theorem HasForm.ldeR_spec {R : Set ℂ} {p : ℂ} (hp : p ≠ 0) {m n : ℕ}
    {V : Matrix (Fin m) (Fin n) ℂ} (h : HasForm R p V) :
    IsDenomExpR R p V (ldeR R p V) ∧ ∀ q, IsDenomExpR R p V q → ldeR R p V ≤ q := by
  obtain ⟨q, W, hW, hV⟩ := h
  refine ldeR_spec_of_exists ⟨q, fun i j => ?_⟩
  rw [hV, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, mul_one_div_cancel (pow_ne_zero q hp),
    one_mul]
  exact hW i j

/-- The vector as an n × 1 matrix ("we can therefore talk about the denominator exponent of a
vector"). -/
def colV {n : ℕ} (v : Fin n → ℂ) : Matrix (Fin n) (Fin 1) ℂ := Matrix.of fun i _ => v i

lemma isDenomExpR_colV {R : Set ℂ} {p : ℂ} {n : ℕ} (v : Fin n → ℂ) (q : ℕ) :
    IsDenomExpR R p (colV v) q ↔ ∀ i, p ^ q * v i ∈ R :=
  ⟨fun h i => h i 0, fun h i _ => h i⟩

/-- The case definitions are Def 3.8 for their ring and p: p = 2 over ℤ (vectors). -/
lemma isDenomExp_eq {n : ℕ} (v : Fin n → ℂ) (q : ℕ) :
    IsDenomExp v q ↔ IsDenomExpR Zint 2 (colV v) q := by
  rw [isDenomExpR_colV]
  exact forall_congr' fun i => ⟨fun ⟨z, hz⟩ => ⟨z, hz.symm⟩, fun ⟨z, hz⟩ => ⟨z, hz.symm⟩⟩

/-- p = √2 over ℤ[√2] (vectors). -/
lemma isDenomExpS2_eq {n : ℕ} (v : Fin n → ℂ) (q : ℕ) :
    IsDenomExpS2 v q ↔ IsDenomExpR ZSqrt2 s2 (colV v) q := (isDenomExpR_colV v q).symm

/-- p = i√2 over ℤ[i√2] (vectors). -/
lemma isDenomExpIS2_eq {n : ℕ} (v : Fin n → ℂ) (q : ℕ) :
    IsDenomExpIS2 v q ↔ IsDenomExpR ZISqrt2 r2 (colV v) q := (isDenomExpR_colV v q).symm

/-- p = 1 + i over ℤ[i] (vectors). -/
lemma isDenomExpI_eq {n : ℕ} (v : Fin n → ℂ) (q : ℕ) :
    IsDenomExpI v q ↔ IsDenomExpR ZI (1 + 𝐢) (colV v) q := (isDenomExpR_colV v q).symm

/-- p = √2 over ℤ (matrices, form (4)). -/
lemma isDenomExpSI_eq {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℂ) (q : ℕ) :
    IsDenomExpSI V q ↔ IsDenomExpR Zint s2 V q := Iff.rfl

/-- p = √2 over ℤ[i] (matrices, form (12)). -/
lemma isDenomExpSG_eq {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℂ) (q : ℕ) :
    IsDenomExpSG V q ↔ IsDenomExpR ZI s2 V q := Iff.rfl

/-! ## Forms (6), (8) and (11) for matrices -/

/-- A matrix with a p-denominator exponent q, p ≠ 0, has form (1): V = (p^q V)/p^q. -/
lemma hasForm_of_isDenomExpR {R : Set ℂ} {p : ℂ} (hp : p ≠ 0) {m n : ℕ}
    {V : Matrix (Fin m) (Fin n) ℂ} {q : ℕ} (h : IsDenomExpR R p V q) : HasForm R p V :=
  ⟨q, p ^ q • V, fun i j => h i j, by
    rw [smul_smul, one_div_mul_cancel (pow_ne_zero q hp), one_smul]⟩

/-- The entries of an m × n matrix as one vector of length m · n, so that the vector lemmas of
the case files apply to matrices. -/
def matEntries {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℂ) : Fin (m * n) → ℂ :=
  fun k => V (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

lemma matEntries_apply {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℂ) (i : Fin m) (j : Fin n) :
    matEntries V (finProdFinEquiv (i, j)) = V i j := by
  simp [matEntries]

/-- §5.2 (p. 12): "We now focus on the group of n × n unitary matrices with entries in D[√2].
The elements of this group can be written as V = W/√2^q (6) where q ∈ ℕ and W is a matrix over
ℤ[√2]." -/
theorem form_6 {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (_hU : V ∈ unitaryGroup (Fin n) ℂ)
    (hV : ∀ i j, V i j ∈ DSqrt2) : HasForm ZSqrt2 s2 V := by
  obtain ⟨q, hq⟩ := exists_denomExpS2 (v := matEntries V) (fun k => hV _ _)
  exact hasForm_of_isDenomExpR sqrt2_ne_zero (q := q) fun i j => by
    simpa only [matEntries_apply] using hq (finProdFinEquiv (i, j))

/-- §5.3 (p. 13): "We now consider the group of n × n unitary matrices with entries in D[i√2].
Such matrices can be written as V = W/(i√2)^q (8) where q ∈ ℕ and W is a matrix over
ℤ[i√2]." -/
theorem form_8 {n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) (_hU : V ∈ unitaryGroup (Fin n) ℂ)
    (hV : ∀ i j, V i j ∈ DISqrt2) : HasForm ZISqrt2 r2 V := by
  obtain ⟨q, hq⟩ := exists_denomExpIS2 (v := matEntries V) (fun k => hV _ _)
  exact hasForm_of_isDenomExpR r2_ne_zero (q := q) fun i j => by
    simpa only [matEntries_apply] using hq (finProdFinEquiv (i, j))

/-- §5.4 (p. 15): "If V is a matrix over D[i], then V can be written as V = W/2^q where q ∈ ℕ
and W is a matrix over ℤ[i]. For our purposes, however, it is more convenient to express these
matrices as V = W/(1 + i)^q (11) where q ∈ ℕ and W is a matrix over ℤ[i]." -/
theorem form_11 {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℂ) (hV : ∀ i j, V i j ∈ DI) :
    HasForm ZI 2 V ∧ HasForm ZI (1 + 𝐢) V := by
  refine ⟨?_, ?_⟩
  · have hD : ∀ i j, ∃ a ∈ D, ∃ b ∈ D, a + b * 𝐢 = V i j := hV
    choose a ha b hb hab using hD
    obtain ⟨qa, hqa⟩ := exists_denomExp (v := matEntries (Matrix.of a)) (fun k => ha _ _)
    obtain ⟨qb, hqb⟩ := exists_denomExp (v := matEntries (Matrix.of b)) (fun k => hb _ _)
    refine hasForm_of_isDenomExpR two_ne_zero (q := qa + qb) fun i j => ?_
    obtain ⟨za, hza⟩ := IsDenomExp_mono qb hqa (finProdFinEquiv (i, j))
    obtain ⟨zb, hzb⟩ := IsDenomExp_mono qa hqb (finProdFinEquiv (i, j))
    rw [matEntries_apply, Matrix.of_apply] at hza hzb
    rw [add_comm qb qa] at hzb
    refine ⟨za, zb, ?_⟩
    rw [← hab i j]
    linear_combination -hza - 𝐢 * hzb
  · obtain ⟨q, hq⟩ := exists_denomExpI (v := matEntries V) (fun k => hV _ _)
    exact hasForm_of_isDenomExpR one_add_I_ne_zero (q := q) fun i j => by
      simpa only [matEntries_apply] using hq (finProdFinEquiv (i, j))

/-! ## "Strictly outside" and "slightly larger" (§5.1.1, §5.4.1) -/

/-- 1/√2 ∉ D, since √2 is irrational. -/
lemma inv_sqrt2_not_mem_D : (1 / s2 : ℂ) ∉ D := by
  rintro ⟨u, q, h⟩
  rw [div_eq_div_iff (pow_ne_zero _ two_ne_zero) sqrt2_ne_zero, one_mul] at h
  have h2 : (u : ℝ) * Real.sqrt 2 = 2 ^ q := by exact_mod_cast h
  have hu : (u : ℝ) ≠ 0 := by
    intro hu0
    rw [hu0, zero_mul] at h2
    exact absurd h2.symm (by positivity)
  exact irrational_sqrt_two.ne_rat ((2 : ℚ) ^ q / u) (by
    push_cast
    field_simp
    linear_combination h2)

/-- §5.1.1 (p. 11): "the H gate lies strictly outside of U_{2ⁿ}(D), having denominator √2",
while it is of the form W/√2^q with W over ℤ. So the matrices of form (4) are "a slightly more
general" set than U(D). -/
theorem H_strictly_outside :
    H ∉ unitaryOver D 1 ∧ ∃ (q : ℕ) (W : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ),
      (∀ i j, W i j ∈ Zint) ∧ H = (1 / s2 ^ q) • W := by
  refine ⟨fun h => inv_sqrt2_not_mem_D ?_, 1, !![1, 1; 1, -1], fun i j => ?_, ?_⟩
  · have := h.2 0 0
    rwa [H_apply] at this
  · fin_cases i <;> fin_cases j <;> simp [Zint] <;> exact ⟨-1, by simp⟩
  · rw [pow_one s2]
    rfl

/-- §5.4.1 (p. 16): "Replacing ωH with H yields a slightly larger set of unitaries": every
unitary over D[i] has the form W/√2^q with W over ℤ[i], and H has that form but is not over
D[i]. -/
theorem DI_slightly_smaller :
    (∀ {N : ℕ} (V : Matrix (Fin N) (Fin N) ℂ), (∀ i j, V i j ∈ DI) →
      ∃ (q : ℕ) (W : Matrix (Fin N) (Fin N) ℂ), (∀ i j, W i j ∈ ZI) ∧ V = (1 / s2 ^ q) • W) ∧
    ¬ (∀ i j, H i j ∈ DI) := by
  refine ⟨fun V hV => ?_, fun h => ?_⟩
  · -- each entry is (a + b i)/2^p; take a common power 2^p = √2^{2p}
    have he : ∀ i j, ∃ (p : ℕ) (z : ℂ), z ∈ ZI ∧ V i j = z / 2 ^ p := by
      intro i j
      obtain ⟨x₀, ⟨a, p, rfl⟩, x₁, ⟨b, r, rfl⟩, e⟩ := hV i j
      refine ⟨p + r, (a * 2 ^ r : ℤ) + (b * 2 ^ p : ℤ) * 𝐢, ZI_mk _ _, ?_⟩
      rw [← e]
      push_cast
      field_simp
      ring
    choose p z hz hVz using he
    obtain ⟨P, hP⟩ : ∃ P, ∀ i j, p i j ≤ P :=
      ⟨∑ i, ∑ j, p i j, fun i j => (Finset.single_le_sum (f := fun j => p i j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (Finset.single_le_sum
          (f := fun i => ∑ j, p i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))⟩
    refine ⟨2 * P, Matrix.of fun i j => z i j * 2 ^ (P - p i j), fun i j => ?_, ?_⟩
    · obtain ⟨a, b, e⟩ := hz i j
      rw [Matrix.of_apply, ← e]
      exact ⟨a * 2 ^ (P - p i j), b * 2 ^ (P - p i j), by push_cast; ring⟩
    · ext i j
      rw [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hVz i j, pow_mul,
        show s2 ^ 2 = 2 by rw [sq, s2_mul_self]]
      have : (2 : ℂ) ^ P = 2 ^ p i j * 2 ^ (P - p i j) := by
        rw [← pow_add, Nat.add_sub_cancel' (hP i j)]
      rw [this]
      field_simp
  · obtain ⟨x₀, hx₀, x₁, hx₁, e⟩ := h 0 0
    rw [H_apply] at e
    have him := congrArg Complex.im e
    obtain ⟨b, r, rfl⟩ := hx₁
    have hb : ((b : ℂ) / 2 ^ r).im = 0 := by
      rw [show (2 : ℂ) ^ r = ((2 ^ r : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_im]
      simp
    have hre : ((b : ℂ) / 2 ^ r).re = (b : ℝ) / 2 ^ r := by
      rw [show (2 : ℂ) ^ r = ((2 ^ r : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re]
      simp
    have hx0im : x₀.im = 0 := by
      obtain ⟨a, p, rfl⟩ := hx₀
      rw [show (2 : ℂ) ^ p = ((2 ^ p : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_im]
      simp
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, hb, hre, hx0im,
      mul_zero, mul_one, zero_add] at him
    simp [σ, Complex.div_im] at him
    -- x₁ = 0, so x₀ = 1/√2 ∈ D
    have hb0 : (b : ℂ) / 2 ^ r = 0 := by
      apply Complex.ext
      · rw [hre]; simpa using him
      · rw [hb]; simp
    rw [hb0, zero_mul, add_zero] at e
    have hs : (1 / s2 : ℂ) = (σ 0 0 : ℂ) / (Real.sqrt 2 : ℂ) := by simp [σ]
    apply inv_sqrt2_not_mem_D
    rw [hs, ← e]
    exact hx₀

/-! ## The remark after Lemma 5.8 -/

/-- The remark after Lemma 5.8 (p. 11), as written, is false: v = (2, 2)/√2³ = (1, 1)/√2 is a
unit vector of the form u/√2^q with u an integer vector, q = 3 odd and dimension n = 2 < 4
(FINDINGS.md, I13). -/
theorem remark_5_8_counterexample :
    let u : Fin 2 → ℤ := fun _ => 2
    let v : Fin 2 → ℂ := (1 / s2) ^ 3 • (fun i => (u i : ℂ))
    star v ⬝ᵥ v = 1 := by
  intro u v
  have hs : star s2 = s2 := Complex.conj_ofReal _
  have hc : star ((1 / s2) ^ 3) = (1 / s2) ^ 3 := by
    rw [star_pow, star_div₀, star_one, hs]
  have hcc : (1 / s2) ^ 3 * (1 / s2) ^ 3 = (1 / 2 : ℂ) ^ 3 := by
    rw [← mul_pow, div_mul_div_comm, one_mul, s2_mul_self]
  show star ((1 / s2) ^ 3 • (fun i => (u i : ℂ))) ⬝ᵥ ((1 / s2) ^ 3 • (fun i => (u i : ℂ))) = 1
  rw [star_smul, smul_dotProduct, dotProduct_smul, star_dot_intCast, hc, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, hcc]
  simp [u]
  norm_num

/-- The remark after Lemma 5.8 (p. 11), with q the least √2-denominator exponent, as Lemma
5.8's proof needs: there is no unit vector v = u/√2^q with u an integer vector, q odd, q ≥ 3,
q least, and dimension n < 4. (FINDINGS.md, I13.) -/
theorem remark_5_8 {n : ℕ} (hn : n < 4) (v : Fin n → ℂ) (hunit : star v ⬝ᵥ v = 1) {q : ℕ}
    (hq : Odd q) (hq3 : 3 ≤ q) (u : Fin n → ℤ) (hv : v = (1 / s2) ^ q • (fun i => (u i : ℂ)))
    (hleast : ∀ q' < q, ¬ ∃ u' : Fin n → ℤ, v = (1 / s2) ^ q' • (fun i => (u' i : ℂ))) :
    False := by
  have hsum := sum_sq_sqrt2 hv hunit
  -- some u_k is odd, since otherwise u = 2u′ and q − 2 is an exponent
  have hodd : ∃ i, Odd (u i) := by
    by_contra h
    simp only [not_exists, Int.not_odd_iff_even] at h
    have he : ∀ i, ∃ r, u i = 2 * r := fun i => by
      obtain ⟨r, hr⟩ := h i
      exact ⟨r, by omega⟩
    choose u' hu' using he
    apply hleast (q - 2) (by omega) ⟨u', ?_⟩
    rw [hv]
    have hq2 : q = q - 2 + 2 := by omega
    rw [hq2, pow_add]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, hu' i]
    push_cast
    rw [show (1 / s2) ^ 2 = (1 / 2 : ℂ) by rw [div_pow, one_pow, sq, s2_mul_self]]
    ring
  -- the number of odd u_k is ≡ Σ u_k² = 2^q ≡ 0 (mod 4)
  have hcount : ((Finset.univ.filter (fun i => Odd (u i))).card : ℤ) % 4 = 0 := by
    rw [← sum_sq_emod_four, hsum]
    obtain ⟨k, rfl⟩ := hq
    exact Int.emod_eq_zero_of_dvd ⟨2 ^ (2 * k - 1), by
      rw [show 2 * k + 1 = 2 + (2 * k - 1) by omega, pow_add]; norm_num⟩
  have hpos : 0 < (Finset.univ.filter (fun i => Odd (u i))).card := by
    obtain ⟨i, hi⟩ := hodd
    exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
  have hle : (Finset.univ.filter (fun i => Odd (u i))).card ≤ n :=
    (Finset.card_filter_le _ _).trans (by simp)
  omega

/-! ## Lemma A.6: the two-level S with two dirty ancillas -/

section A6

variable {w k : ℕ}

/-- CᵏX does not touch a wire T outside its wires, so it commutes with setting bit T. -/
lemma stepX_update_comm (a : Fin (k + 1) ↪ Fin w) {T : Fin w} (hT : T ∉ Set.range a)
    (x : Fin w → Fin 2) (b : Fin 2) :
    stepX a (Function.update x T b) = Function.update (stepX a x) T b := by
  funext i
  have hctrl : ∀ t : Fin k, Function.update x T b (a (Fin.castSucc t)) = x (a (Fin.castSucc t)) :=
    fun t => Function.update_of_ne (fun h => hT ⟨_, h⟩) _ _
  by_cases hi : i = T
  · subst hi
    rw [Function.update_self, stepX_apply_of_ne a _ (fun h => hT ⟨_, h.symm⟩),
      Function.update_self]
  · rw [Function.update_of_ne hi, stepX_apply, stepX_apply, Function.update_of_ne hi]
    simp only [hctrl]

/-- Conjugating a gate on target T by CᵏX on other wires: the control condition is read off
the bit string after CᵏX. -/
lemma conj_ctrlX_onTarget (a : Fin (k + 1) ↪ Fin w) {T : Fin w} (hT : T ∉ Set.range a)
    (Φ : (Fin w → Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    placed (ctrl k (m := 1) X) a * (onTarget T Φ * placed (ctrl k (m := 1) X) a) =
      onTarget T (fun z => Φ (stepX a z)) := by
  apply bv_ext
  intro x y
  rw [bv_ctrlX_mul, bv_mul_ctrlX, bv_onTarget, bv_onTarget]
  have hTa : T ≠ a (Fin.last k) := fun h => hT ⟨_, h.symm⟩
  have key : ∀ x y : Fin w → Fin 2, (∀ s, s ≠ T → x s = y s) →
      ∀ s, s ≠ T → stepX a x s = stepX a y s := by
    intro x y h s hs
    have hc : ∀ t : Fin k, x (a (Fin.castSucc t)) = y (a (Fin.castSucc t)) :=
      fun t => h _ (fun e => hT ⟨_, e⟩)
    rw [stepX_apply, stepX_apply, h s hs]
    simp only [hc]
  have hiff : (∀ s, s ≠ T → stepX a x s = stepX a y s) ↔ (∀ s, s ≠ T → x s = y s) := by
    refine ⟨fun h => ?_, key x y⟩
    have := key _ _ h
    simpa only [stepX_stepX] using this
  by_cases h : ∀ s, s ≠ T → x s = y s
  · rw [if_pos (hiff.2 h), if_pos h, stepX_apply_of_ne a x hTa, stepX_apply_of_ne a y hTa,
      ← stepX_update_comm a hT]
  · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]

lemma Zg_mul_S_pow_three : Zg * S ^ 3 = S := by
  rw [S_pow_three]; brute2

/-- The circuit of Lemma A.6, on the controls c, the dirty ancilla d and the target T. In time
order: CᵏX from c onto d, CS from d onto T, CᵏX again, CS† from d onto T, Cᵏ⁺¹Z from c and d
onto T. -/
lemma ctrlS_circuit (c : Fin k ↪ Fin w) {T d : Fin w} (hT : T ∉ Set.range c)
    (hd : d ∉ Set.range c) (hdT : d ≠ T) (hTd : T ∉ Set.range (snocEmb c d hd)) :
    placed (ctrl k (m := 1) S) (snocEmb c T hT) =
      placed (ctrl (k + 1) (m := 1) Zg) (snocEmb (snocEmb c d hd) T hTd) *
        placed (ctrl 1 (m := 1) (S ^ 3)) (pair d T hdT) *
        placed (ctrl k (m := 1) X) (snocEmb c d hd) *
        placed (ctrl 1 (m := 1) S) (pair d T hdT) *
        placed (ctrl k (m := 1) X) (snocEmb c d hd) := by
  rw [placed_cf_eq_onTarget (S ^ 3) hdT, placed_cf_eq_onTarget S hdT]
  simp only [mul_assoc]
  rw [conj_ctrlX_onTarget _ hTd, placed_ctrl_eq_onTarget S (snocEmb c T hT),
    placed_ctrl_eq_onTarget Zg (snocEmb (snocEmb c d hd) T hTd)]
  simp only [snocEmb_last, snocEmb_castSucc]
  rw [onTarget_mul, onTarget_mul]
  apply onTarget_congr
  intro x _
  have hZ : (∀ i : Fin (k + 1), x (snocEmb c d hd i) = 1) ↔
      (∀ i : Fin k, x (c i) = 1) ∧ x d = 1 := by
    rw [Fin.forall_fin_succ']
    simp only [snocEmb_castSucc, snocEmb_last]
  have hstep : stepX (snocEmb c d hd) x d =
      if ∀ i : Fin k, x (c i) = 1 then x d + 1 else x d := by
    have := stepX_target (snocEmb c d hd) x
    simp only [snocEmb_last, snocEmb_castSucc] at this
    exact this
  have hx : x d = 0 ∨ x d = 1 := by
    rcases Fin.exists_fin_two.1 ⟨x d, rfl⟩ with h | h <;> simp [h]
  by_cases p : ∀ i : Fin k, x (c i) = 1
  · rw [if_pos p] at hstep
    rcases hx with h0 | h1
    · have h01 : x d + 1 = 1 := by rw [h0]; rfl
      rw [if_pos p, if_neg (fun h => by rw [hZ] at h; rw [h.2] at h0; exact absurd h0 (by decide)),
        if_neg (by rw [h0]; decide), hstep, if_pos h01, one_mul, one_mul]
    · have h10 : x d + 1 = 0 := by rw [h1]; rfl
      rw [if_pos p, if_pos (hZ.2 ⟨p, h1⟩), if_pos h1, hstep, if_neg (by rw [h10]; decide),
        mul_one, Zg_mul_S_pow_three]
  · rw [if_neg p] at hstep
    rw [if_neg p, if_neg (fun h => p (hZ.1 h).1), hstep]
    rcases hx with h0 | h1
    · rw [if_neg (by rw [h0]; decide), if_neg (by rw [h0]; decide), one_mul, one_mul]
    · rw [if_pos h1, if_pos h1, S_pow_three_mul_S, one_mul]

/-- The proof of Lemma A.6 (p. 21): the fully controlled S, Cⁿ⁻¹S on n = k + 1 qubits, as a
circuit over {X, CX, CCX, ωH, S} on the two dirty ancillas. -/
lemma placed_ctrlS_mem (k : ℕ) :
    placed (ctrl k (m := 1) S) (Fin.castAddEmb 2) ∈ circuitMatrices gatesWS (k + 1 + 2) := by
  -- wires: controls 0, …, k − 1, target k, dirty ancillas d = k + 1 and r = k + 2
  set c : Fin k ↪ Fin (k + 1 + 2) := Fin.castSuccEmb.trans (Fin.castAddEmb 2) with hc
  set T : Fin (k + 1 + 2) := Fin.castAdd 2 (Fin.last k) with hT
  set d : Fin (k + 1 + 2) := Fin.natAdd (k + 1) 0 with hd
  set r : Fin (k + 1 + 2) := Fin.natAdd (k + 1) 1 with hr
  have hcv : ∀ i, (c i : ℕ) = i := fun i => rfl
  have hTc : T ∉ Set.range c := by
    rintro ⟨i, hi⟩
    have := congrArg Fin.val hi
    simp only [hcv, hT, Fin.val_castAdd, Fin.val_last] at this
    omega
  have hdc : d ∉ Set.range c := by
    rintro ⟨i, hi⟩
    have := congrArg Fin.val hi
    simp only [hcv, hd, Fin.val_natAdd] at this
    omega
  have hrc : r ∉ Set.range c := by
    rintro ⟨i, hi⟩
    have := congrArg Fin.val hi
    simp only [hcv, hr, Fin.val_natAdd] at this
    omega
  have hdT : d ≠ T := fun h => by
    have := congrArg Fin.val h
    simp [hd, hT] at this
  have hrT : r ≠ T := fun h => by
    have := congrArg Fin.val h
    simp [hr, hT] at this
    omega
  have hrd : r ≠ d := fun h => by
    have := congrArg Fin.val h
    simp [hr, hd] at this
  have hTd : T ∉ Set.range (snocEmb c d hdc) := not_mem_range_snocEmb hdc hTc hdT.symm
  have hrcd : r ∉ Set.range (snocEmb c d hdc) := not_mem_range_snocEmb hdc hrc hrd
  have hrZ : r ∉ Set.range (snocEmb (snocEmb c d hdc) T hTd) :=
    not_mem_range_snocEmb hTd hrcd hrT
  have hrp : r ∉ Set.range (pair d T hdT) := by
    rintro ⟨i, hi⟩
    fin_cases i
    · exact hrd hi.symm
    · exact hrT hi.symm
  have he : (Fin.castAddEmb 2 : Fin (k + 1) ↪ Fin (k + 1 + 2)) = snocEmb c T hTc := by
    refine Function.Embedding.ext (fun i => ?_)
    induction i using Fin.lastCases with
    | last => rw [snocEmb_last]; rfl
    | cast i => rw [snocEmb_castSucc]; rfl
  rw [he, ctrlS_circuit c hTc hdc hdT hTd]
  have hS1 : placed (ctrl 1 (m := 1) S) (pair d T hdT) ∈ circuitMatrices gatesWS (k + 1 + 2) := by
    simpa using cs_mem_gen (pair d T hdT) hrp 1
  exact mul_mem_circuitMatrices (mul_mem_circuitMatrices (mul_mem_circuitMatrices
    (mul_mem_circuitMatrices
      (ctrlZ_mem_gatesWS _ (ctrlX_mem_gatesWS _ hrZ)) (cs_mem_gen (pair d T hdT) hrp 3))
    (ctrlX_mem_gatesWS _ hTd)) hS1) (ctrlX_mem_gatesWS _ hTd)

end A6

/-! ## Lemmas A.1, A.2, A.5 and A.6 on any pair of levels

The paper's proofs draw each two-level gate on the last pair of levels, as a fully controlled
gate. On any other pair of levels a, W_[a] = P_τ (CᵏW) P_τ⁻¹ for a permutation matrix P_τ
(`exists_perm_multiLevel`, the argument of Corollary 4.3), and Proposition 4.1 gives P_τ over
{X, CX, CCX} with the same dirty ancilla. -/

section AppLevels

/-- A circuit for CᵏW with d ≥ 1 dirty ancillas gives one for W_[a] on any pair of levels a:
W_[a] = P_τ (CᵏW) P_τ⁻¹, with P_τ from Proposition 4.1 on the first ancilla. -/
lemma representsDirty_twoLevel {G : Set Gate} (hG : toffoliGates ⊆ G) {k d : ℕ} (hd : 1 ≤ d)
    {W : Matrix (Fin 2) (Fin 2) ℂ} (hW : W ∈ unitaryGroup (Fin 2) ℂ)
    (hC : placed (ctrl k (m := 1) W) (Fin.castAddEmb d) ∈ circuitMatrices G (k + 1 + d))
    (a : Fin 2 ↪ Fin (2 ^ (k + 1))) :
    RepresentsDirty G (k + 1) d (multiLevel W a) := by
  obtain ⟨τ, hτ⟩ := exists_perm_multiLevel k (m := 1) W a
  have hτ' : multiLevel W a = τ.permMatrix ℂ * ctrl k (m := 1) W * τ⁻¹.permMatrix ℂ := hτ
  have hP : ∀ σ : Equiv.Perm (Fin (2 ^ (k + 1))),
      placed (σ.permMatrix ℂ) (Fin.castAddEmb d) ∈ circuitMatrices G (k + 1 + d) := by
    intro σ
    have he : (Fin.castAddEmb d : Fin (k + 1) ↪ Fin (k + 1 + d)) =
        (Fin.castAddEmb 1).trans ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩ := by
      ext i
      rfl
    rw [he, ← placed_placed]
    exact placed_mem_of_mem (circuitMatrices_mono hG
      (placed_permMatrix_mem multiLevel_X_mem_gray representsDirty_ctrlX σ)) _
  refine representsDirty_of_placed (mL_unitary hW a) ?_
  rw [hτ', placed_mul, placed_mul]
  exact mul_mem_circuitMatrices (mul_mem_circuitMatrices (hP τ) hC) (hP τ⁻¹)

/-- There is no pair of levels on 0 qubits. -/
lemma no_pair_zero (a : Fin 2 ↪ Fin (2 ^ 0)) : False := by
  have h01 : a 0 = a 1 := by
    apply Fin.ext
    have h0 := (a 0).isLt
    have h1 := (a 1).isLt
    simp only [pow_zero] at h0 h1
    omega
  exact absurd (a.injective h01) (by decide)

/-- The last wire is outside the first k + 1. -/
lemma last_not_mem_castAdd (k : ℕ) :
    Fin.last (k + 1) ∉ Set.range (Fin.castAddEmb 1 : Fin (k + 1) ↪ Fin (k + 1 + 1)) := by
  rintro ⟨i, hi⟩
  have := congrArg Fin.val hi
  simp only [Fin.castAddEmb_apply, Fin.val_castAdd, Fin.val_last] at this
  omega

/-- Lemma A.1 (p. 19). For any n, the n-qubit two-level X and Z gates can be represented over
the gate set {X, CX, CCX, F} with a single dirty ancilla. -/
theorem lemma_A_1 (n : ℕ) (a : Fin 2 ↪ Fin (2 ^ n)) :
    RepresentsDirty gatesF n 1 (multiLevel X a) ∧ RepresentsDirty gatesF n 1 (multiLevel Zg a) := by
  -- "Recall that the two-level X gate is representable over {X, CX, CCX} with a single dirty
  -- ancilla [9]"
  refine ⟨representsDirty_of_placed (mL_unitary X_unitary a) (circuitMatrices_mono
    toffoliGates_sub_gatesF (placed_X_pair_mem multiLevel_X_mem_gray representsDirty_ctrlX a)), ?_⟩
  cases n with
  | zero => exact (no_pair_zero a).elim
  | succ k =>
    -- Z = F⁶ X F² on the target of CᵏX
    exact representsDirty_twoLevel toffoliGates_sub_gatesF le_rfl Zg_unitary
      (ctrlZ_mem_gatesF _ (ctrlX_mem_gatesF _ (last_not_mem_castAdd k))) a

lemma ZXF_unitary : ZXF ∈ unitaryGroup (Fin 2) ℂ :=
  Submonoid.mul_mem _ (Submonoid.mul_mem _ Zg_unitary X_unitary) F_unitary

/-- Lemma A.2 (p. 19). For any n, the n-qubit two-level ZXF gate can be represented over
{X, CX, CCX, F} with a single dirty ancilla. -/
theorem lemma_A_2 (n : ℕ) (a : Fin 2 ↪ Fin (2 ^ n)) :
    RepresentsDirty gatesF n 1 (multiLevel ZXF a) := by
  cases n with
  | zero => exact (no_pair_zero a).elim
  | succ k =>
    -- ZXF = X(ZXF) · X · (ZXF)X on the target of CᵏX
    exact representsDirty_twoLevel toffoliGates_sub_gatesF le_rfl ZXF_unitary
      (ctrlZXF_mem_gatesF _ (ctrlX_mem_gatesF _ (last_not_mem_castAdd k))) a

/-- Lemma A.5 (p. 21). For any n, the n-qubit two-level X and Z gates can be represented over
the gate set {X, CX, CCX, ωH, S} with a single dirty ancilla. -/
theorem lemma_A_5 (n : ℕ) (a : Fin 2 ↪ Fin (2 ^ n)) :
    RepresentsDirty gatesWS n 1 (multiLevel X a) ∧
      RepresentsDirty gatesWS n 1 (multiLevel Zg a) := by
  -- "Recall that the two-level X gate is representable over {X, CX, CCX} with a single dirty
  -- ancilla [9]"
  refine ⟨representsDirty_of_placed (mL_unitary X_unitary a) (circuitMatrices_mono
    toffoliGates_sub_gatesWS (placed_X_pair_mem multiLevel_X_mem_gray representsDirty_ctrlX a)),
    ?_⟩
  cases n with
  | zero => exact (no_pair_zero a).elim
  | succ k =>
    -- Z = (ωH)† X (ωH) on the target of CᵏX
    exact representsDirty_twoLevel toffoliGates_sub_gatesWS le_rfl Zg_unitary
      (ctrlZ_mem_gatesWS _ (ctrlX_mem_gatesWS _ (last_not_mem_castAdd k))) a

/-- Lemma A.6 (p. 21). For any n, the n-qubit two-level S operators can be represented over
{X, CX, CCX, ωH, S} with two dirty ancillas. -/
theorem lemma_A_6 (n : ℕ) (a : Fin 2 ↪ Fin (2 ^ n)) :
    RepresentsDirty gatesWS n 2 (multiLevel S a) := by
  cases n with
  | zero => exact (no_pair_zero a).elim
  | succ k =>
    exact representsDirty_twoLevel toffoliGates_sub_gatesWS (by norm_num) S_unitary
      (placed_ctrlS_mem k) a

end AppLevels

/-! ## Appendix A for the small n that the main lemmas leave out -/

section AppSmall

/-- Proposition A.3 (p. 20), n = 1: the 1-qubit two-level XZ and ZX gates without ancillas. -/
theorem prop_A_3_one : X * Zg ∈ circuitMatrices gatesF 1 ∧ Zg * X ∈ circuitMatrices gatesF 1 := by
  have hZ := Zg_mem_gatesF (Function.Embedding.refl (Fin 1))
  have hX := X_mem_gatesF (Function.Embedding.refl (Fin 1))
  rw [placed_refl] at hZ hX
  exact ⟨mul_mem_circuitMatrices hX hZ, mul_mem_circuitMatrices hZ hX⟩

/-- Proposition A.4 (p. 20), n = 1: the 1-qubit two-level FZ and ZF gates without ancillas. -/
theorem prop_A_4_one : F * Zg ∈ circuitMatrices gatesF 1 ∧ Zg * F ∈ circuitMatrices gatesF 1 := by
  have hZ := Zg_mem_gatesF (Function.Embedding.refl (Fin 1))
  have hF := F_mem_gatesF' (Function.Embedding.refl (Fin 1))
  rw [placed_refl] at hZ hF
  exact ⟨mul_mem_circuitMatrices hF hZ, mul_mem_circuitMatrices hZ hF⟩

/-- Proposition A.4 (p. 20), n = 2: "In the n = 1 and n = 2 cases, this is trivially true, as the
controlled F and controlled Z are both implementable without ancillas." -/
theorem prop_A_4_two :
    ctrl 1 (m := 1) (F * Zg) ∈ circuitMatrices gatesF 2 ∧
      ctrl 1 (m := 1) (Zg * F) ∈ circuitMatrices gatesF 2 := by
  have hZ := (representsClean_zero_iff.1 (representsClean_of_representsDirty czF_dirty)).2
  have hF := (representsClean_zero_iff.1 (representsClean_of_representsDirty cfF_dirty)).2
  rw [ctrl_mul', ctrl_mul']
  exact ⟨mul_mem_circuitMatrices hF hZ, mul_mem_circuitMatrices hZ hF⟩

/-- Proposition A.9 (p. 22), n = 1: the 1-qubit two-level ωSH and ωHS without ancillas. -/
theorem prop_A_9_one :
    S * omegaH ∈ circuitMatrices gatesWS 1 ∧ omegaH * S ∈ circuitMatrices gatesWS 1 := by
  have hS := S_mem_gatesWS' (Function.Embedding.refl (Fin 1))
  have hW := omegaH_mem_gatesWS' (Function.Embedding.refl (Fin 1))
  rw [placed_refl] at hS hW
  exact ⟨mul_mem_circuitMatrices hS hW, mul_mem_circuitMatrices hW hS⟩

/-- Proposition A.9 (p. 22), n = 2: "the 2-qubit two-level ωSH and ωHS operators can be
represented if CS is appended to the gate list", without ancillas, by the paper's circuit
C(ωSH) = CZ · (ωH)† · CS · ωH · CS (in matrix order). -/
theorem prop_A_9_two :
    ctrl 1 (m := 1) (S * omegaH) ∈
        circuitMatrices (gatesWS ∪ {(⟨2, ctrl 1 (m := 1) S⟩ : Gate)}) 2 ∧
      ctrl 1 (m := 1) (omegaH * S) ∈
        circuitMatrices (gatesWS ∪ {(⟨2, ctrl 1 (m := 1) S⟩ : Gate)}) 2 := by
  set G := gatesWS ∪ {(⟨2, ctrl 1 (m := 1) S⟩ : Gate)}
  have hmono : circuitMatrices gatesWS 2 ⊆ circuitMatrices G 2 :=
    circuitMatrices_mono Set.subset_union_left
  have hCS : placed (ctrl 1 (m := 1) S) (Function.Embedding.refl (Fin 2)) ∈
      circuitMatrices G 2 :=
    placed_mem_circuitMatrices (Set.mem_union_right _ rfl) _
  have hSH : ctrl 1 (m := 1) (S * omegaH) ∈ circuitMatrices G 2 := by
    rw [← placed_refl (ctrl 1 (m := 1) (S * omegaH)), cw2_eq]
    exact mul_mem_circuitMatrices (mul_mem_circuitMatrices (mul_mem_circuitMatrices
      (mul_mem_circuitMatrices (hmono (ctrlZ_mem_gatesWS _ (cx_mem_gatesWS _)))
        (hmono (omegaH_mem_gatesWS _ 7))) hCS) (hmono (omegaH_mem_gatesWS' _))) hCS
  refine ⟨hSH, ?_⟩
  rw [← placed_refl (ctrl 1 (m := 1) (omegaH * S)),
    placed_ctrl_conj omegaH_pow_seven_mul wHS_conj]
  refine mul_mem_circuitMatrices (mul_mem_circuitMatrices (hmono (omegaH_mem_gatesWS _ 7)) ?_)
    (hmono (omegaH_mem_gatesWS' _))
  rw [placed_refl]
  exact hSH

end AppSmall

/-! ## Proposition A.9, n = 2: without CS only Clifford operators

"For n = 2, if we do not use ancillas, we are left with the Clifford group generators and are
unable to implement non-Clifford operators." -/

section A9Clifford

open scoped Kronecker

/-- A one-wire gate A on wire t of a 2-wire circuit. -/
noncomputable abbrev P2 (t : Fin 2) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ := placed (k := 1) A (pt t)

lemma P2_mul_P2_apply (A B : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin (2 ^ 2)) :
    (P2 0 A * P2 1 B) i j = A (bits i 0) (bits j 0) * B (bits i 1) (bits j 1) := by
  have h := bv_placed_mul_placed (k := 1) (l := 1) A B (pt (0 : Fin 2)) (pt 1)
    (fun _ _ => by simp) (bits i) (bits j)
  rw [ite_eq_left (fun t h0 h1 => by
    fin_cases t
    · exact absurd ⟨0, rfl⟩ h0
    · exact absurd ⟨0, rfl⟩ h1)] at h
  simp only [bv, Equiv.symm_apply_apply] at h
  rw [h, bits_symm_one, bits_symm_one, bits_symm_one, bits_symm_one]
  rfl

lemma P2_zero_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin (2 ^ 2)) :
    P2 0 A i j = A (bits i 0) (bits j 0) * (1 : Matrix (Fin 2) (Fin 2) ℂ) (bits i 1) (bits j 1) := by
  rw [← P2_mul_P2_apply]; simp only [P2, placed_one, mul_one]

lemma P2_one_apply (B : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin (2 ^ 2)) :
    P2 1 B i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) (bits i 0) (bits j 0) * B (bits i 1) (bits j 1) := by
  rw [← P2_mul_P2_apply]; simp only [P2, placed_one, one_mul]

lemma bv_P2P2 (A B : Matrix (Fin 2) (Fin 2) ℂ) (x y : Fin 2 → Fin 2) :
    bv (P2 0 A * P2 1 B) x y = A (x 0) (y 0) * B (x 1) (y 1) := by
  simp only [bv, P2_mul_P2_apply, Equiv.apply_symm_apply]

lemma bv_P20 (A : Matrix (Fin 2) (Fin 2) ℂ) (x y : Fin 2 → Fin 2) :
    bv (P2 0 A) x y = A (x 0) (y 0) * (1 : Matrix (Fin 2) (Fin 2) ℂ) (x 1) (y 1) := by
  have h := bv_P2P2 A 1 x y
  rwa [show P2 1 (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 from placed_one _, mul_one] at h

lemma bv_P21 (B : Matrix (Fin 2) (Fin 2) ℂ) (x y : Fin 2 → Fin 2) :
    bv (P2 1 B) x y = (1 : Matrix (Fin 2) (Fin 2) ℂ) (x 0) (y 0) * B (x 1) (y 1) := by
  have h := bv_P2P2 1 B x y
  rwa [show P2 0 (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 from placed_one _, one_mul] at h

lemma bv_CX2 (x y : Fin 2 → Fin 2) :
    bv (w := 2) CX x y = if x 0 = 1 ∧ y 0 = 1 then X (x 1) (y 1) else if x = y then 1 else 0 := by
  rw [CX_eq_ctrl, bv_ctrl (n := 1) (m := 1), bits_symm_one, bits_symm_one]
  simp only [Fin.forall_fin_one]
  rfl

lemma sum_bits2 (f : (Fin 2 → Fin 2) → ℂ) :
    ∑ z, f z = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [← (piFinTwoEquiv fun _ => Fin 2).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, piFinTwoEquiv_symm_apply]
  rw [← add_assoc]; rfl

lemma bits2_eta (x : Fin 2 → Fin 2) : x = ![x 0, x 1] := by
  funext t; fin_cases t <;> rfl

macro "cx_tac" : tactic => `(tactic| (
  apply bv_ext (w := 2)
  intro x y
  rw [bits2_eta x, bits2_eta y]
  generalize x 0 = a, x 1 = b, y 0 = c, y 1 = d
  simp only [bv_mul, sum_bits2, bv_P2P2, bv_P20, bv_P21, bv_CX2]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [X, Zg, Matrix.one_apply]))

/-- CX on the wires 0 (control) and 1 (target) of a 2-wire circuit. -/
noncomputable abbrev CX2 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ :=
  placed (k := 2) CX (Function.Embedding.refl (Fin 2))

lemma bv_CX2' (x y : Fin 2 → Fin 2) :
    bv CX2 x y = if x 0 = 1 ∧ y 0 = 1 then X (x 1) (y 1) else if x = y then 1 else 0 := by
  rw [CX2, placed_refl]; exact bv_CX2 x y

macro "cx_tac" : tactic => `(tactic| (
  apply bv_ext (w := 2)
  intro x y
  rw [bits2_eta x, bits2_eta y]
  generalize x 0 = a, x 1 = b, y 0 = c, y 1 = d
  simp only [bv_mul, sum_bits2, bv_P2P2, bv_P20, bv_P21, bv_CX2']
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [X, Zg, Matrix.one_apply]))

lemma CX_P0X : CX2 * P2 0 X = P2 0 X * P2 1 X * CX2 := by cx_tac
lemma CX_P0Z : CX2 * P2 0 Zg = P2 0 Zg * CX2 := by cx_tac
lemma CX_P1X : CX2 * P2 1 X = P2 1 X * CX2 := by cx_tac
lemma CX_P1Z : CX2 * P2 1 Zg = P2 0 Zg * P2 1 Zg * CX2 := by cx_tac

/-! ### The Pauli group on two qubits -/

/-- The phases ±1, ±i. -/
def phase4 : Set ℂ := {1, -1, Complex.I, -Complex.I}

/-- The one-qubit Paulis up to phase: I, X, Z and XZ (= −iY). -/
def pauli1 : Set (Matrix (Fin 2) (Fin 2) ℂ) := {1, X, Zg, X * Zg}

/-- The two-qubit Pauli group: c (A ⊗ B) with c ∈ {±1, ±i} and A, B ∈ {I, X, Z, XZ}. -/
def Pauli2 : Set (Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) :=
  {M | ∃ c ∈ phase4, ∃ A ∈ pauli1, ∃ B ∈ pauli1, M = c • (P2 0 A * P2 1 B)}

/-- U is in the Clifford group: U is unitary, and conjugation by U maps the Pauli group into
itself. -/
def Clifford2 (U : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) : Prop :=
  U ∈ unitaryGroup (Fin (2 ^ 2)) ℂ ∧ ∀ M ∈ Pauli2, ∃ M' ∈ Pauli2, U * M = M' * U

lemma placed_conjTranspose {k w : ℕ} (g : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)
    (a : Fin k ↪ Fin w) : (placed g a)ᴴ = placed gᴴ a := by
  ext i j
  simp only [conjTranspose_apply, placed]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (fun t ht => (h1 t ht).symm) h2
  · exact absurd (fun t ht => (h2 t ht).symm) h1
  · exact star_zero _

/-- A unitary gate placed on wires is unitary. -/
lemma placed_mem_unitaryGroup {k w : ℕ} {g : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ}
    (hg : g ∈ unitaryGroup (Fin (2 ^ k)) ℂ) (a : Fin k ↪ Fin w) :
    placed g a ∈ unitaryGroup (Fin (2 ^ w)) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at hg ⊢
  rw [placed_conjTranspose, ← placed_mul, hg, placed_one]

lemma CX_unitary : CX ∈ unitaryGroup (Fin 4) ℂ := by
  rw [CX_eq_ctrl]; exact ctrl_mem_unitaryGroup 1 X_unitary

lemma phase4_mul {c d : ℂ} (hc : c ∈ phase4) (hd : d ∈ phase4) : c * d ∈ phase4 := by
  simp only [phase4, Set.mem_insert_iff, Set.mem_singleton_iff] at hc hd ⊢
  rcases hc with rfl | rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl | rfl <;> simp

macro "m2_tac" : tactic => `(tactic| (
  ext i j; fin_cases i <;> fin_cases j <;> simp [X, Zg, Matrix.mul_apply, Fin.sum_univ_two]))

set_option linter.unusedTactic false in
lemma pauli1_mul {A A' : Matrix (Fin 2) (Fin 2) ℂ} (hA : A ∈ pauli1) (hA' : A' ∈ pauli1) :
    ∃ e ∈ phase4, ∃ A'' ∈ pauli1, A * A' = e • A'' := by
  simp only [pauli1, Set.mem_insert_iff, Set.mem_singleton_iff] at hA hA'
  have h1 : (1 : ℂ) ∈ phase4 := by simp [phase4]
  have hm : (-1 : ℂ) ∈ phase4 := by simp [phase4]
  have p1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ pauli1 := by simp [pauli1]
  have pX : X ∈ pauli1 := by simp [pauli1]
  have pZ : Zg ∈ pauli1 := by simp [pauli1]
  have pXZ : X * Zg ∈ pauli1 := by simp [pauli1]
  rcases hA with rfl | rfl | rfl | rfl <;> rcases hA' with rfl | rfl | rfl | rfl <;>
    first
    | (refine ⟨1, h1, _, p1, ?_⟩; m2_tac; done) | (refine ⟨1, h1, _, pX, ?_⟩; m2_tac; done)
    | (refine ⟨1, h1, _, pZ, ?_⟩; m2_tac; done) | (refine ⟨1, h1, _, pXZ, ?_⟩; m2_tac; done)
    | (refine ⟨-1, hm, _, p1, ?_⟩; m2_tac; done) | (refine ⟨-1, hm, _, pX, ?_⟩; m2_tac; done)
    | (refine ⟨-1, hm, _, pZ, ?_⟩; m2_tac; done) | (refine ⟨-1, hm, _, pXZ, ?_⟩; m2_tac; done)

lemma P2_comm (A B : Matrix (Fin 2) (Fin 2) ℂ) : P2 1 B * P2 0 A = P2 0 A * P2 1 B :=
  placed_pt_comm (by decide) B A

lemma Pauli2_smul {c : ℂ} (hc : c ∈ phase4) {M} (hM : M ∈ Pauli2) : c • M ∈ Pauli2 := by
  obtain ⟨d, hd, A, hA, B, hB, rfl⟩ := hM
  exact ⟨c * d, phase4_mul hc hd, A, hA, B, hB, by rw [smul_smul]⟩

lemma Pauli2_mul {M N} (hM : M ∈ Pauli2) (hN : N ∈ Pauli2) : M * N ∈ Pauli2 := by
  obtain ⟨c, hc, A, hA, B, hB, rfl⟩ := hM
  obtain ⟨d, hd, A', hA', B', hB', rfl⟩ := hN
  obtain ⟨e, he, A'', hA'', hAA⟩ := pauli1_mul hA hA'
  obtain ⟨f, hf, B'', hB'', hBB⟩ := pauli1_mul hB hB'
  refine ⟨c * d * (e * f), phase4_mul (phase4_mul hc hd) (phase4_mul he hf), A'', hA'', B'', hB'', ?_⟩
  have key : P2 0 A * P2 1 B * (P2 0 A' * P2 1 B') = P2 0 (A * A') * P2 1 (B * B') := by
    calc P2 0 A * P2 1 B * (P2 0 A' * P2 1 B') = P2 0 A * (P2 1 B * P2 0 A') * P2 1 B' := by
          simp only [mul_assoc]
      _ = P2 0 A * P2 0 A' * (P2 1 B * P2 1 B') := by rw [P2_comm]; simp only [mul_assoc]
      _ = _ := by rw [P2, P2, P2, P2, ← placed_mul, ← placed_mul]
  rw [smul_mul_smul_comm, key, hAA, hBB, P2, P2, placed_smul, placed_smul, smul_mul_smul_comm,
    smul_smul]

lemma one_mem_Pauli2 : (1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) ∈ Pauli2 :=
  ⟨1, by simp [phase4], 1, by simp [pauli1], 1, by simp [pauli1], by
    simp only [P2, placed_one, mul_one, one_smul]⟩

lemma P2_mem (t : Fin 2) {A} (hA : A ∈ pauli1) : P2 t A ∈ Pauli2 := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ pauli1 := by simp [pauli1]
  fin_cases t
  · exact ⟨1, by simp [phase4], A, hA, 1, h1, by simp only [P2, placed_one, mul_one, one_smul]; rfl⟩
  · exact ⟨1, by simp [phase4], 1, h1, A, hA, by simp only [P2, placed_one, one_mul, one_smul]; rfl⟩

lemma Clifford2_one : Clifford2 1 :=
  ⟨one_mem _, fun M hM => ⟨M, hM, by rw [one_mul, mul_one]⟩⟩

lemma Clifford2_mul {U V} (hU : Clifford2 U) (hV : Clifford2 V) : Clifford2 (U * V) := by
  refine ⟨mul_mem hU.1 hV.1, fun M hM => ?_⟩
  obtain ⟨M₁, hM₁, h₁⟩ := hV.2 M hM
  obtain ⟨M₂, hM₂, h₂⟩ := hU.2 M₁ hM₁
  exact ⟨M₂, hM₂, by rw [mul_assoc, h₁, ← mul_assoc, h₂, mul_assoc]⟩

/-- For a unitary U, it suffices to check X and Z on each wire. -/
lemma Clifford2_of_gen {U : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ}
    (hU : U ∈ unitaryGroup (Fin (2 ^ 2)) ℂ)
    (h : ∀ s : Fin 2, ∀ A ∈ ({X, Zg} : Set (Matrix (Fin 2) (Fin 2) ℂ)),
      ∃ M' ∈ Pauli2, U * P2 s A = M' * U) : Clifford2 U := by
  have h1 : ∀ s : Fin 2, ∀ A ∈ pauli1, ∃ M' ∈ Pauli2, U * P2 s A = M' * U := by
    intro s A hA
    simp only [pauli1, Set.mem_insert_iff, Set.mem_singleton_iff] at hA
    rcases hA with rfl | rfl | rfl | rfl
    · exact ⟨1, one_mem_Pauli2, by simp only [P2, placed_one, mul_one, one_mul]⟩
    · exact h s X (by simp)
    · exact h s Zg (by simp)
    · obtain ⟨M₁, hM₁, h₁⟩ := h s X (by simp)
      obtain ⟨M₂, hM₂, h₂⟩ := h s Zg (by simp)
      refine ⟨M₁ * M₂, Pauli2_mul hM₁ hM₂, ?_⟩
      rw [P2, placed_mul, ← mul_assoc, ← P2, h₁, mul_assoc, ← P2, h₂, mul_assoc]
  refine ⟨hU, fun M hM => ?_⟩
  obtain ⟨c, hc, A, hA, B, hB, rfl⟩ := hM
  obtain ⟨M₁, hM₁, h₁⟩ := h1 0 A hA
  obtain ⟨M₂, hM₂, h₂⟩ := h1 1 B hB
  refine ⟨c • (M₁ * M₂), Pauli2_smul hc (Pauli2_mul hM₁ hM₂), ?_⟩
  rw [mul_smul_comm, ← mul_assoc, h₁, mul_assoc, h₂, smul_mul_assoc, mul_assoc]

/-- A unitary one-qubit gate g on wire t is Clifford if g X g⁻¹ and g Z g⁻¹ are Paulis up to
phase. -/
lemma Clifford2_P2 (g : Matrix (Fin 2) (Fin 2) ℂ) (t : Fin 2) (hu : g ∈ unitaryGroup (Fin 2) ℂ)
    (hg : ∀ A ∈ ({X, Zg} : Set (Matrix (Fin 2) (Fin 2) ℂ)),
      ∃ e ∈ phase4, ∃ A' ∈ pauli1, g * A = e • (A' * g)) : Clifford2 (P2 t g) := by
  refine Clifford2_of_gen (placed_mem_unitaryGroup (k := 1) hu (pt t)) ?_
  intro s A hA
  by_cases hst : s = t
  · subst hst
    obtain ⟨e, he, A', hA', h⟩ := hg A hA
    refine ⟨e • P2 s A', Pauli2_smul he (P2_mem s hA'), ?_⟩
    rw [P2, P2, ← placed_mul, h, placed_smul, placed_mul, smul_mul_assoc]
  · have hA1 : A ∈ pauli1 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA
      rcases hA with rfl | rfl <;> simp [pauli1]
    exact ⟨P2 s A, P2_mem s hA1, placed_pt_comm (Ne.symm hst) g A⟩

lemma X_cliff : ∀ A ∈ ({X, Zg} : Set (Matrix (Fin 2) (Fin 2) ℂ)),
    ∃ e ∈ phase4, ∃ A' ∈ pauli1, X * A = e • (A' * X) := by
  intro A hA
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA
  rcases hA with rfl | rfl
  · exact ⟨1, by simp [phase4], X, by simp [pauli1], by rw [one_smul]⟩
  · exact ⟨-1, by simp [phase4], Zg, by simp [pauli1], by m2_tac⟩

lemma S_cliff : ∀ A ∈ ({X, Zg} : Set (Matrix (Fin 2) (Fin 2) ℂ)),
    ∃ e ∈ phase4, ∃ A' ∈ pauli1, S * A = e • (A' * S) := by
  intro A hA
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA
  rcases hA with rfl | rfl
  · exact ⟨Complex.I, by simp [phase4], X * Zg, by simp [pauli1], by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S, X, Zg, Matrix.mul_apply, Fin.sum_univ_two]⟩
  · exact ⟨1, by simp [phase4], Zg, by simp [pauli1], by
      ext i j; fin_cases i <;> fin_cases j <;> simp [S, Zg, Matrix.mul_apply, Fin.sum_univ_two]⟩

lemma omegaH_cliff : ∀ A ∈ ({X, Zg} : Set (Matrix (Fin 2) (Fin 2) ℂ)),
    ∃ e ∈ phase4, ∃ A' ∈ pauli1, omegaH * A = e • (A' * omegaH) := by
  intro A hA
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA
  rcases hA with rfl | rfl
  · exact ⟨1, by simp [phase4], Zg, by simp [pauli1], by
      ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two, omegaH_apply, Matrix.smul_apply,
        smul_eq_mul]; fin_cases i <;> fin_cases j <;> simp [σ, X, Zg]⟩
  · exact ⟨1, by simp [phase4], X, by simp [pauli1], by
      ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two, omegaH_apply, Matrix.smul_apply,
        smul_eq_mul]; fin_cases i <;> fin_cases j <;> simp [σ, X, Zg]⟩

/-! ### Every ancilla-free circuit over {X, CX, CCX, ωH, S} on two wires is Clifford -/

lemma pt_trans (i : Fin 2) (a : Fin 2 ↪ Fin 2) : (pt i).trans a = pt (a i) :=
  Function.Embedding.ext fun _ => rfl

lemma placed_P2 (i : Fin 2) (A : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 2 ↪ Fin 2) :
    placed (P2 i A) a = P2 (a i) A := by
  rw [P2, placed_placed, pt_trans]

lemma Clifford2_CX (a : Fin 2 ↪ Fin 2) : Clifford2 (placed (k := 2) CX a) := by
  have hCX : placed (k := 2) CX a = placed CX2 a := by
    rw [CX2, placed_placed]; rfl
  rw [hCX]
  refine Clifford2_of_gen (placed_mem_unitaryGroup (placed_mem_unitaryGroup CX_unitary _) a) ?_
  intro s A hA
  obtain ⟨i, rfl⟩ := Finite.surjective_of_injective a.injective s
  have pX : X ∈ pauli1 := by simp [pauli1]
  have pZ : Zg ∈ pauli1 := by simp [pauli1]
  rw [← placed_P2, ← placed_mul]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hA
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl <;> rcases hA with rfl | rfl
  · refine ⟨P2 (a 0) X * P2 (a 1) X, Pauli2_mul (P2_mem _ pX) (P2_mem _ pX), ?_⟩
    rw [CX_P0X, placed_mul, placed_mul, placed_P2, placed_P2]
  · refine ⟨P2 (a 0) Zg, P2_mem _ pZ, ?_⟩
    rw [CX_P0Z, placed_mul, placed_P2]
  · refine ⟨P2 (a 1) X, P2_mem _ pX, ?_⟩
    rw [CX_P1X, placed_mul, placed_P2]
  · refine ⟨P2 (a 0) Zg * P2 (a 1) Zg, Pauli2_mul (P2_mem _ pZ) (P2_mem _ pZ), ?_⟩
    rw [CX_P1Z, placed_mul, placed_mul,
      placed_P2, placed_P2]

lemma emb_one (a : Fin 1 ↪ Fin 2) : a = pt (a 0) :=
  Function.Embedding.ext fun i => by rw [Subsingleton.elim i 0]; rfl

lemma Clifford2_placed {M} (hM : M ∈ placedGates gatesWS 2) : Clifford2 M := by
  obtain ⟨g, hg, a, rfl⟩ := hM
  simp only [gatesWS, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl
  · rw [emb_one a]; exact Clifford2_P2 X _ X_unitary X_cliff
  · exact Clifford2_CX a
  · exact absurd (Fintype.card_le_of_embedding a) (by simp)
  · rw [emb_one a]; exact Clifford2_P2 omegaH _ omegaH_unitary omegaH_cliff
  · rw [emb_one a]; exact Clifford2_P2 S _ S_unitary S_cliff

lemma Clifford2_of_mem {U} (hU : U ∈ circuitMatrices gatesWS 2) : Clifford2 U := by
  obtain ⟨Gs, hGs, rfl⟩ := hU
  induction Gs with
  | nil => rw [List.prod_nil]; exact Clifford2_one
  | cons g Gs ih =>
    rw [List.prod_cons]
    exact Clifford2_mul (Clifford2_placed (hGs g List.mem_cons_self))
      (ih fun M hM => hGs M (List.mem_cons_of_mem _ hM))

/-! ### Two-level ωSH and ωHS are not Clifford -/

lemma phase4_normSq {c : ℂ} (hc : c ∈ phase4) : Complex.normSq c = 1 := by
  simp only [phase4, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> simp

lemma pauli1_entry {A} (hA : A ∈ pauli1) (u v : Fin 2) : A u v = 0 ∨ A u v = 1 ∨ A u v = -1 := by
  simp only [pauli1, Set.mem_insert_iff, Set.mem_singleton_iff] at hA
  rcases hA with rfl | rfl | rfl | rfl <;> fin_cases u <;> fin_cases v <;>
    simp [X, Zg, Matrix.mul_apply, Fin.sum_univ_two]

/-- Every entry of a Pauli is 0 or has modulus 1. -/
lemma Pauli2_entry {M} (hM : M ∈ Pauli2) (i j : Fin (2 ^ 2)) :
    M i j = 0 ∨ Complex.normSq (M i j) = 1 := by
  obtain ⟨c, hc, A, hA, B, hB, rfl⟩ := hM
  rw [Matrix.smul_apply, P2_mul_P2_apply, smul_eq_mul]
  rcases pauli1_entry hA (bits i 0) (bits j 0) with h | h | h <;>
    rcases pauli1_entry hB (bits i 1) (bits j 1) with h' | h' | h' <;>
    simp [h, h', phase4_normSq hc]

lemma exists_flip (u v : Fin 2 → Fin 2) (h : u ≠ v) : ∃ f : Fin 2 → Fin 2, f ≠ 0 ∧ u + f ≠ v := by
  rw [bits2_eta u, bits2_eta v] at h ⊢
  generalize u 0 = p, u 1 = q, v 0 = r, v 1 = s at h ⊢
  fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;>
    first
    | exact (h rfl).elim
    | exact ⟨![1, 0], by decide, by decide⟩
    | exact ⟨![0, 1], by decide, by decide⟩

/-- X^b. -/
noncomputable def Xp (b : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := if b = 1 then X else 1

lemma Xp_mem (b : Fin 2) : Xp b ∈ pauli1 := by
  unfold Xp; split_ifs <;> simp [pauli1]

lemma Xp_apply (b p q : Fin 2) : Xp b p q = if q = p + b then 1 else 0 := by
  fin_cases b <;> fin_cases p <;> fin_cases q <;> simp [Xp, X]

/-- A two-level matrix W_[a₀,a₁] on two qubits whose entry W₀₀ is nonzero and not of modulus 1
is not Clifford: it sends some Pauli X^f to a matrix with entry W₀₀. -/
lemma not_Clifford2_mL (W : Matrix (Fin 2) (Fin 2) ℂ) (hW0 : W 0 0 ≠ 0)
    (hW1 : Complex.normSq (W 0 0) ≠ 1) (a : Fin 2 ↪ Fin (2 ^ 2)) :
    ¬ Clifford2 (multiLevel W a) := by
  intro hU
  set u := bits (a 0) with hu
  set v := bits (a 1) with hv
  have huv : u ≠ v := fun h => absurd (a.injective (bits.injective h)) (by decide)
  obtain ⟨f, hf0, hf⟩ := exists_flip u v huv
  set c : Fin (2 ^ 2) := bits.symm (u + f) with hcdef
  have hbc : bits c = u + f := by rw [hcdef, Equiv.apply_symm_apply]
  have hc : c ∉ Set.range a := by
    rintro ⟨i, hi⟩
    have h := congrArg bits hi
    rw [hbc] at h
    fin_cases i
    · exact hf0 (by simpa [← hu] using h)
    · exact hf (by simpa [← hv] using h.symm)
  set M := P2 0 (Xp (f 0)) * P2 1 (Xp (f 1)) with hMdef
  have hM : M ∈ Pauli2 := ⟨1, by simp [phase4], _, Xp_mem _, _, Xp_mem _, (one_smul _ _).symm⟩
  have hM0 : M (a 0) c = 1 := by
    rw [hMdef, P2_mul_P2_apply, Xp_apply, Xp_apply, hbc, ← hu]; simp
  have hM1 : M (a 1) c = 0 := by
    rw [hMdef, P2_mul_P2_apply, Xp_apply, Xp_apply, hbc, ← hv]
    by_cases h0 : u 0 = v 0
    · have h1 : u 1 ≠ v 1 := fun h1 => huv (by rw [bits2_eta u, bits2_eta v, h0, h1])
      rw [ite_eq_right (show ¬ (u + f) 1 = v 1 + f 1 by simpa using h1), mul_zero]
    · rw [ite_eq_right (show ¬ (u + f) 0 = v 0 + f 0 by simpa using h0), zero_mul]
  obtain ⟨M', hM', h⟩ := hU.2 M hM
  have lhs : (multiLevel W a * M) (a 0) c = W 0 0 := by
    have e := mL_mulVec_emb W a (fun k => M k c) 0
    simp only [mulVec, dotProduct, Function.comp_apply, Fin.sum_univ_two] at e
    rw [Matrix.mul_apply, e, hM0, hM1, mul_one, mul_zero, add_zero]
  have rhs : (M' * multiLevel W a) (a 0) c = M' (a 0) c := by
    rw [Matrix.mul_apply]
    simp_rw [mL_apply_right W a _ hc]
    rw [← Matrix.mul_apply, Matrix.mul_one]
  have e := congrFun (congrFun h (a 0)) c
  rw [lhs, rhs] at e
  rcases Pauli2_entry hM' (a 0) c with h0 | h1
  · exact hW0 (e.trans h0)
  · exact hW1 (e ▸ h1)

lemma SwH_00 : (S * omegaH) 0 0 = (1 + Complex.I) / 2 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, omegaH_apply, S, σ]

lemma wHS_00 : (omegaH * S) 0 0 = (1 + Complex.I) / 2 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, omegaH_apply, S, σ]

lemma half_one_add_I : (1 + Complex.I) / 2 ≠ 0 ∧ Complex.normSq ((1 + Complex.I) / 2) ≠ 1 := by
  refine ⟨by simp [Complex.ext_iff], ?_⟩
  rw [Complex.normSq_div]; simp [Complex.normSq_apply]; norm_num

/-- Proposition A.9 (p. 22), proof, n = 2: "if we do not use ancillas, we are left with the
Clifford group generators and are unable to implement non-Clifford operators". Every
ancilla-free circuit over {X, CX, CCX, ωH, S} on two qubits is Clifford, and no 2-qubit
two-level ωSH or ωHS is, so none of them can be represented without ancillas. -/
theorem prop_A_9_two_not_without_CS :
    (∀ U ∈ circuitMatrices gatesWS 2, Clifford2 U) ∧
    ∀ a : Fin 2 ↪ Fin (2 ^ 2),
      ¬ Clifford2 (multiLevel (S * omegaH) a) ∧ ¬ Clifford2 (multiLevel (omegaH * S) a) ∧
      ¬ RepresentsClean gatesWS 2 0 (multiLevel (S * omegaH) a) ∧
      ¬ RepresentsClean gatesWS 2 0 (multiLevel (omegaH * S) a) := by
  have h1 := not_Clifford2_mL (S * omegaH) (by rw [SwH_00]; exact half_one_add_I.1)
    (by rw [SwH_00]; exact half_one_add_I.2)
  have h2 := not_Clifford2_mL (omegaH * S) (by rw [wHS_00]; exact half_one_add_I.1)
    (by rw [wHS_00]; exact half_one_add_I.2)
  refine ⟨fun U hU => Clifford2_of_mem hU, fun a => ⟨h1 a, h2 a, fun h => ?_, fun h => ?_⟩⟩
  · exact h1 a (Clifford2_of_mem (representsClean_zero_iff.1 h).2)
  · exact h2 a (Clifford2_of_mem (representsClean_zero_iff.1 h).2)


end A9Clifford

end Sol
