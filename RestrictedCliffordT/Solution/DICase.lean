import RestrictedCliffordT.Solution.DSqrt2Case

/-!
# §5.4: the D[i] case (machine-checked)

Lemmas 5.23–5.25 of the paper and the helpers their proofs need.
-/

open Matrix
open scoped Kronecker

namespace Sol

local notation "𝐢" => Complex.I

/-! ## ω (§3.1) -/

lemma omega_eq : omega = ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * 𝐢 := by
  have h : 𝐢 * Real.pi / 4 = ((Real.pi / 4 : ℝ) : ℂ) * 𝐢 := by
    push_cast
    ring
  rw [omega, h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]

/-- §3.1 (p. 4): ω = e^{iπ/4} = (1+i)/√2. -/
lemma omega_eq_paper : omega = (1 + 𝐢) / (Real.sqrt 2 : ℂ) := by
  rw [omega_eq]
  push_cast
  rw [div_eq_mul_inv (1 + 𝐢), s2_inv]
  ring

lemma omegaH_apply (a b : Fin 2) : omegaH a b = (1 + 𝐢) / 2 * σ a b := by
  rw [omegaH, Matrix.smul_apply, smul_eq_mul, H_apply, omega_eq_paper, div_mul_div_comm,
    sqrt2_mul_self]
  ring

/-! ## D[i] is a ring (Def 3.3) -/

lemma DI_of_D {a : ℂ} (ha : a ∈ D) : a ∈ DI := ⟨a, ha, 0, D_zero, by simp⟩

lemma DI_add {x y : ℂ} (hx : x ∈ DI) (hy : y ∈ DI) : x + y ∈ DI := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  obtain ⟨c, hc, d, hd, rfl⟩ := hy
  exact ⟨a + c, D_add ha hc, b + d, D_add hb hd, by ring⟩

lemma DI_neg {x : ℂ} (hx : x ∈ DI) : -x ∈ DI := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  exact ⟨-a, D_neg ha, -b, D_neg hb, by ring⟩

lemma DI_mul {x y : ℂ} (hx : x ∈ DI) (hy : y ∈ DI) : x * y ∈ DI := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  obtain ⟨c, hc, d, hd, rfl⟩ := hy
  refine ⟨a * c + -(b * d), D_add (D_mul ha hc) (D_neg (D_mul hb hd)),
    a * d + b * c, D_add (D_mul ha hd) (D_mul hb hc), ?_⟩
  linear_combination (-(b * d)) * Complex.I_mul_I

/-- D[i] as a subring of ℂ. Its carrier is the Spec definition `DI`. -/
def DIring : Subring ℂ where
  carrier := DI
  mul_mem' := DI_mul
  one_mem' := DI_of_D D_one
  add_mem' := DI_add
  zero_mem' := DI_of_D D_zero
  neg_mem' := DI_neg

/-! ## The generator set (10) in the framework -/

lemma iGate_unitary : iGate ∈ unitaryGroup (Fin 1) ℂ := by
  rw [mem_unitaryGroup_iff']
  ext i j
  fin_cases i
  fin_cases j
  simp [iGate, star_eq_conjTranspose, Matrix.mul_apply]

lemma star_omega_mul : star omega * omega = 1 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  (apply Complex.ext <;> simp [omega_eq])
  nlinarith [h2]

lemma omegaH_unitary : omegaH ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff', omegaH, star_smul, smul_mul_smul_comm, star_omega_mul,
    (mem_unitaryGroup_iff').1 H_unitary, one_smul]

lemma iGate_DI : MatIn DIring iGate := fun i j => by
  fin_cases i
  fin_cases j
  exact ⟨0, D_zero, 1, D_one, by simp [iGate]⟩

lemma omegaH_DI : MatIn DIring omegaH := fun a b => by
  have hhalf : ((σ a b : ℂ) / 2) ∈ D := ⟨σ a b, 1, by norm_num⟩
  refine ⟨(σ a b : ℂ) / 2, hhalf, (σ a b : ℂ) / 2, hhalf, ?_⟩
  rw [omegaH_apply]
  ring

lemma MatIn_DI_of_MatD {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℂ} (h : MatD M) :
    MatIn DIring M := fun i j => DI_of_D (h i j)

lemma generatorsDI_genFamily : GenFamily DIring generatorsDI :=
  ((levelSet_genFamily iGate_unitary iGate_DI).union
    (levelSet_genFamily X_unitary (MatIn_DI_of_MatD X_D))).union
    (levelSet_genFamily omegaH_unitary omegaH_DI)

/-! ## ℤ[i] and congruences (Def 3.1, §3.1) -/

/-- Def 3.1 (p. 4), third item: ℤ[i] = {x₀ + x₁i | x₀, x₁ ∈ ℤ}, as a subset of ℂ. -/
def ZI : Set ℂ := { (x₀ : ℂ) + x₁ * 𝐢 | (x₀ : ℤ) (x₁ : ℤ) }

/-- §3.1 (p. 4): s ≡ s′ (mod r) in ℤ[i] if s − s′ belongs to the ideal (r), i.e.
s − s′ = r t for some t ∈ ℤ[i]. -/
def ModZI (r a b : ℂ) : Prop := ∃ t ∈ ZI, a - b = r * t

lemma ZI_mk (x y : ℤ) : (x : ℂ) + y * 𝐢 ∈ ZI := ⟨x, y, rfl⟩

lemma coordI_eq {x y x' y' : ℤ} (h : (x : ℂ) + y * 𝐢 = x' + y' * 𝐢) : x = x' ∧ y = y' := by
  have hre : (x : ℝ) = x' := by simpa using congrArg Complex.re h
  have him : (y : ℝ) = y' := by simpa using congrArg Complex.im h
  exact ⟨by exact_mod_cast hre, by exact_mod_cast him⟩

lemma ZI_I_mul {z : ℂ} (hz : z ∈ ZI) : 𝐢 * z ∈ ZI := by
  obtain ⟨x, y, rfl⟩ := hz
  exact ⟨-y, x, by push_cast; linear_combination (-(y : ℂ)) * Complex.I_mul_I⟩

lemma ZI_I_pow_mul {z : ℂ} (hz : z ∈ ZI) (k : ℕ) : 𝐢 ^ k * z ∈ ZI := by
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    rw [pow_succ, mul_comm (𝐢 ^ k) 𝐢, mul_assoc]
    exact ZI_I_mul ih

lemma modZI_two_iff (x y x' y' : ℤ) :
    ModZI 2 ((x : ℂ) + y * 𝐢) ((x' : ℂ) + y' * 𝐢) ↔ (x - x') % 2 = 0 ∧ (y - y') % 2 = 0 := by
  constructor
  · rintro ⟨t, ⟨a, b, rfl⟩, ht⟩
    have := coordI_eq (x := x - x') (y := y - y') (x' := 2 * a) (y' := 2 * b)
      (by push_cast; linear_combination ht)
    omega
  · rintro ⟨hx, hy⟩
    refine ⟨((x - x') / 2 : ℤ) + ((y - y') / 2 : ℤ) * 𝐢, ZI_mk _ _, ?_⟩
    have ex' : (x : ℂ) - x' = 2 * (((x - x') / 2 : ℤ) : ℂ) := by
      exact_mod_cast (by omega : x - x' = 2 * ((x - x') / 2))
    have ey' : (y : ℂ) - y' = 2 * (((y - y') / 2 : ℤ) : ℂ) := by
      exact_mod_cast (by omega : y - y' = 2 * ((y - y') / 2))
    linear_combination ex' + 𝐢 * ey'

/-- An element of ℤ[i] is ≡ 0 (mod 1+i) if and only if the sum of its coordinates is even. -/
lemma modZI_one_add_I_zero_iff (x y : ℤ) :
    ModZI (1 + 𝐢) ((x : ℂ) + y * 𝐢) 0 ↔ (x + y) % 2 = 0 := by
  constructor
  · rintro ⟨t, ⟨a, b, rfl⟩, ht⟩
    have := coordI_eq (x := x) (y := y) (x' := a - b) (y' := a + b)
      (by push_cast; linear_combination ht + (b : ℂ) * Complex.I_mul_I)
    omega
  · intro h
    refine ⟨(((x + y) / 2 : ℤ) : ℂ) + (((y - x) / 2 : ℤ) : ℂ) * 𝐢, ZI_mk _ _, ?_⟩
    have ex' : (x : ℂ) = (((x + y) / 2 : ℤ) : ℂ) - (((y - x) / 2 : ℤ) : ℂ) := by
      exact_mod_cast (by omega : x = (x + y) / 2 - (y - x) / 2)
    have ey' : (y : ℂ) = (((x + y) / 2 : ℤ) : ℂ) + (((y - x) / 2 : ℤ) : ℂ) := by
      exact_mod_cast (by omega : y = (x + y) / 2 + (y - x) / 2)
    linear_combination ex' + 𝐢 * ey' - (((y - x) / 2 : ℤ) : ℂ) * Complex.I_mul_I

lemma sq_coords (x y : ℤ) :
    ((x : ℂ) + y * 𝐢) ^ 2 = ((x ^ 2 - y ^ 2 : ℤ) : ℂ) + ((2 * x * y : ℤ) : ℂ) * 𝐢 := by
  push_cast
  linear_combination ((y : ℂ) ^ 2) * Complex.I_mul_I

lemma modZI_two_one_iff (x y : ℤ) :
    ModZI 2 ((x : ℂ) + y * 𝐢) 1 ↔ (x - 1) % 2 = 0 ∧ y % 2 = 0 := by
  simpa using modZI_two_iff x y 1 0

lemma modZI_two_I_iff (x y : ℤ) :
    ModZI 2 ((x : ℂ) + y * 𝐢) 𝐢 ↔ x % 2 = 0 ∧ (y - 1) % 2 = 0 := by
  simpa using modZI_two_iff x y 0 1

/-! ## Proposition 3.6 -/

/-- Prop 3.6 (p. 5), first item: in ℤ[i]/(2), if u² ≡ 1, then u ≡ 1 or i. -/
lemma prop_3_6_a {u : ℂ} (hu : u ∈ ZI) (h : ModZI 2 (u ^ 2) 1) : ModZI 2 u 1 ∨ ModZI 2 u 𝐢 := by
  obtain ⟨x, y, rfl⟩ := hu
  rw [sq_coords, modZI_two_one_iff] at h
  rw [modZI_two_one_iff, modZI_two_I_iff]
  have hxy : (x - y) * (x + y) % 2 = 1 := by
    have : (x - y) * (x + y) = x ^ 2 - y ^ 2 := by ring
    omega
  rcases Int.emod_two_eq_zero_or_one x with hx | hx <;>
    rcases Int.emod_two_eq_zero_or_one y with hy | hy
  · exfalso
    have : (x - y) * (x + y) % 2 = 0 := by
      rw [Int.mul_emod]
      have : (x - y) % 2 = 0 := by omega
      simp [this]
    omega
  · right
    omega
  · left
    omega
  · exfalso
    have : (x - y) * (x + y) % 2 = 0 := by
      rw [Int.mul_emod]
      have : (x - y) % 2 = 0 := by omega
      simp [this]
    omega

/-- Prop 3.6 (p. 5), second item: in ℤ[i]/(2), u ≡ i if and only if iu ≡ 1. -/
lemma prop_3_6_b {u : ℂ} (hu : u ∈ ZI) : ModZI 2 u 𝐢 ↔ ModZI 2 (𝐢 * u) 1 := by
  obtain ⟨x, y, rfl⟩ := hu
  have hIu : 𝐢 * ((x : ℂ) + y * 𝐢) = ((-y : ℤ) : ℂ) + (x : ℂ) * 𝐢 := by
    push_cast
    linear_combination (y : ℂ) * Complex.I_mul_I
  rw [hIu, modZI_two_I_iff, modZI_two_one_iff]
  omega

/-! ## Lemma 5.23 -/

lemma iGate_at_mulVec {n : ℕ} (k : Fin n) (x : Fin n → ℂ) :
    multiLevel iGate (pt k) *ᵥ x = Function.update x k (𝐢 * x k) := by
  funext j
  by_cases hj : j = k
  · subst hj
    change (multiLevel iGate (pt j) *ᵥ x) ((pt j) 0) = _
    rw [mL_mulVec_emb]
    simp [iGate, mulVec, dotProduct]
  · rw [mL_mulVec_of_not_mem, Function.update_of_ne hj]
    rintro ⟨_, rfl⟩
    exact hj rfl

lemma iGate_at_pow_mulVec {n : ℕ} (k : Fin n) (e : ℕ) (x : Fin n → ℂ) :
    (multiLevel iGate (pt k) ^ e) *ᵥ x = Function.update x k (𝐢 ^ e * x k) := by
  induction e generalizing x with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, ← mulVec_mulVec, iGate_at_mulVec, ih]
    funext j
    by_cases hj : j = k
    · subst hj
      simp [pow_succ]
      ring
    · simp [Function.update_of_ne hj]

/-- After a power of i, an element u with u² ≡ 1 (mod 2) is ≡ 1 (mod 2): the first two
sentences of the proof of Lemma 5.23, using Prop 3.6. -/
lemma phase_to_one {u : ℂ} (hu : u ∈ ZI) (h : ModZI 2 (u ^ 2) 1) :
    ∃ m : ℕ, ∃ p r : ℤ, p % 2 = 1 ∧ r % 2 = 0 ∧ 𝐢 ^ m * u = p + r * 𝐢 := by
  have hone : ∀ w : ℂ, w ∈ ZI → ModZI 2 w 1 →
      ∃ p r : ℤ, p % 2 = 1 ∧ r % 2 = 0 ∧ w = p + r * 𝐢 := by
    rintro w ⟨p, r, rfl⟩ hw
    rw [modZI_two_one_iff] at hw
    exact ⟨p, r, by omega, by omega, rfl⟩
  rcases prop_3_6_a hu h with h1 | hi
  · obtain ⟨p, r, hp, hr, hw⟩ := hone u hu h1
    exact ⟨0, p, r, hp, hr, by simp [hw]⟩
  · obtain ⟨p, r, hp, hr, hw⟩ := hone (𝐢 * u) (ZI_I_mul hu) ((prop_3_6_b hu).1 hi)
    exact ⟨1, p, r, hp, hr, by simpa using hw⟩

/-- Lemma 5.23 (p. 15). -/
theorem lemma_5_23 (u₁ u₂ : ℂ) (h₁ : u₁ ∈ ZI) (h₂ : u₂ ∈ ZI) (hu₁ : ModZI 2 (u₁ ^ 2) 1)
    (hu₂ : ModZI 2 (u₂ ^ 2) 1) :
    ∃ m₁ m₂ : ℕ, ∃ u₁' u₂' : ℂ, u₁' ∈ ZI ∧ u₂' ∈ ZI ∧
      ModZI (1 + 𝐢) u₁' 0 ∧ ModZI (1 + 𝐢) u₂' 0 ∧
      (omegaH * multiLevel iGate (pt 0) ^ m₁ * multiLevel iGate (pt 1) ^ m₂) *ᵥ ![u₁, u₂] =
        ![u₁', u₂'] := by
  obtain ⟨m₁, p₁, r₁, hp₁, hr₁, hs₁⟩ := phase_to_one h₁ hu₁
  obtain ⟨m₂, p₂, r₂, hp₂, hr₂, hs₂⟩ := phase_to_one h₂ hu₂
  -- (H ⊗ …) acts on (s₁, s₂) = (i^{m₁} u₁, i^{m₂} u₂) with s₁ ≡ s₂ ≡ 1 (mod 2)
  have hA : (p₁ : ℂ) + p₂ = 2 * (((p₁ + p₂) / 2 : ℤ) : ℂ) := by
    exact_mod_cast (by omega : p₁ + p₂ = 2 * ((p₁ + p₂) / 2))
  have hB : (r₁ : ℂ) + r₂ = 2 * (((r₁ + r₂) / 2 : ℤ) : ℂ) := by
    exact_mod_cast (by omega : r₁ + r₂ = 2 * ((r₁ + r₂) / 2))
  have hA' : (p₁ : ℂ) - p₂ = 2 * (((p₁ - p₂) / 2 : ℤ) : ℂ) := by
    exact_mod_cast (by omega : p₁ - p₂ = 2 * ((p₁ - p₂) / 2))
  have hB' : (r₁ : ℂ) - r₂ = 2 * (((r₁ - r₂) / 2 : ℤ) : ℂ) := by
    exact_mod_cast (by omega : r₁ - r₂ = 2 * ((r₁ - r₂) / 2))
  set A : ℤ := (p₁ + p₂) / 2
  set B : ℤ := (r₁ + r₂) / 2
  set A' : ℤ := (p₁ - p₂) / 2
  set B' : ℤ := (r₁ - r₂) / 2
  have hmem : ∀ a b : ℤ, (1 + 𝐢) * ((a : ℂ) + b * 𝐢) ∈ ZI := fun a b =>
    ⟨a - b, a + b, by push_cast; linear_combination (-(b : ℂ)) * Complex.I_mul_I⟩
  refine ⟨m₁, m₂, (1 + 𝐢) * ((A : ℂ) + B * 𝐢), (1 + 𝐢) * ((A' : ℂ) + B' * 𝐢),
    hmem A B, hmem A' B', ⟨_, ZI_mk A B, by ring⟩, ⟨_, ZI_mk A' B', by ring⟩, ?_⟩
  have hvec : (multiLevel iGate (pt 0) ^ m₁ * multiLevel iGate (pt 1) ^ m₂) *ᵥ ![u₁, u₂] =
      ![𝐢 ^ m₁ * u₁, 𝐢 ^ m₂ * u₂] := by
    rw [← mulVec_mulVec, iGate_at_pow_mulVec, iGate_at_pow_mulVec]
    funext k
    fin_cases k <;> simp [Function.update]
  rw [mul_assoc, ← mulVec_mulVec, hvec]
  funext k
  fin_cases k <;> simp [mulVec, dotProduct, Fin.sum_univ_two, omegaH_apply, σ]
  · linear_combination ((1 + 𝐢) / 2) * hs₁ + ((1 + 𝐢) / 2) * hs₂ + ((1 + 𝐢) / 2) * hA +
      ((1 + 𝐢) / 2 * 𝐢) * hB
  · linear_combination ((1 + 𝐢) / 2) * hs₁ - ((1 + 𝐢) / 2) * hs₂ + ((1 + 𝐢) / 2) * hA' +
      ((1 + 𝐢) / 2 * 𝐢) * hB'

/-! ## (1+i)-denominator exponents (Def 3.8 with p = 1+i, R = ℤ[i]; form (11)) -/

/-- Def 3.8 (p. 6), for vectors, p = 1+i and R = ℤ[i]: `q` is a (1+i)-denominator exponent
of `v`. -/
def IsDenomExpI {n : ℕ} (v : Fin n → ℂ) (q : ℕ) : Prop := ∀ i, (1 + 𝐢) ^ q * v i ∈ ZI

/-- Def 3.8 (p. 6), for vectors: the least (1+i)-denominator exponent `lde_{(1+i)}(v)`. -/
noncomputable def ldeI {n : ℕ} (v : Fin n → ℂ) : ℕ := sInf {q | IsDenomExpI v q}

lemma one_add_I_sq : (1 + 𝐢) ^ 2 = 2 * 𝐢 := by linear_combination Complex.I_mul_I

lemma one_add_I_ne_zero : (1 + 𝐢) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

/-- §5.4: every vector over D[i] has the form u/(1+i)^q with u over ℤ[i] (form (11)), using
2^q = (1+i)^{2q}/i^q as in the paper. -/
lemma exists_denomExpI {n : ℕ} {v : Fin n → ℂ} (hv : ∀ i, v i ∈ DI) : ∃ q, IsDenomExpI v q := by
  have hv' : ∀ i, ∃ a ∈ D, ∃ b ∈ D, a + b * 𝐢 = v i := hv
  choose a ha b hb hab using hv'
  obtain ⟨qa, hqa⟩ := exists_denomExp (v := a) ha
  obtain ⟨qb, hqb⟩ := exists_denomExp (v := b) hb
  have hqa' : IsDenomExp a (qa + qb) := IsDenomExp_mono qb hqa
  have hqb' : IsDenomExp b (qa + qb) := by
    have := IsDenomExp_mono qa hqb
    rwa [add_comm] at this
  refine ⟨2 * (qa + qb), fun i => ?_⟩
  obtain ⟨za, hza⟩ := hqa' i
  obtain ⟨zb, hzb⟩ := hqb' i
  have h : (1 + 𝐢) ^ (2 * (qa + qb)) * v i = 𝐢 ^ (qa + qb) * ((za : ℂ) + zb * 𝐢) := by
    rw [← hab i, ← hza, ← hzb, pow_mul, one_add_I_sq, mul_pow]
    ring
  rw [h]
  exact ZI_I_pow_mul (ZI_mk za zb) _

lemma ldeI_spec {n : ℕ} {v : Fin n → ℂ} (hv : ∀ i, v i ∈ DI) : IsDenomExpI v (ldeI v) := by
  obtain ⟨q, hq⟩ := exists_denomExpI hv
  exact Nat.sInf_mem (s := {q | IsDenomExpI v q}) ⟨q, hq⟩

lemma ldeI_le {n : ℕ} {v : Fin n → ℂ} {q : ℕ} (h : IsDenomExpI v q) : ldeI v ≤ q :=
  Nat.sInf_le (s := {q | IsDenomExpI v q}) h

/-! ## The unit condition in coordinates -/

lemma star_mul_self_coords (x y : ℤ) :
    star ((x : ℂ) + y * 𝐢) * ((x : ℂ) + y * 𝐢) = ((x ^ 2 + y ^ 2 : ℤ) : ℂ) := by
  rw [star_add, star_mul']
  simp only [Complex.star_def, map_intCast, Complex.conj_I]
  push_cast
  linear_combination (-(y : ℂ) ^ 2) * Complex.I_mul_I

lemma star_one_add_I_pow_mul (q : ℕ) : star ((1 + 𝐢) ^ q) * (1 + 𝐢) ^ q = 2 ^ q := by
  rw [star_pow, ← mul_pow]
  congr 1
  apply Complex.ext <;> norm_num

/-- If v = u/(1+i)^q is a unit vector with uⱼ = xⱼ + yⱼi, then Σ (xⱼ² + yⱼ²) = 2^q, since
(1+i)†(1+i) = 2. -/
lemma sumsq_I {n : ℕ} {v : Fin n → ℂ} (hunit : star v ⬝ᵥ v = 1) {q : ℕ} {x y : Fin n → ℤ}
    (hxy : ∀ i, (x i : ℂ) + y i * 𝐢 = (1 + 𝐢) ^ q * v i) :
    ∑ i, (x i ^ 2 + y i ^ 2) = 2 ^ q := by
  have h1 : ∑ i, star (v i) * v i = 1 := by
    rw [← hunit]
    simp only [dotProduct, Pi.star_apply]
  have h : ((∑ i, (x i ^ 2 + y i ^ 2) : ℤ) : ℂ) = ((2 ^ q : ℤ) : ℂ) := by
    rw [Int.cast_sum]
    calc ∑ i, ((x i ^ 2 + y i ^ 2 : ℤ) : ℂ)
        = ∑ i, star ((x i : ℂ) + y i * 𝐢) * ((x i : ℂ) + y i * 𝐢) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [star_mul_self_coords]
      _ = ∑ i, (star ((1 + 𝐢) ^ q) * (1 + 𝐢) ^ q) * (star (v i) * v i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hxy i, star_mul']
          ring
      _ = ((2 ^ q : ℤ) : ℂ) := by
          rw [star_one_add_I_pow_mul, ← Finset.mul_sum, h1, mul_one]
          push_cast
          rfl
  exact_mod_cast h

/-- An element x + yi with x + y odd has (x + yi)² ≡ 1 (mod 2). -/
lemma sq_mod_two_of_odd {x y : ℤ} (h : Odd (x + y)) :
    ModZI 2 (((x : ℂ) + y * 𝐢) ^ 2) 1 := by
  rw [sq_coords, modZI_two_one_iff]
  have hxy := Int.odd_iff.1 h
  have hodd : Odd ((x - y) * (x + y)) :=
    Int.odd_mul.2 ⟨Int.odd_iff.2 (by omega), h⟩
  have h1 := Int.odd_iff.1 hodd
  have e : (x - y) * (x + y) = x ^ 2 - y ^ 2 := by ring
  rw [e] at h1
  constructor
  · omega
  · have e2 : 2 * x * y = 2 * (x * y) := by ring
    rw [e2, Int.mul_emod_right]

/-! ## Grouping the entries with u² ≡ 1 (mod 2) in pairs (proof of Lemma 5.24) -/

/-- "We can therefore group these entries in sets of size 2 and apply Lemma 5.23 to each such
set", by induction on the number of entries with u² ≡ 1 (mod 2), i.e. with x + y odd. -/
lemma pair_reduce_I {n : ℕ} (k : ℕ) : ∀ x y : Fin n → ℤ,
    (Finset.univ.filter (fun i => Odd (x i + y i))).card = 2 * k →
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ), (∀ G ∈ Gs, G ∈ generatorsDI n) ∧
      ∃ x' y' : Fin n → ℤ, (∀ i, Even (x' i + y' i)) ∧
        Gs.prod *ᵥ (fun i => (x i : ℂ) + y i * 𝐢) = fun i => (x' i : ℂ) + y' i * 𝐢 := by
  induction k with
  | zero =>
    intro x y hx
    refine ⟨[], by simp, x, y, fun i => ?_, by simp⟩
    by_contra hne
    have hi : i ∈ Finset.univ.filter (fun i => Odd (x i + y i)) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Int.not_even_iff_odd.1 hne⟩
    rw [Finset.card_eq_zero.1
      (show (Finset.univ.filter (fun i => Odd (x i + y i))).card = 0 by omega)] at hi
    simp at hi
  | succ k ih =>
    intro x y hx
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega :
      1 < (Finset.univ.filter (fun i => Odd (x i + y i))).card)
    have hoa : Odd (x a + y a) := (Finset.mem_filter.1 ha).2
    have hob : Odd (x b + y b) := (Finset.mem_filter.1 hb).2
    obtain ⟨m₁, m₂, ua, ub, hua, hub, hua0, hub0, hgad⟩ :=
      lemma_5_23 _ _ (ZI_mk (x a) (y a)) (ZI_mk (x b) (y b))
        (sq_mod_two_of_odd hoa) (sq_mod_two_of_odd hob)
    obtain ⟨xa, ya, rfl⟩ := hua
    obtain ⟨xb, yb, rfl⟩ := hub
    have hxa0 : (xa + ya) % 2 = 0 := (modZI_one_add_I_zero_iff _ _).1 hua0
    have hxb0 : (xb + yb) % 2 = 0 := (modZI_one_add_I_zero_iff _ _).1 hub0
    -- the lemma's 2 × 2 gadget, lifted to the indices a, b, as a list of generators
    set L : List (Matrix (Fin n) (Fin n) ℂ) := [multiLevel omegaH (pair a b hab)] ++
      List.replicate m₁ (multiLevel iGate (pt a)) ++ List.replicate m₂ (multiLevel iGate (pt b))
      with hLdef
    have hL : L.prod = multiLevel (omegaH * multiLevel iGate (pt 0) ^ m₁ *
        multiLevel iGate (pt 1) ^ m₂) (pair a b hab) := by
      have h0 : (pt (0 : Fin 2)).trans (pair a b hab) = pt a := Function.Embedding.ext fun _ => rfl
      have h1 : (pt (1 : Fin 2)).trans (pair a b hab) = pt b := Function.Embedding.ext fun _ => rfl
      rw [← mL_mul, ← mL_mul, mL_pow, mL_pow, mL_comp, mL_comp, h0, h1, hLdef]
      simp [List.prod_append, List.prod_replicate, mul_assoc]
    have hLgen : ∀ G ∈ L, G ∈ generatorsDI n := by
      intro G hG
      simp only [hLdef, List.mem_append, List.mem_singleton] at hG
      rcases hG with ((rfl | h) | h)
      · exact Or.inr ⟨pair a b hab, rfl⟩
      · rw [List.eq_of_mem_replicate h]
        exact Or.inl (Or.inl ⟨pt a, rfl⟩)
      · rw [List.eq_of_mem_replicate h]
        exact Or.inl (Or.inl ⟨pt b, rfl⟩)
    set x₁ : Fin n → ℤ := Function.update (Function.update x a xa) b xb with hx₁
    set y₁ : Fin n → ℤ := Function.update (Function.update y a ya) b yb with hy₁
    have hstep : L.prod *ᵥ (fun i => (x i : ℂ) + y i * 𝐢) = fun i => (x₁ i : ℂ) + y₁ i * 𝐢 := by
      rw [hL]
      funext i
      by_cases hib : i = b
      · subst hib
        rw [mL_pair_snd, hgad]
        simp [hx₁, hy₁]
      · by_cases hia : i = a
        · subst hia
          rw [mL_pair_fst, hgad]
          simp [hx₁, hy₁, hab]
        · rw [mL_pair_other _ _ _ _ _ hia hib]
          simp [hx₁, hy₁, hia, hib]
    have hodd₁ : Finset.univ.filter (fun i => Odd (x₁ i + y₁ i)) =
        ((Finset.univ.filter (fun i => Odd (x i + y i))).erase a).erase b := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hib : i = b
      · subst hib
        simp [hx₁, hy₁, Int.odd_iff, hxb0]
      · by_cases hia : i = a
        · subst hia
          simp [hx₁, hy₁, Int.odd_iff, hxa0, hab]
        · simp [hx₁, hy₁, hia, hib]
    have hbmem : b ∈ (Finset.univ.filter (fun i => Odd (x i + y i))).erase a := by
      simp [hob, Ne.symm hab]
    have hcard₁ : (Finset.univ.filter (fun i => Odd (x₁ i + y₁ i))).card = 2 * k := by
      rw [hodd₁, Finset.card_erase_of_mem hbmem, Finset.card_erase_of_mem ha, hx]
      omega
    obtain ⟨Gs, hGs, x', y', hx', hfin⟩ := ih x₁ y₁ hcard₁
    refine ⟨Gs ++ L, ?_, x', y', hx', ?_⟩
    · intro G hG
      rcases List.mem_append.1 hG with h | h
      · exact hGs G h
      · exact hLgen G h
    · rw [List.prod_append, ← mulVec_mulVec, hstep, hfin]

/-! ## Lemma 5.24 -/

/-- Lemma 5.24 (p. 15). -/
theorem lemma_5_24 {n : ℕ} (v : Fin n → ℂ) (hD : ∀ i, v i ∈ DI)
    (hunit : star v ⬝ᵥ v = 1) (hlde : 0 < ldeI v) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ), (∀ G ∈ Gs, G ∈ generatorsDI n) ∧
      ∃ v' : Fin n → ℂ, Gs.prod *ᵥ v = v' ∧ ldeI v' < ldeI v := by
  have hspec : ∀ i, ∃ a b : ℤ, (a : ℂ) + b * 𝐢 = (1 + 𝐢) ^ ldeI v * v i := ldeI_spec hD
  choose x y hxy using hspec
  have hsum := sumsq_I hunit hxy
  obtain ⟨q, hq⟩ : ∃ q, ldeI v = q + 1 := ⟨ldeI v - 1, by omega⟩
  -- the number of entries with uⱼ² ≡ 1 (mod 2), i.e. xⱼ + yⱼ odd, is even
  have hodd : Even (Finset.univ.filter (fun i => Odd (x i + y i))).card := by
    have hfil : Finset.univ.filter (fun i => Odd (x i ^ 2 + y i ^ 2)) =
        Finset.univ.filter (fun i => Odd (x i + y i)) := by
      ext i
      simp [Int.odd_add, pow_two, Int.odd_mul, Int.even_mul]
    have h := sum_emod_two (fun i => x i ^ 2 + y i ^ 2)
    rw [hfil] at h
    rw [hq, pow_succ] at hsum
    apply Nat.even_iff.2
    omega
  obtain ⟨k, hk⟩ : ∃ k, (Finset.univ.filter (fun i => Odd (x i + y i))).card = 2 * k := by
    obtain ⟨m, hm⟩ := hodd
    exact ⟨m, by omega⟩
  obtain ⟨Gs, hGs, x', y', hx', hfin⟩ := pair_reduce_I k x y hk
  refine ⟨Gs, hGs, Gs.prod *ᵥ v, rfl, ?_⟩
  have hU : ((1 + 𝐢) ^ ldeI v) • v = fun i => (x i : ℂ) + y i * 𝐢 := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (hxy i).symm
  have hW : ((1 + 𝐢) ^ ldeI v) • (Gs.prod *ᵥ v) = fun i => (x' i : ℂ) + y' i * 𝐢 := by
    rw [← mulVec_smul, hU, hfin]
  have hden : IsDenomExpI (Gs.prod *ᵥ v) q := fun i => by
    have h := congrFun hW i
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [hq, pow_succ] at h
    obtain ⟨t, ht, heq⟩ :=
      (modZI_one_add_I_zero_iff (x' i) (y' i)).2 (Int.even_iff.1 (hx' i))
    have : (1 + 𝐢) ^ q * (Gs.prod *ᵥ v) i = t := by
      apply mul_left_cancel₀ one_add_I_ne_zero
      linear_combination h + heq
    rw [this]
    exact ht
  have := ldeI_le hden
  omega

/-! ## Lemma 5.25 -/

/-- Reduction of e_{j′} to e_j with X_[j,j′]. -/
lemma basis_swap {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)}
    (hX : ∀ (a b : Fin n) (h : a ≠ b), multiLevel X (pair a b h) ∈ G) (j j' : Fin n) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ), (∀ g ∈ Gs, g ∈ G) ∧
      Gs.prod *ᵥ Pi.single j' (1 : ℂ) = Pi.single j 1 := by
  by_cases hjj : j' = j
  · subst hjj
    refine ⟨[], by simp, ?_⟩
    rw [List.prod_nil, one_mulVec]
  · refine ⟨[multiLevel X (pair j j' (Ne.symm hjj))], ?_, ?_⟩
    · intro g hg
      rw [List.mem_singleton.1 hg]
      exact hX _ _ _
    · rw [List.prod_singleton]
      funext i
      by_cases hi : i = j
      · subst hi
        rw [X_pair_fst]
        simp
      · by_cases hi' : i = j'
        · subst hi'
          rw [X_pair_snd]
          simp [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne (Ne.symm hjj)]
        · rw [X_pair_other _ _ _ _ hi hi']
          simp [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi']

/-- The base case of Lemma 5.25: i^m e_{j′} is reduced to e_j with the generators i_[a]
and X_[a,b]. -/
lemma phase_basis_reduce {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)}
    (hi : ∀ a : Fin n, multiLevel iGate (pt a) ∈ G)
    (hX : ∀ (a b : Fin n) (h : a ≠ b), multiLevel X (pair a b h) ∈ G) (j j' : Fin n) (m : ℕ) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ), (∀ g ∈ Gs, g ∈ G) ∧
      Gs.prod *ᵥ Pi.single j' (𝐢 ^ m) = Pi.single j 1 := by
  obtain ⟨Gs, hGs, hsw⟩ := basis_swap hX j j'
  refine ⟨Gs ++ List.replicate (3 * m) (multiLevel iGate (pt j')), ?_, ?_⟩
  · intro g hg
    rcases List.mem_append.1 hg with h | h
    · exact hGs g h
    · rw [List.eq_of_mem_replicate h]
      exact hi j'
  · rw [List.prod_append, List.prod_replicate, ← mulVec_mulVec, iGate_at_pow_mulVec]
    have h1 : 𝐢 ^ (3 * m) * (Pi.single j' (𝐢 ^ m) : Fin n → ℂ) j' = 1 := by
      rw [Pi.single_eq_same, ← pow_add, show 3 * m + m = 4 * m by ring, pow_mul,
        Complex.I_pow_four, one_pow]
    rw [h1, Pi.single, Function.update_idem]
    exact hsw

/-- Lemma 5.25 (p. 15). -/
theorem lemma_5_25 {n : ℕ} (j : Fin n) (v : Fin n → ℂ) (hD : ∀ i, v i ∈ DI)
    (hunit : star v ⬝ᵥ v = 1) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ), (∀ G ∈ Gs, G ∈ generatorsDI n) ∧
      Gs.prod *ᵥ v = Pi.single j 1 := by
  suffices H : ∀ q, ∀ v : Fin n → ℂ, (∀ i, v i ∈ DI) → star v ⬝ᵥ v = 1 → ldeI v = q →
      ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ), (∀ G ∈ Gs, G ∈ generatorsDI n) ∧
        Gs.prod *ᵥ v = Pi.single j 1 from H _ v hD hunit rfl
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro v hD hunit hq
    rcases Nat.eq_zero_or_pos q with h0 | hpos
    · -- lde_{(1+i)}(v) = 0: v is a unit vector in ℤ[i]ⁿ, hence v = iᵐ e_{j'}
      have hspec : ∀ i, ∃ a b : ℤ, (a : ℂ) + b * 𝐢 = (1 + 𝐢) ^ ldeI v * v i := ldeI_spec hD
      choose x y hxy using hspec
      have hsum := sumsq_I hunit hxy
      rw [hq, h0, pow_zero] at hsum
      have hv : ∀ i, v i = (x i : ℂ) + y i * 𝐢 := fun i => by
        rw [hxy i, hq, h0, pow_zero, one_mul]
      obtain ⟨j', hj'⟩ : ∃ j', x j' ^ 2 + y j' ^ 2 ≠ 0 := by
        by_contra hcon
        simp only [not_exists, not_not] at hcon
        simp [hcon] at hsum
      have hsplit := Finset.add_sum_erase Finset.univ (fun i => x i ^ 2 + y i ^ 2)
        (Finset.mem_univ j')
      have hnn : 0 ≤ ∑ i ∈ Finset.univ.erase j', (x i ^ 2 + y i ^ 2) :=
        Finset.sum_nonneg (fun i _ => by positivity)
      have hpos' : 1 ≤ x j' ^ 2 + y j' ^ 2 := by
        have : 0 ≤ x j' ^ 2 + y j' ^ 2 := by positivity
        omega
      have hrest : ∑ i ∈ Finset.univ.erase j', (x i ^ 2 + y i ^ 2) = 0 := by
        omega
      have hzero : ∀ i, i ≠ j' → x i = 0 ∧ y i = 0 := fun i hi => by
        have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 hrest i
          (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩)
        constructor <;> nlinarith [sq_nonneg (x i), sq_nonneg (y i)]
      have hone : x j' ^ 2 + y j' ^ 2 = 1 := by
        omega
      obtain ⟨m, hm⟩ : ∃ m : ℕ, (x j' : ℂ) + y j' * 𝐢 = 𝐢 ^ m := by
        have hx1 : -1 ≤ x j' ∧ x j' ≤ 1 := by constructor <;> nlinarith [sq_nonneg (y j')]
        have hy1 : -1 ≤ y j' ∧ y j' ≤ 1 := by constructor <;> nlinarith [sq_nonneg (x j')]
        generalize x j' = p at hx1 hone ⊢
        generalize y j' = r at hy1 hone ⊢
        obtain ⟨hp1, hp2⟩ := hx1
        obtain ⟨hr1, hr2⟩ := hy1
        interval_cases p <;> interval_cases r <;> simp at hone <;>
          first
          | (refine ⟨0, ?_⟩; simp; done)
          | (refine ⟨1, ?_⟩; simp; done)
          | (refine ⟨2, ?_⟩; simp; done)
          | (refine ⟨3, ?_⟩; simp [pow_succ])
      have hvs : v = Pi.single j' (𝐢 ^ m) := by
        funext i
        rw [hv i]
        by_cases hi : i = j'
        · subst hi
          rw [hm, Pi.single_eq_same]
        · obtain ⟨hx0, hy0⟩ := hzero i hi
          rw [hx0, hy0, Pi.single_eq_of_ne hi]
          simp
      rw [hvs]
      exact phase_basis_reduce (fun a => Or.inl (Or.inl ⟨pt a, rfl⟩))
        (fun a b h => Or.inl (Or.inr ⟨pair a b h, rfl⟩)) j j' m
    · obtain ⟨Gs, hGs, v', hv', hlt⟩ := lemma_5_24 v hD hunit (hq ▸ hpos)
      have hD' : ∀ i, v' i ∈ DI := by
        rw [← hv']
        exact mulVec_in (R := DIring)
          (MatIn_list_prod _ fun g hg => generatorsDI_genFamily.entries (hGs g hg)) hD
      have hunit' : star v' ⬝ᵥ v' = 1 := by
        rw [← hv', unit_preserved
          (list_prod_mem fun g hg => generatorsDI_genFamily.unitary (hGs g hg)), hunit]
      obtain ⟨Gs', hGs', hfin⟩ := ih (ldeI v') (by omega) v' hD' hunit' rfl
      refine ⟨Gs' ++ Gs, ?_, ?_⟩
      · intro G hG
        rcases List.mem_append.1 hG with h | h
        · exact hGs' G h
        · exact hGs G h
      · rw [List.prod_append, ← mulVec_mulVec, hv', hfin]

/-- Lemma 5.25 with j the first index is the column lemma for the generator set (10). -/
lemma generatorsDI_column : ColumnLemma DIring generatorsDI :=
  fun _ v hv hunit => lemma_5_25 0 v hv hunit

end Sol
