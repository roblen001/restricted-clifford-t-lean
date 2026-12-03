import RestrictedCliffordT.Solution.DSqrt2Case

/-!
# §5.3: the D[i√2] case (machine-checked)

Lemmas 5.17–5.19 of the paper and the helpers their proofs need.
-/

open Matrix
open scoped Kronecker

namespace Sol

/-- √2 as a complex number, the same term as in the Spec definitions. -/
local notation "s2" => ((Real.sqrt 2 : ℝ) : ℂ)

/-- i√2 as a complex number, the same term as in the Spec definitions of D[i√2] and F. -/
local notation "r2" => (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ))

lemma r2_mul_self : r2 * r2 = -2 := by
  linear_combination (s2 * s2) * Complex.I_mul_I + (-1 : ℂ) * s2_mul_self

lemma r2_ne_zero : r2 ≠ 0 := mul_ne_zero Complex.I_ne_zero sqrt2_ne_zero

lemma star_r2 : star r2 = -r2 := by
  simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  ring

/-! ## D[i√2] is a ring (Def 3.3) -/

lemma DISqrt2_of_D {a : ℂ} (ha : a ∈ D) : a ∈ DISqrt2 := ⟨a, ha, 0, D_zero, by simp⟩

lemma DISqrt2_add {x y : ℂ} (hx : x ∈ DISqrt2) (hy : y ∈ DISqrt2) : x + y ∈ DISqrt2 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  obtain ⟨c, hc, d, hd, rfl⟩ := hy
  exact ⟨a + c, D_add ha hc, b + d, D_add hb hd, by ring⟩

lemma DISqrt2_neg {x : ℂ} (hx : x ∈ DISqrt2) : -x ∈ DISqrt2 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  exact ⟨-a, D_neg ha, -b, D_neg hb, by ring⟩

lemma DISqrt2_mul {x y : ℂ} (hx : x ∈ DISqrt2) (hy : y ∈ DISqrt2) : x * y ∈ DISqrt2 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  obtain ⟨c, hc, d, hd, rfl⟩ := hy
  refine ⟨a * c + -(2 * (b * d)), D_add (D_mul ha hc) (D_neg (D_mul two_mem_D (D_mul hb hd))),
    a * d + b * c, D_add (D_mul ha hd) (D_mul hb hc), ?_⟩
  linear_combination (-(b * d)) * r2_mul_self

/-- D[i√2] as a subring of ℂ. Its carrier is the Spec definition `DISqrt2`. -/
def DISqrt2ring : Subring ℂ where
  carrier := DISqrt2
  mul_mem' := DISqrt2_mul
  one_mem' := DISqrt2_of_D D_one
  add_mem' := DISqrt2_add
  zero_mem' := DISqrt2_of_D D_zero
  neg_mem' := DISqrt2_neg

/-! ## The generator set (9) in the framework -/

lemma F_unitary : F ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [F, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;>
    first
    | ring1
    | linear_combination (-(s2 * s2) / 4) * Complex.I_mul_I + (1 / 4 : ℂ) * s2_mul_self

lemma F_DISqrt2 : MatIn DISqrt2ring F := fun a b => by
  have h1 : (1 / 2 : ℂ) ∈ D := ⟨1, 1, by norm_num⟩
  have hm : (-1 / 2 : ℂ) ∈ D := ⟨-1, 1, by norm_num⟩
  fin_cases a <;> fin_cases b
  · exact ⟨1 / 2, h1, 1 / 2, h1, by simp [F]; ring⟩
  · exact ⟨1 / 2, h1, 0, D_zero, by simp [F]⟩
  · exact ⟨1 / 2, h1, 0, D_zero, by simp [F]⟩
  · exact ⟨-1 / 2, hm, 1 / 2, h1, by simp [F]; ring⟩

lemma MatIn_DISqrt2_of_MatD {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℂ} (h : MatD M) :
    MatIn DISqrt2ring M := fun i j => DISqrt2_of_D (h i j)

lemma generatorsDISqrt2_genFamily : GenFamily DISqrt2ring generatorsDISqrt2 :=
  ((levelSet_genFamily negOne_unitary (MatIn_DISqrt2_of_MatD negOne_D)).union
    (levelSet_genFamily X_unitary (MatIn_DISqrt2_of_MatD X_D))).union
    (levelSet_genFamily F_unitary F_DISqrt2)

/-! ## ℤ[i√2] and congruences (Def 3.1, §3.1) -/

/-- Def 3.1 (p. 4), second item: ℤ[i√2] = {x₀ + x₁i√2 | x₀, x₁ ∈ ℤ}, as a subset of ℂ. -/
def ZISqrt2 : Set ℂ := { (x₀ : ℂ) + x₁ * r2 | (x₀ : ℤ) (x₁ : ℤ) }

/-- §3.1 (p. 4): s ≡ s′ (mod r) in ℤ[i√2] if s − s′ belongs to the ideal (r), i.e.
s − s′ = r t for some t ∈ ℤ[i√2]. -/
def ModZIS2 (r a b : ℂ) : Prop := ∃ t ∈ ZISqrt2, a - b = r * t

lemma ZISqrt2_mk (x y : ℤ) : (x : ℂ) + y * r2 ∈ ZISqrt2 := ⟨x, y, rfl⟩

lemma ZISqrt2_r2_mul {z : ℂ} (hz : z ∈ ZISqrt2) : r2 * z ∈ ZISqrt2 := by
  obtain ⟨x, y, rfl⟩ := hz
  exact ⟨-2 * y, x, by push_cast; linear_combination (-(y : ℂ)) * r2_mul_self⟩

lemma ZISqrt2_neg_one_pow_mul {z : ℂ} (hz : z ∈ ZISqrt2) (m : ℕ) : (-1) ^ m * z ∈ ZISqrt2 := by
  obtain ⟨x, y, rfl⟩ := hz
  exact ⟨(-1) ^ m * x, (-1) ^ m * y, by push_cast; ring⟩

lemma re_coordIS2 (x y : ℤ) : ((x : ℂ) + y * r2).re = x := by simp

lemma im_coordIS2 (x y : ℤ) : ((x : ℂ) + y * r2).im = y * Real.sqrt 2 := by simp

lemma coordIS2_eq {x y x' y' : ℤ} (h : (x : ℂ) + y * r2 = x' + y' * r2) :
    x = x' ∧ y = y' := by
  have hre : (x : ℝ) = x' := by rw [← re_coordIS2 x y, h, re_coordIS2]
  have him : (y : ℝ) * Real.sqrt 2 = y' * Real.sqrt 2 := by
    rw [← im_coordIS2 x y, h, im_coordIS2]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  exact ⟨by exact_mod_cast hre, by exact_mod_cast mul_right_cancel₀ hs him⟩

lemma modZIS2_two_iff (x y x' y' : ℤ) :
    ModZIS2 2 ((x : ℂ) + y * r2) ((x' : ℂ) + y' * r2) ↔
      (x - x') % 2 = 0 ∧ (y - y') % 2 = 0 := by
  constructor
  · rintro ⟨t, ⟨a, b, rfl⟩, ht⟩
    have := coordIS2_eq (x := x - x') (y := y - y') (x' := 2 * a) (y' := 2 * b)
      (by push_cast; linear_combination ht)
    omega
  · rintro ⟨hx, hy⟩
    refine ⟨((x - x') / 2 : ℤ) + ((y - y') / 2 : ℤ) * r2, ZISqrt2_mk _ _, ?_⟩
    have ex' : (x : ℂ) - x' = 2 * (((x - x') / 2 : ℤ) : ℂ) := by
      exact_mod_cast (by omega : x - x' = 2 * ((x - x') / 2))
    have ey' : (y : ℂ) - y' = 2 * (((y - y') / 2 : ℤ) : ℂ) := by
      exact_mod_cast (by omega : y - y' = 2 * ((y - y') / 2))
    linear_combination ex' + r2 * ey'

/-- Congruence modulo 2i√2 in coordinates: 2i√2 (a + b i√2) = −4b + 2a i√2. -/
lemma modZIS2_two_r2_iff (x y x' y' : ℤ) :
    ModZIS2 (2 * r2) ((x : ℂ) + y * r2) ((x' : ℂ) + y' * r2) ↔
      (x - x') % 4 = 0 ∧ (y - y') % 2 = 0 := by
  constructor
  · rintro ⟨t, ⟨a, b, rfl⟩, ht⟩
    have := coordIS2_eq (x := x - x') (y := y - y') (x' := -4 * b) (y' := 2 * a)
      (by push_cast; linear_combination ht + (2 * (b : ℂ)) * r2_mul_self)
    omega
  · rintro ⟨hx, hy⟩
    refine ⟨((y - y') / 2 : ℤ) + ((-((x - x') / 4)) : ℤ) * r2, ZISqrt2_mk _ _, ?_⟩
    have ex' : (x : ℂ) - x' = -4 * (((-((x - x') / 4)) : ℤ) : ℂ) := by
      exact_mod_cast (by omega : x - x' = -4 * (-((x - x') / 4)))
    have ey' : (y : ℂ) - y' = 2 * (((y - y') / 2 : ℤ) : ℂ) := by
      exact_mod_cast (by omega : y - y' = 2 * ((y - y') / 2))
    linear_combination ex' + r2 * ey' + (-2 * (((-((x - x') / 4)) : ℤ) : ℂ)) * r2_mul_self

/-- An element of ℤ[i√2] is ≡ 0 (mod i√2) if and only if its first coordinate is even. -/
lemma modZIS2_r2_zero_iff (x y : ℤ) : ModZIS2 r2 ((x : ℂ) + y * r2) 0 ↔ x % 2 = 0 := by
  constructor
  · rintro ⟨t, ⟨a, b, rfl⟩, ht⟩
    have := coordIS2_eq (x := x) (y := y) (x' := -2 * b) (y' := a)
      (by push_cast; linear_combination ht + (b : ℂ) * r2_mul_self)
    omega
  · intro h
    refine ⟨(y : ℂ) + ((-(x / 2)) : ℤ) * r2, ZISqrt2_mk _ _, ?_⟩
    have ex' : (x : ℂ) = -2 * (((-(x / 2)) : ℤ) : ℂ) := by
      exact_mod_cast (by omega : x = -2 * (-(x / 2)))
    linear_combination ex' + (-(((-(x / 2)) : ℤ) : ℂ)) * r2_mul_self

lemma modZIS2_two_int_zero (N : ℤ) : ModZIS2 2 (N : ℂ) 0 ↔ N % 2 = 0 := by
  simpa using modZIS2_two_iff N 0 0 0

lemma modZIS2_two_int_one (N : ℤ) : ModZIS2 2 (N : ℂ) 1 ↔ (N - 1) % 2 = 0 := by
  simpa using modZIS2_two_iff N 0 1 0

lemma mod2r_one_iff (x y : ℤ) :
    ModZIS2 (2 * r2) ((x : ℂ) + y * r2) 1 ↔ (x - 1) % 4 = 0 ∧ y % 2 = 0 := by
  simpa using modZIS2_two_r2_iff x y 1 0

lemma mod2r_three_iff (x y : ℤ) :
    ModZIS2 (2 * r2) ((x : ℂ) + y * r2) 3 ↔ (x - 3) % 4 = 0 ∧ y % 2 = 0 := by
  simpa using modZIS2_two_r2_iff x y 3 0

lemma mod2r_one_r2_iff (x y : ℤ) :
    ModZIS2 (2 * r2) ((x : ℂ) + y * r2) (1 + r2) ↔ (x - 1) % 4 = 0 ∧ (y - 1) % 2 = 0 := by
  simpa using modZIS2_two_r2_iff x y 1 1

lemma mod2r_three_r2_iff (x y : ℤ) :
    ModZIS2 (2 * r2) ((x : ℂ) + y * r2) (3 + r2) ↔ (x - 3) % 4 = 0 ∧ (y - 1) % 2 = 0 := by
  simpa using modZIS2_two_r2_iff x y 3 1

/-- u†u for u = x + y i√2 is x² + 2y². -/
lemma star_mul_self_coordsIS2 (x y : ℤ) :
    star ((x : ℂ) + y * r2) * ((x : ℂ) + y * r2) = ((x ^ 2 + 2 * y ^ 2 : ℤ) : ℂ) := by
  rw [star_add, star_mul', star_r2]
  simp only [Complex.star_def, map_intCast]
  push_cast
  linear_combination (-(y : ℂ) ^ 2) * r2_mul_self

lemma isq_emod_two (x : ℤ) : x ^ 2 % 2 = x % 2 := by
  rcases Int.emod_two_eq_zero_or_one x with h | h <;> simp [pow_two, Int.mul_emod, h]

/-! ## Proposition 3.5 -/

/-- Prop 3.5 (p. 5), first item: in ℤ[i√2]/(2), u†u ≡ 0 or 1. -/
lemma prop_3_5_a {u : ℂ} (hu : u ∈ ZISqrt2) :
    ModZIS2 2 (star u * u) 0 ∨ ModZIS2 2 (star u * u) 1 := by
  obtain ⟨x, y, rfl⟩ := hu
  rw [star_mul_self_coordsIS2, modZIS2_two_int_zero, modZIS2_two_int_one]
  omega

/-- Prop 3.5 (p. 5), second item: if u†u ≡ 1 in ℤ[i√2]/(2), then u ≡ 1, 3, 1+i√2 or 3+i√2
in ℤ[i√2]/(2i√2). -/
lemma prop_3_5_b {u : ℂ} (hu : u ∈ ZISqrt2) (h : ModZIS2 2 (star u * u) 1) :
    ModZIS2 (2 * r2) u 1 ∨ ModZIS2 (2 * r2) u 3 ∨ ModZIS2 (2 * r2) u (1 + r2) ∨
      ModZIS2 (2 * r2) u (3 + r2) := by
  obtain ⟨x, y, rfl⟩ := hu
  rw [star_mul_self_coordsIS2, modZIS2_two_int_one] at h
  rw [mod2r_one_iff, mod2r_three_iff, mod2r_one_r2_iff, mod2r_three_r2_iff]
  have hx := isq_emod_two x
  omega

/-- Prop 3.5 (p. 5), third item: in ℤ[i√2]/(2i√2), u ≡ 3 if and only if −u ≡ 1, and
u ≡ 3+i√2 if and only if −u ≡ 1+i√2. -/
lemma prop_3_5_c {u : ℂ} (hu : u ∈ ZISqrt2) :
    (ModZIS2 (2 * r2) u 3 ↔ ModZIS2 (2 * r2) (-u) 1) ∧
      (ModZIS2 (2 * r2) u (3 + r2) ↔ ModZIS2 (2 * r2) (-u) (1 + r2)) := by
  obtain ⟨x, y, rfl⟩ := hu
  have hneg : -((x : ℂ) + y * r2) = ((-x : ℤ) : ℂ) + ((-y : ℤ) : ℂ) * r2 := by
    push_cast
    ring
  rw [hneg, mod2r_three_iff, mod2r_one_iff, mod2r_three_r2_iff, mod2r_one_r2_iff]
  omega

/-! ## Lemma 5.17 -/

/-- §4 (p. 7): "We note that F² = iH". -/
lemma F_sq : F ^ 2 = Complex.I • H := by
  have hinv : s2 * s2⁻¹ = 1 := mul_inv_cancel₀ sqrt2_ne_zero
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [F, H, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (s2 ^ 2 / 4) * Complex.I_mul_I +
      (-1 / 4 + 1 / 2 * Complex.I * s2⁻¹) * s2_mul_self + (-(1 / 2) * Complex.I * s2) * hinv
  · linear_combination (1 / 2 * Complex.I * s2⁻¹) * s2_mul_self +
      (-(1 / 2) * Complex.I * s2) * hinv
  · linear_combination (1 / 2 * Complex.I * s2⁻¹) * s2_mul_self +
      (-(1 / 2) * Complex.I * s2) * hinv
  · linear_combination (s2 ^ 2 / 4) * Complex.I_mul_I +
      (-1 / 4 - 1 / 2 * Complex.I * s2⁻¹) * s2_mul_self + (1 / 2 * Complex.I * s2) * hinv

/-- iH(v₁, v₂) = (i/√2)(v₁ + v₂, v₁ − v₂), with i/√2 = i√2/2. -/
lemma iH_mulVec (v₁ v₂ : ℂ) :
    (Complex.I • H) *ᵥ ![v₁, v₂] = ![r2 / 2 * (v₁ + v₂), r2 / 2 * (v₁ - v₂)] := by
  have hinv : s2 * s2⁻¹ = 1 := mul_inv_cancel₀ sqrt2_ne_zero
  funext k
  fin_cases k <;> simp [H, mulVec, dotProduct, Fin.sum_univ_two]
  · linear_combination (-(Complex.I * (v₁ + v₂)) * s2⁻¹ / 2) * s2_mul_self +
      (Complex.I * (v₁ + v₂) * s2 / 2) * hinv
  · linear_combination (-(Complex.I * (v₁ - v₂)) * s2⁻¹ / 2) * s2_mul_self +
      (Complex.I * (v₁ - v₂) * s2 / 2) * hinv

lemma X_mulVec_two (a b : ℂ) : X *ᵥ ![a, b] = ![b, a] := by
  funext k
  fin_cases k <;> simp [X, mulVec, dotProduct, Fin.sum_univ_two]

lemma signs_mulVec (m₁ m₂ : ℕ) (a b : ℂ) :
    (multiLevel negOne (pt (0 : Fin 2)) ^ m₁ * multiLevel negOne (pt (1 : Fin 2)) ^ m₂) *ᵥ
      ![a, b] = ![(-1) ^ m₁ * a, (-1) ^ m₂ * b] := by
  rw [← mulVec_mulVec, negOne_at_pow_mulVec, negOne_at_pow_mulVec]
  funext k
  fin_cases k <;> simp [Function.update]

lemma gadget_mulVec (m₀ m₁ m₂ m₃ : ℕ) (v : Fin 2 → ℂ) :
    (F ^ m₀ * multiLevel negOne (pt (0 : Fin 2)) ^ m₁ * multiLevel negOne (pt (1 : Fin 2)) ^ m₂ *
      X ^ m₃) *ᵥ v =
      F ^ m₀ *ᵥ ((multiLevel negOne (pt (0 : Fin 2)) ^ m₁ *
        multiLevel negOne (pt (1 : Fin 2)) ^ m₂) *ᵥ (X ^ m₃ *ᵥ v)) := by
  simp only [mulVec_mulVec, mul_assoc]

/-- A sign makes an element ≡ 1 or 3 (mod 2i√2) congruent to 1 (Prop 3.5, third item). -/
lemma sign_fix_one {w : ℂ} (hw : w ∈ ZISqrt2)
    (h : ModZIS2 (2 * r2) w 1 ∨ ModZIS2 (2 * r2) w 3) :
    ∃ m : ℕ, ModZIS2 (2 * r2) ((-1) ^ m * w) 1 := by
  rcases h with h | h
  · exact ⟨0, by rw [pow_zero, one_mul]; exact h⟩
  · exact ⟨1, by rw [pow_one, neg_one_mul]; exact (prop_3_5_c hw).1.1 h⟩

/-- A sign makes an element ≡ 1+i√2 or 3+i√2 (mod 2i√2) congruent to 1+i√2 (Prop 3.5, third
item). -/
lemma sign_fix_one_r2 {w : ℂ} (hw : w ∈ ZISqrt2)
    (h : ModZIS2 (2 * r2) w (1 + r2) ∨ ModZIS2 (2 * r2) w (3 + r2)) :
    ∃ m : ℕ, ModZIS2 (2 * r2) ((-1) ^ m * w) (1 + r2) := by
  rcases h with h | h
  · exact ⟨0, by rw [pow_zero, one_mul]; exact h⟩
  · exact ⟨1, by rw [pow_one, neg_one_mul]; exact (prop_3_5_c hw).2.1 h⟩

/-- The last step of the proof of Lemma 5.17: if u₁″ ≡ 1+i√2 and u₂″ ≡ 1 (mod 2i√2), then
F(u₁″, u₂″) = ((1+i√2)u₁″ + u₂″, u₁″ + (−1+i√2)u₂″)/2 has both entries ≡ 0 (mod i√2). -/
lemma F_step {w₁ w₂ : ℂ} (h₁ : w₁ ∈ ZISqrt2) (h₂ : w₂ ∈ ZISqrt2)
    (hw₁ : ModZIS2 (2 * r2) w₁ (1 + r2)) (hw₂ : ModZIS2 (2 * r2) w₂ 1) :
    ∃ u₁' u₂' : ℂ, u₁' ∈ ZISqrt2 ∧ u₂' ∈ ZISqrt2 ∧ ModZIS2 r2 u₁' 0 ∧ ModZIS2 r2 u₂' 0 ∧
      F *ᵥ ![w₁, w₂] = ![u₁', u₂'] := by
  obtain ⟨p₁, q₁, rfl⟩ := h₁
  obtain ⟨p₂, q₂, rfl⟩ := h₂
  rw [mod2r_one_r2_iff] at hw₁
  rw [mod2r_one_iff] at hw₂
  obtain ⟨X₁, hX₁, hX₁e⟩ : ∃ X : ℤ, p₁ + p₂ - 2 * q₁ = 2 * X ∧ X % 2 = 0 :=
    ⟨(p₁ + p₂ - 2 * q₁) / 2, by omega, by omega⟩
  obtain ⟨Y₁, hY₁⟩ : ∃ Y : ℤ, p₁ + q₁ + q₂ = 2 * Y := ⟨(p₁ + q₁ + q₂) / 2, by omega⟩
  obtain ⟨X₂, hX₂, hX₂e⟩ : ∃ X : ℤ, p₁ - p₂ - 2 * q₂ = 2 * X ∧ X % 2 = 0 :=
    ⟨(p₁ - p₂ - 2 * q₂) / 2, by omega, by omega⟩
  obtain ⟨Y₂, hY₂⟩ : ∃ Y : ℤ, q₁ + p₂ - q₂ = 2 * Y := ⟨(q₁ + p₂ - q₂) / 2, by omega⟩
  have cX₁ : (p₁ : ℂ) + p₂ - 2 * q₁ = 2 * X₁ := by exact_mod_cast hX₁
  have cY₁ : (p₁ : ℂ) + q₁ + q₂ = 2 * Y₁ := by exact_mod_cast hY₁
  have cX₂ : (p₁ : ℂ) - p₂ - 2 * q₂ = 2 * X₂ := by exact_mod_cast hX₂
  have cY₂ : (q₁ : ℂ) + p₂ - q₂ = 2 * Y₂ := by exact_mod_cast hY₂
  have e₁ : (F *ᵥ ![(p₁ : ℂ) + q₁ * r2, (p₂ : ℂ) + q₂ * r2]) 0 = (X₁ : ℂ) + Y₁ * r2 := by
    simp [F, mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (1 / 2 : ℂ) * cX₁ + ((q₁ : ℂ) / 2) * r2_mul_self + (r2 / 2) * cY₁
  have e₂ : (F *ᵥ ![(p₁ : ℂ) + q₁ * r2, (p₂ : ℂ) + q₂ * r2]) 1 = (X₂ : ℂ) + Y₂ * r2 := by
    simp [F, mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (1 / 2 : ℂ) * cX₂ + ((q₂ : ℂ) / 2) * r2_mul_self + (r2 / 2) * cY₂
  refine ⟨_, _, ZISqrt2_mk X₁ Y₁, ZISqrt2_mk X₂ Y₂, (modZIS2_r2_zero_iff _ _).2 hX₁e,
    (modZIS2_r2_zero_iff _ _).2 hX₂e, ?_⟩
  funext k
  fin_cases k
  exacts [e₁, e₂]

/-- Lemma 5.17 (p. 13). -/
theorem lemma_5_17 (u₁ u₂ : ℂ) (h₁ : u₁ ∈ ZISqrt2) (h₂ : u₂ ∈ ZISqrt2)
    (hu₁ : ModZIS2 2 (star u₁ * u₁) 1) (hu₂ : ModZIS2 2 (star u₂ * u₂) 1) :
    ∃ m₀ m₁ m₂ m₃ : ℕ, ∃ u₁' u₂' : ℂ, u₁' ∈ ZISqrt2 ∧ u₂' ∈ ZISqrt2 ∧
      ModZIS2 r2 u₁' 0 ∧ ModZIS2 r2 u₂' 0 ∧
      (F ^ m₀ * multiLevel negOne (pt 0) ^ m₁ * multiLevel negOne (pt 1) ^ m₂ * X ^ m₃) *ᵥ
        ![u₁, u₂] = ![u₁', u₂'] := by
  have hb₁ := prop_3_5_b h₁ hu₁
  have hb₂ := prop_3_5_b h₂ hu₂
  obtain ⟨x₁, y₁, rfl⟩ := id h₁
  obtain ⟨x₂, y₂, rfl⟩ := id h₂
  rw [star_mul_self_coordsIS2, modZIS2_two_int_one] at hu₁ hu₂
  have hx₁ := isq_emod_two x₁
  have hx₂ := isq_emod_two x₂
  by_cases hc : ModZIS2 2 ((x₁ : ℂ) + y₁ * r2) ((x₂ : ℂ) + y₂ * r2)
  · -- u₁ ≡ u₂ (mod 2): F² = iH makes both entries ≡ 0 (mod i√2)
    rw [modZIS2_two_iff] at hc
    obtain ⟨A, hA⟩ : ∃ A : ℤ, x₁ + x₂ = 2 * A := ⟨(x₁ + x₂) / 2, by omega⟩
    obtain ⟨B, hB⟩ : ∃ B : ℤ, y₁ + y₂ = 2 * B := ⟨(y₁ + y₂) / 2, by omega⟩
    obtain ⟨A', hA'⟩ : ∃ A : ℤ, x₁ - x₂ = 2 * A := ⟨(x₁ - x₂) / 2, by omega⟩
    obtain ⟨B', hB'⟩ : ∃ B : ℤ, y₁ - y₂ = 2 * B := ⟨(y₁ - y₂) / 2, by omega⟩
    have cA : (x₁ : ℂ) + x₂ = 2 * A := by exact_mod_cast hA
    have cB : (y₁ : ℂ) + y₂ = 2 * B := by exact_mod_cast hB
    have cA' : (x₁ : ℂ) - x₂ = 2 * A' := by exact_mod_cast hA'
    have cB' : (y₁ : ℂ) - y₂ = 2 * B' := by exact_mod_cast hB'
    refine ⟨2, 0, 0, 0, r2 * ((A : ℂ) + B * r2), r2 * ((A' : ℂ) + B' * r2),
      ZISqrt2_r2_mul (ZISqrt2_mk A B), ZISqrt2_r2_mul (ZISqrt2_mk A' B'),
      ⟨_, ZISqrt2_mk A B, by ring⟩, ⟨_, ZISqrt2_mk A' B', by ring⟩, ?_⟩
    have e₁ : r2 / 2 * ((x₁ : ℂ) + y₁ * r2 + ((x₂ : ℂ) + y₂ * r2)) =
        r2 * ((A : ℂ) + B * r2) := by
      linear_combination (r2 / 2) * cA + (r2 / 2 * r2) * cB
    have e₂ : r2 / 2 * ((x₁ : ℂ) + y₁ * r2 - ((x₂ : ℂ) + y₂ * r2)) =
        r2 * ((A' : ℂ) + B' * r2) := by
      linear_combination (r2 / 2) * cA' + (r2 / 2 * r2) * cB'
    rw [gadget_mulVec, pow_zero, pow_zero, pow_zero, one_mulVec, one_mul, one_mulVec,
      F_sq, iH_mulVec, e₁, e₂]
  · -- u₁ ≢ u₂ (mod 2): one is ≡ 1 or 3, the other ≡ 1+i√2 or 3+i√2 (mod 2i√2)
    rw [modZIS2_two_iff] at hc
    rcases (by omega : (y₁ % 2 = 1 ∧ y₂ % 2 = 0) ∨ (y₁ % 2 = 0 ∧ y₂ % 2 = 1)) with
      ⟨hy₁, hy₂⟩ | ⟨hy₁, hy₂⟩
    · -- no swap: u₁ ≡ 1+i√2 or 3+i√2 and u₂ ≡ 1 or 3
      have k₁ : ModZIS2 (2 * r2) ((x₁ : ℂ) + y₁ * r2) (1 + r2) ∨
          ModZIS2 (2 * r2) ((x₁ : ℂ) + y₁ * r2) (3 + r2) := by
        rcases hb₁ with h | h | h | h
        · rw [mod2r_one_iff] at h
          omega
        · rw [mod2r_three_iff] at h
          omega
        · exact Or.inl h
        · exact Or.inr h
      have k₂ : ModZIS2 (2 * r2) ((x₂ : ℂ) + y₂ * r2) 1 ∨
          ModZIS2 (2 * r2) ((x₂ : ℂ) + y₂ * r2) 3 := by
        rcases hb₂ with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · rw [mod2r_one_r2_iff] at h
          omega
        · rw [mod2r_three_r2_iff] at h
          omega
      obtain ⟨m₁, hm₁⟩ := sign_fix_one_r2 h₁ k₁
      obtain ⟨m₂, hm₂⟩ := sign_fix_one h₂ k₂
      obtain ⟨u₁', u₂', hu₁', hu₂', h0₁, h0₂, hF⟩ :=
        F_step (ZISqrt2_neg_one_pow_mul h₁ m₁) (ZISqrt2_neg_one_pow_mul h₂ m₂) hm₁ hm₂
      refine ⟨1, m₁, m₂, 0, u₁', u₂', hu₁', hu₂', h0₁, h0₂, ?_⟩
      rw [gadget_mulVec, pow_zero, one_mulVec, signs_mulVec, pow_one, hF]
    · -- swap with X: u₂ ≡ 1+i√2 or 3+i√2 and u₁ ≡ 1 or 3
      have k₂ : ModZIS2 (2 * r2) ((x₂ : ℂ) + y₂ * r2) (1 + r2) ∨
          ModZIS2 (2 * r2) ((x₂ : ℂ) + y₂ * r2) (3 + r2) := by
        rcases hb₂ with h | h | h | h
        · rw [mod2r_one_iff] at h
          omega
        · rw [mod2r_three_iff] at h
          omega
        · exact Or.inl h
        · exact Or.inr h
      have k₁ : ModZIS2 (2 * r2) ((x₁ : ℂ) + y₁ * r2) 1 ∨
          ModZIS2 (2 * r2) ((x₁ : ℂ) + y₁ * r2) 3 := by
        rcases hb₁ with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · rw [mod2r_one_r2_iff] at h
          omega
        · rw [mod2r_three_r2_iff] at h
          omega
      obtain ⟨m₁, hm₁⟩ := sign_fix_one_r2 h₂ k₂
      obtain ⟨m₂, hm₂⟩ := sign_fix_one h₁ k₁
      obtain ⟨u₁', u₂', hu₁', hu₂', h0₁, h0₂, hF⟩ :=
        F_step (ZISqrt2_neg_one_pow_mul h₂ m₁) (ZISqrt2_neg_one_pow_mul h₁ m₂) hm₁ hm₂
      refine ⟨1, m₁, m₂, 1, u₁', u₂', hu₁', hu₂', h0₁, h0₂, ?_⟩
      rw [gadget_mulVec, pow_one, pow_one, X_mulVec_two, signs_mulVec, hF]

/-! ## i√2-denominator exponents (Def 3.8 with p = i√2, R = ℤ[i√2]; form (8)) -/

/-- Def 3.8 (p. 6), for vectors, p = i√2 and R = ℤ[i√2]: `q` is an i√2-denominator exponent
of `v`. -/
def IsDenomExpIS2 {n : ℕ} (v : Fin n → ℂ) (q : ℕ) : Prop := ∀ i, r2 ^ q * v i ∈ ZISqrt2

/-- Def 3.8 (p. 6), for vectors: the least i√2-denominator exponent `lde_{i√2}(v)`. -/
noncomputable def ldeIS2 {n : ℕ} (v : Fin n → ℂ) : ℕ := sInf {q | IsDenomExpIS2 v q}

/-- §5.3: every vector over D[i√2] has the form u/(i√2)^q with u over ℤ[i√2] (form (8)),
using (i√2)^{2q} = (−2)^q. -/
lemma exists_denomExpIS2 {n : ℕ} {v : Fin n → ℂ} (hv : ∀ i, v i ∈ DISqrt2) :
    ∃ q, IsDenomExpIS2 v q := by
  have hv' : ∀ i, ∃ a ∈ D, ∃ b ∈ D, a + b * r2 = v i := hv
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
  refine ⟨(-1) ^ (qa + qb) * za, (-1) ^ (qa + qb) * zb, ?_⟩
  have hneg : (-2 : ℂ) ^ (qa + qb) = (-1) ^ (qa + qb) * 2 ^ (qa + qb) := by
    rw [← mul_pow]
    norm_num
  rw [← hab i, pow_mul, sq, r2_mul_self, hneg]
  push_cast
  rw [← hza, ← hzb]
  ring

lemma ldeIS2_spec {n : ℕ} {v : Fin n → ℂ} (hv : ∀ i, v i ∈ DISqrt2) :
    IsDenomExpIS2 v (ldeIS2 v) := by
  obtain ⟨q, hq⟩ := exists_denomExpIS2 hv
  exact Nat.sInf_mem (s := {q | IsDenomExpIS2 v q}) ⟨q, hq⟩

lemma ldeIS2_le {n : ℕ} {v : Fin n → ℂ} {q : ℕ} (h : IsDenomExpIS2 v q) : ldeIS2 v ≤ q :=
  Nat.sInf_le (s := {q | IsDenomExpIS2 v q}) h

/-! ## The unit condition in coordinates -/

lemma star_r2_pow_mul (q : ℕ) : star (r2 ^ q) * r2 ^ q = 2 ^ q := by
  rw [star_pow, ← mul_pow, star_r2]
  congr 1
  linear_combination (-1 : ℂ) * r2_mul_self

/-- If v = u/(i√2)^q is a unit vector with uⱼ = xⱼ + yⱼ i√2, then Σ (xⱼ² + 2yⱼ²) = 2^q,
since (i√2)†(i√2) = 2. -/
lemma sumsq_IS2 {n : ℕ} {v : Fin n → ℂ} (hunit : star v ⬝ᵥ v = 1) {q : ℕ} {x y : Fin n → ℤ}
    (hxy : ∀ i, (x i : ℂ) + y i * r2 = r2 ^ q * v i) :
    ∑ i, (x i ^ 2 + 2 * y i ^ 2) = 2 ^ q := by
  have h1 : ∑ i, star (v i) * v i = 1 := by
    rw [← hunit]
    simp only [dotProduct, Pi.star_apply]
  have h : ((∑ i, (x i ^ 2 + 2 * y i ^ 2) : ℤ) : ℂ) = ((2 ^ q : ℤ) : ℂ) := by
    rw [Int.cast_sum]
    calc ∑ i, ((x i ^ 2 + 2 * y i ^ 2 : ℤ) : ℂ)
        = ∑ i, star ((x i : ℂ) + y i * r2) * ((x i : ℂ) + y i * r2) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [star_mul_self_coordsIS2]
      _ = ∑ i, (star (r2 ^ q) * r2 ^ q) * (star (v i) * v i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hxy i, star_mul']
          ring
      _ = ((2 ^ q : ℤ) : ℂ) := by
          rw [star_r2_pow_mul, ← Finset.mul_sum, h1, mul_one]
          push_cast
          rfl
  exact_mod_cast h

/-- An element x + y i√2 with x odd has u†u ≡ 1 (mod 2). -/
lemma norm_mod_two_of_odd {x : ℤ} (y : ℤ) (h : Odd x) :
    ModZIS2 2 (star ((x : ℂ) + y * r2) * ((x : ℂ) + y * r2)) 1 := by
  rw [star_mul_self_coordsIS2, modZIS2_two_int_one]
  have hx := Int.odd_iff.1 h
  have := isq_emod_two x
  omega

/-! ## Grouping the entries with u†u ≡ 1 (mod 2) in pairs (proof of Lemma 5.18) -/

/-- "We can therefore group these entries in sets of size 2 and apply Lemma 5.17 to each such
set", by induction on the number of entries with u†u ≡ 1 (mod 2), i.e. with x odd. -/
lemma pair_reduce_IS2 {n : ℕ} (k : ℕ) : ∀ x y : Fin n → ℤ,
    (Finset.univ.filter (fun i => Odd (x i))).card = 2 * k →
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ), (∀ G ∈ Gs, G ∈ generatorsDISqrt2 n) ∧
      ∃ x' y' : Fin n → ℤ, (∀ i, Even (x' i)) ∧
        Gs.prod *ᵥ (fun i => (x i : ℂ) + y i * r2) = fun i => (x' i : ℂ) + y' i * r2 := by
  induction k with
  | zero =>
    intro x y hx
    refine ⟨[], by simp, x, y, fun i => ?_, by simp⟩
    by_contra hne
    have hi : i ∈ Finset.univ.filter (fun i => Odd (x i)) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Int.not_even_iff_odd.1 hne⟩
    rw [Finset.card_eq_zero.1
      (show (Finset.univ.filter (fun i => Odd (x i))).card = 0 by omega)] at hi
    simp at hi
  | succ k ih =>
    intro x y hx
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega :
      1 < (Finset.univ.filter (fun i => Odd (x i))).card)
    have hoa : Odd (x a) := (Finset.mem_filter.1 ha).2
    have hob : Odd (x b) := (Finset.mem_filter.1 hb).2
    obtain ⟨m₀, m₁, m₂, m₃, ua, ub, hua, hub, hua0, hub0, hgad⟩ :=
      lemma_5_17 _ _ (ZISqrt2_mk (x a) (y a)) (ZISqrt2_mk (x b) (y b))
        (norm_mod_two_of_odd (y a) hoa) (norm_mod_two_of_odd (y b) hob)
    obtain ⟨xa, ya, rfl⟩ := hua
    obtain ⟨xb, yb, rfl⟩ := hub
    have hxa0 : xa % 2 = 0 := (modZIS2_r2_zero_iff _ _).1 hua0
    have hxb0 : xb % 2 = 0 := (modZIS2_r2_zero_iff _ _).1 hub0
    -- the lemma's 2 × 2 gadget, lifted to the indices a, b, as a list of generators
    set L : List (Matrix (Fin n) (Fin n) ℂ) :=
      List.replicate m₀ (multiLevel F (pair a b hab)) ++
      List.replicate m₁ (multiLevel negOne (pt a)) ++
      List.replicate m₂ (multiLevel negOne (pt b)) ++
      List.replicate m₃ (multiLevel X (pair a b hab)) with hLdef
    have hL : L.prod = multiLevel (F ^ m₀ * multiLevel negOne (pt 0) ^ m₁ *
        multiLevel negOne (pt 1) ^ m₂ * X ^ m₃) (pair a b hab) := by
      have h0 : (pt (0 : Fin 2)).trans (pair a b hab) = pt a := Function.Embedding.ext fun _ => rfl
      have h1 : (pt (1 : Fin 2)).trans (pair a b hab) = pt b := Function.Embedding.ext fun _ => rfl
      rw [← mL_mul, ← mL_mul, ← mL_mul, mL_pow, mL_pow, mL_pow, mL_pow, mL_comp, mL_comp, h0, h1,
        hLdef]
      simp [List.prod_append, List.prod_replicate, mul_assoc]
    have hLgen : ∀ G ∈ L, G ∈ generatorsDISqrt2 n := by
      intro G hG
      simp only [hLdef, List.mem_append] at hG
      rcases hG with ((h | h) | h) | h
      · rw [List.eq_of_mem_replicate h]
        exact Or.inr ⟨pair a b hab, rfl⟩
      · rw [List.eq_of_mem_replicate h]
        exact Or.inl (Or.inl ⟨pt a, rfl⟩)
      · rw [List.eq_of_mem_replicate h]
        exact Or.inl (Or.inl ⟨pt b, rfl⟩)
      · rw [List.eq_of_mem_replicate h]
        exact Or.inl (Or.inr ⟨pair a b hab, rfl⟩)
    set x₁ : Fin n → ℤ := Function.update (Function.update x a xa) b xb with hx₁
    set y₁ : Fin n → ℤ := Function.update (Function.update y a ya) b yb with hy₁
    have hstep : L.prod *ᵥ (fun i => (x i : ℂ) + y i * r2) = fun i => (x₁ i : ℂ) + y₁ i * r2 := by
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
    have hodd₁ : Finset.univ.filter (fun i => Odd (x₁ i)) =
        ((Finset.univ.filter (fun i => Odd (x i))).erase a).erase b := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hib : i = b
      · subst hib
        simp [hx₁, Int.odd_iff, hxb0]
      · by_cases hia : i = a
        · subst hia
          simp [hx₁, Int.odd_iff, hxa0, hab]
        · simp [hx₁, hia, hib]
    have hbmem : b ∈ (Finset.univ.filter (fun i => Odd (x i))).erase a := by
      simp [hob, Ne.symm hab]
    have hcard₁ : (Finset.univ.filter (fun i => Odd (x₁ i))).card = 2 * k := by
      rw [hodd₁, Finset.card_erase_of_mem hbmem, Finset.card_erase_of_mem ha, hx]
      omega
    obtain ⟨Gs, hGs, x', y', hx', hfin⟩ := ih x₁ y₁ hcard₁
    refine ⟨Gs ++ L, ?_, x', y', hx', ?_⟩
    · intro G hG
      rcases List.mem_append.1 hG with h | h
      · exact hGs G h
      · exact hLgen G h
    · rw [List.prod_append, ← mulVec_mulVec, hstep, hfin]

/-! ## Lemma 5.18 -/

/-- Lemma 5.18 (p. 14). -/
theorem lemma_5_18 {n : ℕ} (v : Fin n → ℂ) (hD : ∀ i, v i ∈ DISqrt2)
    (hunit : star v ⬝ᵥ v = 1) (hlde : 0 < ldeIS2 v) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ), (∀ G ∈ Gs, G ∈ generatorsDISqrt2 n) ∧
      ∃ v' : Fin n → ℂ, Gs.prod *ᵥ v = v' ∧ ldeIS2 v' < ldeIS2 v := by
  classical
  have hspec : ∀ i, ∃ a b : ℤ, (a : ℂ) + b * r2 = r2 ^ ldeIS2 v * v i := ldeIS2_spec hD
  choose x y hxy using hspec
  have hsum := sumsq_IS2 hunit hxy
  obtain ⟨q, hq⟩ : ∃ q, ldeIS2 v = q + 1 := ⟨ldeIS2 v - 1, by omega⟩
  -- "Σ uⱼ†uⱼ ≡ 0 (mod 2) and it follows that uⱼ†uⱼ ≡ 1 (mod 2) for evenly many j, since
  -- modulo 2 we have uⱼ†uⱼ ≡ 0 or uⱼ†uⱼ ≡ 1" (Prop 3.5, first item)
  have hfil : Finset.univ.filter (fun i => Odd (x i ^ 2 + 2 * y i ^ 2)) =
      Finset.univ.filter (fun i =>
        ModZIS2 2 (star ((x i : ℂ) + y i * r2) * ((x i : ℂ) + y i * r2)) 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hodd
      rcases prop_3_5_a (ZISqrt2_mk (x i) (y i)) with h0 | h1
      · rw [star_mul_self_coordsIS2, modZIS2_two_int_zero] at h0
        rw [Int.odd_iff] at hodd
        omega
      · exact h1
    · intro h1
      rw [star_mul_self_coordsIS2, modZIS2_two_int_one] at h1
      rw [Int.odd_iff]
      omega
  have hodd : Even (Finset.univ.filter (fun i =>
      ModZIS2 2 (star ((x i : ℂ) + y i * r2) * ((x i : ℂ) + y i * r2)) 1)).card := by
    have h := sum_emod_two (fun i => x i ^ 2 + 2 * y i ^ 2)
    rw [hfil] at h
    rw [hq, pow_succ] at hsum
    apply Nat.even_iff.2
    omega
  -- these are the entries with odd first coordinate
  have hfil' : Finset.univ.filter (fun i =>
      ModZIS2 2 (star ((x i : ℂ) + y i * r2) * ((x i : ℂ) + y i * r2)) 1) =
      Finset.univ.filter (fun i => Odd (x i)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [star_mul_self_coordsIS2, modZIS2_two_int_one, Int.odd_iff]
    have := isq_emod_two (x i)
    omega
  obtain ⟨k, hk⟩ : ∃ k, (Finset.univ.filter (fun i => Odd (x i))).card = 2 * k := by
    rw [← hfil']
    obtain ⟨m, hm⟩ := hodd
    exact ⟨m, by omega⟩
  obtain ⟨Gs, hGs, x', y', hx', hfin⟩ := pair_reduce_IS2 k x y hk
  refine ⟨Gs, hGs, Gs.prod *ᵥ v, rfl, ?_⟩
  have hU : (r2 ^ ldeIS2 v) • v = fun i => (x i : ℂ) + y i * r2 := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (hxy i).symm
  have hW : (r2 ^ ldeIS2 v) • (Gs.prod *ᵥ v) = fun i => (x' i : ℂ) + y' i * r2 := by
    rw [← mulVec_smul, hU, hfin]
  have hden : IsDenomExpIS2 (Gs.prod *ᵥ v) q := fun i => by
    have h := congrFun hW i
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [hq, pow_succ] at h
    obtain ⟨t, ht, heq⟩ := (modZIS2_r2_zero_iff (x' i) (y' i)).2 (Int.even_iff.1 (hx' i))
    have : r2 ^ q * (Gs.prod *ᵥ v) i = t := by
      apply mul_left_cancel₀ r2_ne_zero
      linear_combination h + heq
    rw [this]
    exact ht
  have := ldeIS2_le hden
  omega

/-! ## Lemma 5.19 -/

/-- Lemma 5.19 (p. 14). -/
theorem lemma_5_19 {n : ℕ} (j : Fin n) (v : Fin n → ℂ) (hD : ∀ i, v i ∈ DISqrt2)
    (hunit : star v ⬝ᵥ v = 1) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ), (∀ G ∈ Gs, G ∈ generatorsDISqrt2 n) ∧
      Gs.prod *ᵥ v = Pi.single j 1 := by
  suffices H : ∀ q, ∀ v : Fin n → ℂ, (∀ i, v i ∈ DISqrt2) → star v ⬝ᵥ v = 1 → ldeIS2 v = q →
      ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ), (∀ G ∈ Gs, G ∈ generatorsDISqrt2 n) ∧
        Gs.prod *ᵥ v = Pi.single j 1 from H _ v hD hunit rfl
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro v hD hunit hq
    rcases Nat.eq_zero_or_pos q with h0 | hpos
    · -- lde_{i√2}(v) = 0: v is a unit vector in ℤ[i√2]ⁿ, hence v = ±e_{j'}
      have hspec : ∀ i, ∃ a b : ℤ, (a : ℂ) + b * r2 = r2 ^ ldeIS2 v * v i := ldeIS2_spec hD
      choose x y hxy using hspec
      have hsum := sumsq_IS2 hunit hxy
      rw [hq, h0, pow_zero] at hsum
      have hy : ∀ i, y i = 0 := fun i => by
        by_contra hne
        have hle : x i ^ 2 + 2 * y i ^ 2 ≤ ∑ i, (x i ^ 2 + 2 * y i ^ 2) :=
          Finset.single_le_sum (f := fun i => x i ^ 2 + 2 * y i ^ 2)
            (fun i _ => by positivity) (Finset.mem_univ i)
        have : 1 ≤ y i ^ 2 := by
          rcases lt_or_gt_of_ne hne with hl | hl <;> nlinarith
        nlinarith [sq_nonneg (x i)]
      have hx1 : ∑ i, x i ^ 2 = 1 := by simpa [hy] using hsum
      obtain ⟨j', c, hc, hxc⟩ := int_unit_vec x hx1
      have hv : v = Pi.single j' (c : ℂ) := by
        funext i
        have h := hxy i
        rw [hq, h0, pow_zero, one_mul, hy i, hxc] at h
        rw [← h]
        by_cases hi : i = j'
        · subst hi
          simp
        · simp [Pi.single_eq_of_ne hi]
      rw [hv]
      exact signed_basis_reduce (fun a => Or.inl (Or.inl ⟨pt a, rfl⟩))
        (fun a b h => Or.inl (Or.inr ⟨pair a b h, rfl⟩)) j j' c hc
    · obtain ⟨Gs, hGs, v', hv', hlt⟩ := lemma_5_18 v hD hunit (hq ▸ hpos)
      have hD' : ∀ i, v' i ∈ DISqrt2 := by
        rw [← hv']
        exact mulVec_in (R := DISqrt2ring)
          (MatIn_list_prod _ fun g hg => generatorsDISqrt2_genFamily.entries (hGs g hg)) hD
      have hunit' : star v' ⬝ᵥ v' = 1 := by
        rw [← hv', unit_preserved
          (list_prod_mem fun g hg => generatorsDISqrt2_genFamily.unitary (hGs g hg)), hunit]
      obtain ⟨Gs', hGs', hfin⟩ := ih (ldeIS2 v') (by omega) v' hD' hunit' rfl
      refine ⟨Gs' ++ Gs, ?_, ?_⟩
      · intro G hG
        rcases List.mem_append.1 hG with h | h
        · exact hGs' G h
        · exact hGs G h
      · rw [List.prod_append, ← mulVec_mulVec, hv', hfin]

/-- Lemma 5.19 with j the first index is the column lemma for the generator set (9). -/
lemma generatorsDISqrt2_column : ColumnLemma DISqrt2ring generatorsDISqrt2 :=
  fun _ v hv hunit => lemma_5_19 0 v hv hunit

end Sol
