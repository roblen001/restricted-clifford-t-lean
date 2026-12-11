import RestrictedCliffordT.Solution.Background

/-!
# ℤ[ω], D[ω], the T gate, and the §1–§4 statements about them (machine-checked)

* Def 3.1, fourth item (ℤ[ω]) and Def 3.3, fourth item (D[ω]), with their ring structure.
* §3.1: "All of these rings are distinct subrings of ℤ[ω]", with the inclusions of the
  lattice drawn there, and "If v ∈ D[√2], then v = u/2^q for some u ∈ ℤ[√2]. A similar property
  holds for D[i√2], D[i], and D[ω]."
* §2: "ℤ[1/√2, ω] = ℤ[1/√2, i] = D[ω]", and "if a matrix V can be represented exactly by an
  n-qubit Clifford+T circuit, then V ∈ U_{2ⁿ}(D[ω])".
* §4: the phase gates P_ζ, Z, S, T; ω is a global phase of order 8; and
  "F = SHTSHTSHSω⁻¹".
-/

open Matrix

namespace Sol

local notation "s2" => ((Real.sqrt 2 : ℝ) : ℂ)
local notation "r2" => (Complex.I * ((Real.sqrt 2 : ℝ) : ℂ))
local notation "𝐢" => Complex.I

/-! ## ℤ[ω] and D[ω] -/

/-- Def 3.1 (p. 4), fourth item: ℤ[ω] = {x₀ + x₁ω + x₂ω² + x₃ω³ | x₀, x₁, x₂, x₃ ∈ ℤ}. -/
def Zomega : Set ℂ :=
  { (x₀ : ℂ) + x₁ * omega + x₂ * omega ^ 2 + x₃ * omega ^ 3 | (x₀ : ℤ) (x₁ : ℤ) (x₂ : ℤ) (x₃ : ℤ) }

/-- Def 3.3 (p. 4), fourth item: D[ω] = {x₀ + x₁ω + x₂ω² + x₃ω³ | x₀, x₁, x₂, x₃ ∈ D}. -/
def Domega : Set ℂ :=
  { x₀ + x₁ * omega + x₂ * omega ^ 2 + x₃ * omega ^ 3 | (x₀ ∈ D) (x₁ ∈ D) (x₂ ∈ D) (x₃ ∈ D) }

/-- §3.1 (p. 5): s ≡ s′ (mod r) in ℤ[ω]. -/
def ModZomega (r a b : ℂ) : Prop := ModIn Zomega r a b

lemma omega_sq' : omega ^ 2 = 𝐢 := by rw [sq, omega_mul_self]

lemma omega_cube : omega ^ 3 = 𝐢 * omega := by rw [pow_succ, omega_sq']

/-- §3.1: ω is an 8-th root of unity, a global phase of order 8 (§4). -/
lemma omega_pow_eight' : omega ^ 8 = 1 := by
  rw [show 8 = 2 * 4 from rfl, pow_mul, omega_sq', Complex.I_pow_four]

lemma omega_pow_four : omega ^ 4 = -1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, omega_sq', Complex.I_sq]

/-- D[ω] = D[i] + D[i]·ω, since ω² = i. -/
lemma mem_Domega_iff {z : ℂ} : z ∈ Domega ↔ ∃ a ∈ DI, ∃ b ∈ DI, z = a + b * omega := by
  constructor
  · rintro ⟨x₀, h₀, x₁, h₁, x₂, h₂, x₃, h₃, rfl⟩
    exact ⟨x₀ + x₂ * 𝐢, ⟨x₀, h₀, x₂, h₂, rfl⟩, x₁ + x₃ * 𝐢, ⟨x₁, h₁, x₃, h₃, rfl⟩, by
      rw [omega_sq', omega_cube]; ring⟩
  · rintro ⟨_, ⟨x₀, h₀, x₂, h₂, rfl⟩, _, ⟨x₁, h₁, x₃, h₃, rfl⟩, rfl⟩
    exact ⟨x₀, h₀, x₁, h₁, x₂, h₂, x₃, h₃, by rw [omega_sq', omega_cube]; ring⟩

/-- ℤ[ω] = ℤ[i] + ℤ[i]·ω. -/
lemma mem_Zomega_iff {z : ℂ} : z ∈ Zomega ↔ ∃ a ∈ ZI, ∃ b ∈ ZI, z = a + b * omega := by
  constructor
  · rintro ⟨x₀, x₁, x₂, x₃, rfl⟩
    exact ⟨x₀ + x₂ * 𝐢, ⟨x₀, x₂, rfl⟩, x₁ + x₃ * 𝐢, ⟨x₁, x₃, rfl⟩, by
      rw [omega_sq', omega_cube]; ring⟩
  · rintro ⟨_, ⟨x₀, x₂, rfl⟩, _, ⟨x₁, x₃, rfl⟩, rfl⟩
    exact ⟨x₀, x₁, x₂, x₃, by rw [omega_sq', omega_cube]; ring⟩

/-- D[ω] is a subring of ℂ. -/
def Domegaring : Subring ℂ where
  carrier := Domega
  mul_mem' := by
    intro x y hx hy
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_Domega_iff.1 hx
    obtain ⟨c, hc, d, hd, rfl⟩ := mem_Domega_iff.1 hy
    exact mem_Domega_iff.2 ⟨a * c + b * d * 𝐢,
      DI_add (DI_mul ha hc) (DI_mul (DI_mul hb hd) I_mem_DIring), a * d + b * c,
      DI_add (DI_mul ha hd) (DI_mul hb hc), by linear_combination (b * d) * omega_mul_self⟩
  one_mem' := mem_Domega_iff.2 ⟨1, DIring.one_mem, 0, DIring.zero_mem, by ring⟩
  add_mem' := by
    intro x y hx hy
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_Domega_iff.1 hx
    obtain ⟨c, hc, d, hd, rfl⟩ := mem_Domega_iff.1 hy
    exact mem_Domega_iff.2 ⟨a + c, DI_add ha hc, b + d, DI_add hb hd, by ring⟩
  zero_mem' := mem_Domega_iff.2 ⟨0, DIring.zero_mem, 0, DIring.zero_mem, by ring⟩
  neg_mem' := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_Domega_iff.1 hx
    exact mem_Domega_iff.2 ⟨-a, DI_neg ha, -b, DI_neg hb, by ring⟩

/-- ℤ[ω] is a subring of ℂ. -/
def Zomegaring : Subring ℂ where
  carrier := Zomega
  mul_mem' := by
    intro x y hx hy
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_Zomega_iff.1 hx
    obtain ⟨c, hc, d, hd, rfl⟩ := mem_Zomega_iff.1 hy
    exact mem_Zomega_iff.2 ⟨a * c + b * d * 𝐢,
      ZIring.add_mem (ZIring.mul_mem ha hc) (ZIring.mul_mem (ZIring.mul_mem hb hd) I_mem_ZIring),
      a * d + b * c, ZIring.add_mem (ZIring.mul_mem ha hd) (ZIring.mul_mem hb hc),
      by linear_combination (b * d) * omega_mul_self⟩
  one_mem' := mem_Zomega_iff.2 ⟨1, ZIring.one_mem, 0, ZIring.zero_mem, by ring⟩
  add_mem' := by
    intro x y hx hy
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_Zomega_iff.1 hx
    obtain ⟨c, hc, d, hd, rfl⟩ := mem_Zomega_iff.1 hy
    exact mem_Zomega_iff.2 ⟨a + c, ZIring.add_mem ha hc, b + d, ZIring.add_mem hb hd, by ring⟩
  zero_mem' := mem_Zomega_iff.2 ⟨0, ZIring.zero_mem, 0, ZIring.zero_mem, by ring⟩
  neg_mem' := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_Zomega_iff.1 hx
    exact mem_Zomega_iff.2 ⟨-a, ZIring.neg_mem ha, -b, ZIring.neg_mem hb, by ring⟩

/-- ℤ[√2] is a subring of ℂ. -/
def ZSqrt2ring : Subring ℂ where
  carrier := ZSqrt2
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a * c + 2 * b * d, a * d + b * c, by
      push_cast; linear_combination (-(b : ℂ) * d) * s2_mul_self⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by push_cast; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨-a, -b, by push_cast; ring⟩

/-- ℤ[i√2] is a subring of ℂ. -/
def ZISqrt2ring : Subring ℂ where
  carrier := ZISqrt2
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a * c - 2 * b * d, a * d + b * c, by
      push_cast; linear_combination (-(b : ℂ) * d) * r2_mul_self⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by push_cast; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨-a, -b, by push_cast; ring⟩

/-! ## The lattice of subrings in §3.1 -/

lemma one_sub_I_mul_omega : (1 - 𝐢) * omega = s2 := by
  rw [omega_eq]
  push_cast
  linear_combination (-(Real.sqrt 2 : ℂ) / 2) * Complex.I_sq

lemma one_add_I_mul_omega : (1 + 𝐢) * omega = r2 := by
  rw [omega_eq]
  push_cast
  linear_combination ((Real.sqrt 2 : ℂ) / 2) * Complex.I_sq

lemma omega_re : omega.re = Real.sqrt 2 / 2 := by
  rw [omega_eq]; simp

lemma omega_im : omega.im = Real.sqrt 2 / 2 := by
  rw [omega_eq]; simp

lemma sqrt2_ne_int (z : ℤ) : Real.sqrt 2 ≠ z := irrational_sqrt_two.ne_int z

lemma half_sqrt2_ne_int (z : ℤ) : Real.sqrt 2 / 2 ≠ z := by
  intro h
  exact sqrt2_ne_int (2 * z) (by push_cast; linarith)

lemma int_mul_sqrt2_ne_one (z : ℤ) : (z : ℝ) * Real.sqrt 2 ≠ 1 := by
  intro h
  have hz : (z : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h
    exact zero_ne_one h
  exact irrational_sqrt_two.ne_rat (1 / z) (by
    push_cast
    field_simp
    linarith)

lemma re_Zint {z : ℂ} (h : z ∈ Zint) : ∃ x : ℤ, z.re = x ∧ z.im = 0 := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨x, by simp, by simp⟩

lemma re_ZSqrt2 {z : ℂ} (h : z ∈ ZSqrt2) : z.im = 0 := by
  obtain ⟨x, y, rfl⟩ := h
  simp

lemma re_ZISqrt2 {z : ℂ} (h : z ∈ ZISqrt2) : ∃ x y : ℤ, z.re = x ∧ z.im = y * Real.sqrt 2 := by
  obtain ⟨x, y, rfl⟩ := h
  exact ⟨x, y, re_coordIS2 x y, im_coordIS2 x y⟩

lemma re_ZI {z : ℂ} (h : z ∈ ZI) : ∃ x y : ℤ, z.re = x ∧ z.im = y := by
  obtain ⟨x, y, rfl⟩ := h
  exact ⟨x, y, by simp, by simp⟩

/-- §3.1 (p. 4): ℤ ⊆ ℤ[√2], ℤ[i√2], ℤ[i] ⊆ ℤ[ω], as in the lattice drawn there; the three middle
rings are pairwise incomparable, and ℤ[ω] is contained in none of them. In particular, "all of
these rings are distinct subrings of ℤ[ω]". -/
theorem rings_lattice :
    (Zint ⊆ ZSqrt2 ∧ Zint ⊆ ZISqrt2 ∧ Zint ⊆ ZI) ∧
    (ZSqrt2 ⊆ Zomega ∧ ZISqrt2 ⊆ Zomega ∧ ZI ⊆ Zomega) ∧
    (¬ ZSqrt2 ⊆ Zint ∧ ¬ ZISqrt2 ⊆ Zint ∧ ¬ ZI ⊆ Zint) ∧
    (¬ ZSqrt2 ⊆ ZISqrt2 ∧ ¬ ZSqrt2 ⊆ ZI ∧ ¬ ZISqrt2 ⊆ ZSqrt2 ∧ ¬ ZISqrt2 ⊆ ZI ∧
      ¬ ZI ⊆ ZSqrt2 ∧ ¬ ZI ⊆ ZISqrt2) ∧
    (¬ Zomega ⊆ ZSqrt2 ∧ ¬ Zomega ⊆ ZISqrt2 ∧ ¬ Zomega ⊆ ZI) := by
  -- witnesses: √2, i√2, i and ω
  have s2S : s2 ∈ ZSqrt2 := ⟨0, 1, by simp⟩
  have r2R : r2 ∈ ZISqrt2 := ⟨0, 1, by simp⟩
  have iI : 𝐢 ∈ ZI := ⟨0, 1, by simp⟩
  have wW : omega ∈ Zomega := ⟨0, 1, 0, 0, by simp⟩
  have s2_not_Zint : s2 ∉ Zint := fun h => by
    obtain ⟨x, hx, -⟩ := re_Zint h
    exact sqrt2_ne_int x (by simpa using hx)
  have s2_not_R : s2 ∉ ZISqrt2 := fun h => by
    obtain ⟨x, y, hx, -⟩ := re_ZISqrt2 h
    exact sqrt2_ne_int x (by simpa using hx)
  have s2_not_I : s2 ∉ ZI := fun h => by
    obtain ⟨x, y, hx, -⟩ := re_ZI h
    exact sqrt2_ne_int x (by simpa using hx)
  have r2_not_Zint : r2 ∉ Zint := fun h => by
    obtain ⟨x, -, hy⟩ := re_Zint h
    simp at hy
  have r2_not_S : r2 ∉ ZSqrt2 := fun h => by
    have := re_ZSqrt2 h
    simp at this
  have r2_not_I : r2 ∉ ZI := fun h => by
    obtain ⟨x, y, -, hy⟩ := re_ZI h
    exact sqrt2_ne_int y (by simpa using hy)
  have i_not_Zint : 𝐢 ∉ Zint := fun h => by
    obtain ⟨x, -, hy⟩ := re_Zint h
    simp at hy
  have i_not_S : 𝐢 ∉ ZSqrt2 := fun h => by
    have := re_ZSqrt2 h
    simp at this
  have i_not_R : 𝐢 ∉ ZISqrt2 := fun h => by
    obtain ⟨x, y, -, hy⟩ := re_ZISqrt2 h
    exact int_mul_sqrt2_ne_one y (by simpa using hy.symm)
  have w_not_S : omega ∉ ZSqrt2 := fun h => by
    have := re_ZSqrt2 h
    rw [omega_im] at this
    have : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
    linarith
  have w_not_R : omega ∉ ZISqrt2 := fun h => by
    obtain ⟨x, y, hx, -⟩ := re_ZISqrt2 h
    rw [omega_re] at hx
    exact half_sqrt2_ne_int x hx
  have w_not_I : omega ∉ ZI := fun h => by
    obtain ⟨x, y, hx, -⟩ := re_ZI h
    rw [omega_re] at hx
    exact half_sqrt2_ne_int x hx
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨fun h => s2_not_Zint (h s2S), fun h => r2_not_Zint (h r2R),
    fun h => i_not_Zint (h iI)⟩, ⟨fun h => s2_not_R (h s2S), fun h => s2_not_I (h s2S),
    fun h => r2_not_S (h r2R), fun h => r2_not_I (h r2R), fun h => i_not_S (h iI),
    fun h => i_not_R (h iI)⟩, ⟨fun h => w_not_S (h wW), fun h => w_not_R (h wW),
    fun h => w_not_I (h wW)⟩⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨x, 0, by simp⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨x, 0, by simp⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨x, 0, by simp⟩
  · rintro _ ⟨x, y, rfl⟩
    refine mem_Zomega_iff.2 ⟨x, ⟨x, 0, by simp⟩, y - y * 𝐢, ⟨y, -y, by push_cast; ring⟩, ?_⟩
    rw [← one_sub_I_mul_omega]
    ring
  · rintro _ ⟨x, y, rfl⟩
    refine mem_Zomega_iff.2 ⟨x, ⟨x, 0, by simp⟩, y + y * 𝐢, ⟨y, y, by push_cast; ring⟩, ?_⟩
    rw [← one_add_I_mul_omega]
    ring
  · rintro _ ⟨x, y, rfl⟩
    exact mem_Zomega_iff.2 ⟨x + y * 𝐢, ⟨x, y, rfl⟩, 0, ZIring.zero_mem, by ring⟩

/-! ## Elements of the dyadic rings as u/2^q (§3.1, after Def 3.3) -/

lemma D_pow (x : ℂ) (hx : x ∈ D) : ∃ p : ℕ, ∀ P ≥ p, ∃ a : ℤ, x = a / 2 ^ P := by
  obtain ⟨u, p, rfl⟩ := hx
  refine ⟨p, fun P hP => ⟨u * 2 ^ (P - p), ?_⟩⟩
  push_cast
  rw [show (2 : ℂ) ^ P = 2 ^ p * 2 ^ (P - p) by rw [← pow_add, Nat.add_sub_cancel' hP]]
  field_simp

/-- §3.1 (p. 5): "If v ∈ D[√2], then v can be written as v = u/2^q for some q ∈ ℕ and some
u ∈ ℤ[√2]." -/
theorem DSqrt2_form {v : ℂ} (hv : v ∈ DSqrt2) : ∃ (q : ℕ), ∃ u ∈ ZSqrt2, v = u / 2 ^ q := by
  obtain ⟨x₀, h₀, x₁, h₁, rfl⟩ := hv
  obtain ⟨p₀, hp₀⟩ := D_pow x₀ h₀
  obtain ⟨p₁, hp₁⟩ := D_pow x₁ h₁
  obtain ⟨a, ha⟩ := hp₀ (p₀ + p₁) (by omega)
  obtain ⟨b, hb⟩ := hp₁ (p₀ + p₁) (by omega)
  exact ⟨p₀ + p₁, a + b * s2, ⟨a, b, rfl⟩, by rw [ha, hb]; ring⟩

/-- §3.1 (p. 5): "A similar property holds for elements of D[i√2], D[i], and D[ω]", here for
D[i√2]. -/
theorem DISqrt2_form {v : ℂ} (hv : v ∈ DISqrt2) : ∃ (q : ℕ), ∃ u ∈ ZISqrt2, v = u / 2 ^ q := by
  obtain ⟨x₀, h₀, x₁, h₁, rfl⟩ := hv
  obtain ⟨p₀, hp₀⟩ := D_pow x₀ h₀
  obtain ⟨p₁, hp₁⟩ := D_pow x₁ h₁
  obtain ⟨a, ha⟩ := hp₀ (p₀ + p₁) (by omega)
  obtain ⟨b, hb⟩ := hp₁ (p₀ + p₁) (by omega)
  exact ⟨p₀ + p₁, a + b * r2, ⟨a, b, rfl⟩, by rw [ha, hb]; ring⟩

/-- §3.1 (p. 5): "A similar property holds for elements of D[i√2], D[i], and D[ω]", here for
D[i]. -/
theorem DI_form {v : ℂ} (hv : v ∈ DI) : ∃ (q : ℕ), ∃ u ∈ ZI, v = u / 2 ^ q := by
  obtain ⟨x₀, h₀, x₁, h₁, rfl⟩ := hv
  obtain ⟨p₀, hp₀⟩ := D_pow x₀ h₀
  obtain ⟨p₁, hp₁⟩ := D_pow x₁ h₁
  obtain ⟨a, ha⟩ := hp₀ (p₀ + p₁) (by omega)
  obtain ⟨b, hb⟩ := hp₁ (p₀ + p₁) (by omega)
  exact ⟨p₀ + p₁, a + b * 𝐢, ⟨a, b, rfl⟩, by rw [ha, hb]; ring⟩

/-- §3.1 (p. 5): "A similar property holds for elements of D[i√2], D[i], and D[ω]", here for
D[ω]. -/
theorem Domega_form {v : ℂ} (hv : v ∈ Domega) : ∃ (q : ℕ), ∃ u ∈ Zomega, v = u / 2 ^ q := by
  obtain ⟨x₀, h₀, x₁, h₁, x₂, h₂, x₃, h₃, rfl⟩ := hv
  obtain ⟨p₀, hp₀⟩ := D_pow x₀ h₀
  obtain ⟨p₁, hp₁⟩ := D_pow x₁ h₁
  obtain ⟨p₂, hp₂⟩ := D_pow x₂ h₂
  obtain ⟨p₃, hp₃⟩ := D_pow x₃ h₃
  set P := p₀ + p₁ + p₂ + p₃
  obtain ⟨a, ha⟩ := hp₀ P (by omega)
  obtain ⟨b, hb⟩ := hp₁ P (by omega)
  obtain ⟨c, hc⟩ := hp₂ P (by omega)
  obtain ⟨d, hd⟩ := hp₃ P (by omega)
  exact ⟨P, a + b * omega + c * omega ^ 2 + d * omega ^ 3, ⟨a, b, c, d, rfl⟩, by
    rw [ha, hb, hc, hd]; ring⟩

/-! ## §2: the rings ℤ[1/√2, ω] and ℤ[1/√2, i] -/

lemma inv_s2_eq : (1 / s2 : ℂ) = (1 / 2 - 1 / 2 * 𝐢) * omega := by
  rw [show (1 / 2 - 1 / 2 * 𝐢) * omega = 1 / 2 * ((1 - 𝐢) * omega) by ring, one_sub_I_mul_omega]
  field_simp
  exact sqrt2_sq_c.symm

lemma inv_s2_mem_Domega : (1 / s2 : ℂ) ∈ Domega :=
  mem_Domega_iff.2 ⟨0, DIring.zero_mem, 1 / 2 - 1 / 2 * 𝐢,
    ⟨1 / 2, half_mem_D, -(1 / 2), D_neg half_mem_D, by ring⟩, by rw [inv_s2_eq]; ring⟩

lemma omega_mem_Domega : omega ∈ Domega :=
  mem_Domega_iff.2 ⟨0, DIring.zero_mem, 1, DIring.one_mem, by ring⟩

lemma I_mem_Domega : 𝐢 ∈ Domega :=
  mem_Domega_iff.2 ⟨𝐢, I_mem_DIring, 0, DIring.zero_mem, by ring⟩

/-- D[ω] ⊆ T for a subring T containing 1/2, i and ω. -/
lemma Domega_sub {T : Subring ℂ} (hh : (1 / 2 : ℂ) ∈ T) (hi : 𝐢 ∈ T) (hw : omega ∈ T) {x : ℂ}
    (hx : x ∈ Domega) : x ∈ T := by
  obtain ⟨_, ⟨x₀, h₀, x₂, h₂, rfl⟩, _, ⟨x₁, h₁, x₃, h₃, rfl⟩, rfl⟩ := mem_Domega_iff.1 hx
  have hD : ∀ {y}, y ∈ D → y ∈ T := fun hy => D_sub_of_half hh hy
  exact T.add_mem (T.add_mem (hD h₀) (T.mul_mem (hD h₂) hi))
    (T.mul_mem (T.add_mem (hD h₁) (T.mul_mem (hD h₃) hi)) hw)

lemma half_of_inv_s2 {T : Subring ℂ} (h : (1 / s2 : ℂ) ∈ T) : (1 / 2 : ℂ) ∈ T := by
  have := T.mul_mem h h
  rwa [div_mul_div_comm, one_mul, s2_mul_self] at this

/-- §2 (p. 3): "ℤ[1/√2, ω] = ℤ[1/√2, i] = D[ω]". -/
theorem rings_overview :
    (Subring.closure {1 / (Real.sqrt 2 : ℂ), omega} : Set ℂ) = Domega ∧
    (Subring.closure {1 / (Real.sqrt 2 : ℂ), 𝐢} : Set ℂ) = Domega := by
  constructor
  · set T := Subring.closure {1 / (Real.sqrt 2 : ℂ), omega}
    have hs : (1 / s2 : ℂ) ∈ T := Subring.subset_closure (Set.mem_insert _ _)
    have hw : omega ∈ T := Subring.subset_closure (Set.mem_insert_of_mem _ rfl)
    apply Set.Subset.antisymm
    · intro x hx
      exact closure_sub (T := Domegaring)
        (Set.insert_subset_iff.2 ⟨inv_s2_mem_Domega, Set.singleton_subset_iff.2 omega_mem_Domega⟩)
        hx
    · intro x hx
      refine Domega_sub (half_of_inv_s2 hs) ?_ hw hx
      have := T.mul_mem hw hw
      rwa [omega_mul_self] at this
  · set T := Subring.closure {1 / (Real.sqrt 2 : ℂ), 𝐢}
    have hs : (1 / s2 : ℂ) ∈ T := Subring.subset_closure (Set.mem_insert _ _)
    have hi : 𝐢 ∈ T := Subring.subset_closure (Set.mem_insert_of_mem _ rfl)
    apply Set.Subset.antisymm
    · intro x hx
      exact closure_sub (T := Domegaring)
        (Set.insert_subset_iff.2 ⟨inv_s2_mem_Domega, Set.singleton_subset_iff.2 I_mem_Domega⟩) hx
    · intro x hx
      refine Domega_sub (half_of_inv_s2 hs) hi ?_ hx
      -- ω = (1 + i)/√2
      have : omega = (1 + 𝐢) * (1 / s2) := by rw [omega_eq_paper]; ring
      rw [this]
      exact T.mul_mem (T.add_mem T.one_mem hi) hs

/-! ## §4: phase gates -/

/-- §4 (p. 6): the single-qubit phase gate P_ζ = [1 0; 0 ζ]. -/
def Pzeta (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, ζ]

/-- §4 (p. 6): the T gate, the phase gate of order 8. -/
noncomputable def Tgate : Matrix (Fin 2) (Fin 2) ℂ := Pzeta omega

/-- §4 (p. 6): Z and S are the phase gates of order 2 and 4. -/
lemma Zg_eq_Pzeta : Zg = Pzeta (-1) := rfl

lemma S_eq_Pzeta : S = Pzeta 𝐢 := rfl

/-- §4 (p. 6): the global phases −1, i and ω have orders 2, 4 and 8. -/
lemma phase_orders : (-1 : ℂ) ^ 2 = 1 ∧ 𝐢 ^ 4 = 1 ∧ omega ^ 8 = 1 ∧
    (-1 : ℂ) ≠ 1 ∧ 𝐢 ^ 2 ≠ 1 ∧ omega ^ 4 ≠ 1 := by
  refine ⟨by norm_num, Complex.I_pow_four, omega_pow_eight', by norm_num, ?_, ?_⟩
  · rw [Complex.I_sq]; norm_num
  · rw [omega_pow_four]; norm_num

/-- §4 (p. 6): "F = SHTSHTSHSω⁻¹" (Matsumoto–Amano normal form). -/
theorem F_eq_SHT : F = omega⁻¹ • (S * H * Tgate * S * H * Tgate * S * H * S) := by
  have hw : omega ≠ 0 := by
    intro h; have := omega_pow_eight'; rw [h] at this; norm_num at this
  have h2 : s2 ^ 2 = 2 := sqrt2_sq_c
  have h4 : s2 ^ 4 = 4 := by rw [show 4 = 2 * 2 from rfl, pow_mul, h2]; norm_num
  have h5 : s2 ^ 5 = 4 * s2 := by rw [pow_succ, h4]
  have i3 : 𝐢 ^ 3 = -𝐢 := by rw [pow_succ, Complex.I_sq]; ring
  have i5 : 𝐢 ^ 5 = 𝐢 := by rw [pow_succ, Complex.I_pow_four, one_mul]
  have i6 : 𝐢 ^ 6 = -1 := by rw [pow_succ, i5, Complex.I_mul_I]
  have key : omega • F = S * H * Tgate * S * H * Tgate * S * H * S := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, H_apply]
    fin_cases i <;> fin_cases j <;>
      simp [S, Tgate, Pzeta, F, σ, omega_eq_paper] <;> field_simp <;> ring_nf <;>
      simp only [h2, h4, h5, Complex.I_sq, i3, i5, i6, Complex.I_pow_four] <;> ring_nf
  rw [← key, smul_smul, inv_mul_cancel₀ hw, one_smul]

/-! ## §2: Clifford+T circuits represent matrices over D[ω] -/

/-- §2 (p. 2): the Clifford+T gates H, CX and T. -/
noncomputable def cliffordTGates : Set Gate := {⟨1, H⟩, ⟨2, CX⟩, ⟨1, Tgate⟩}

/-- §2 (p. 3): "Since ω = (1+i)/√2, the entries of all the generators belong to the ring
ℤ[1/√2, ω] = ℤ[1/√2, i] = D[ω]. Hence, if a matrix V can be represented exactly by an n-qubit
Clifford+T circuit, then V ∈ U_{2ⁿ}(D[ω])". -/
theorem cliffordT_only_if {n m : ℕ} {V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (h : RepresentsClean cliffordTGates n m V) : V ∈ unitaryOver Domega n := by
  refine unitaryOver_of_represents (R := Domegaring) ?_ h
  rintro g (rfl | rfl | rfl)
  · intro a b
    change H a b ∈ Domegaring
    rw [H_apply]
    have : (σ a b : ℂ) / (Real.sqrt 2 : ℂ) = (σ a b : ℂ) * (1 / s2) := by ring
    rw [this]
    exact Domegaring.mul_mem (intCast_mem Domegaring _) inv_s2_mem_Domega
  · exact MatIn_CX
  · intro a b
    change Tgate a b ∈ Domegaring
    fin_cases a <;> fin_cases b <;> simp [Tgate, Pzeta] <;>
      first | exact Domegaring.one_mem | exact Domegaring.zero_mem | exact omega_mem_Domega

end Sol
