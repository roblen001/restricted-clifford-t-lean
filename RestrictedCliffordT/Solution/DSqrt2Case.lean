import RestrictedCliffordT.Solution.DyadicCase

/-!
# §5.2: the D[√2] case (machine-checked)

Lemmas 5.12–5.14 of the paper and the helpers their proofs need.
-/

open Matrix
open scoped Kronecker

namespace Sol

/-- √2 as a complex number, the same term as in the Spec definitions of H and D[√2]. -/
local notation "s2" => ((Real.sqrt 2 : ℝ) : ℂ)

lemma s2_mul_self : s2 * s2 = 2 := sqrt2_mul_self

lemma s2_inv : s2⁻¹ = s2 / 2 := by
  apply inv_eq_of_mul_eq_one_right
  rw [← mul_div_assoc, s2_mul_self]
  norm_num

/-! ## √2 is irrational: coordinates are unique -/

lemma sqrt2_indep {a b : ℚ} (h : (a : ℂ) + b * s2 = 0) : a = 0 ∧ b = 0 := by
  have hR : (a : ℝ) + b * Real.sqrt 2 = 0 := by
    have : (((a : ℝ) + b * Real.sqrt 2 : ℝ) : ℂ) = 0 := by
      push_cast
      exact h
    exact_mod_cast this
  by_cases hb : b = 0
  · subst hb
    refine ⟨?_, rfl⟩
    simpa using hR
  · exfalso
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    apply irrational_sqrt_two
    refine ⟨-a / b, ?_⟩
    push_cast
    field_simp
    linear_combination -hR

lemma coord_eq {x y x' y' : ℤ} (h : (x : ℂ) + y * s2 = x' + y' * s2) : x = x' ∧ y = y' := by
  obtain ⟨h1, h2⟩ := sqrt2_indep (a := ((x - x' : ℤ) : ℚ)) (b := ((y - y' : ℤ) : ℚ))
    (by push_cast; linear_combination h)
  have e1 : x - x' = 0 := by exact_mod_cast h1
  have e2 : y - y' = 0 := by exact_mod_cast h2
  exact ⟨by omega, by omega⟩

/-! ## D[√2] is a ring (Def 3.3) -/

lemma two_mem_D : (2 : ℂ) ∈ D := by simpa using D_intCast 2

lemma DSqrt2_of_D {a : ℂ} (ha : a ∈ D) : a ∈ DSqrt2 := ⟨a, ha, 0, D_zero, by simp⟩

lemma s2_mem_DSqrt2 : s2 ∈ DSqrt2 := ⟨0, D_zero, 1, D_one, by simp⟩

lemma DSqrt2_add {x y : ℂ} (hx : x ∈ DSqrt2) (hy : y ∈ DSqrt2) : x + y ∈ DSqrt2 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  obtain ⟨c, hc, d, hd, rfl⟩ := hy
  exact ⟨a + c, D_add ha hc, b + d, D_add hb hd, by ring⟩

lemma DSqrt2_neg {x : ℂ} (hx : x ∈ DSqrt2) : -x ∈ DSqrt2 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  exact ⟨-a, D_neg ha, -b, D_neg hb, by ring⟩

lemma DSqrt2_mul {x y : ℂ} (hx : x ∈ DSqrt2) (hy : y ∈ DSqrt2) : x * y ∈ DSqrt2 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  obtain ⟨c, hc, d, hd, rfl⟩ := hy
  refine ⟨a * c + 2 * (b * d), D_add (D_mul ha hc) (D_mul two_mem_D (D_mul hb hd)),
    a * d + b * c, D_add (D_mul ha hd) (D_mul hb hc), ?_⟩
  linear_combination (-(b * d)) * s2_mul_self

lemma DSqrt2_star {x : ℂ} (hx : x ∈ DSqrt2) : star x = x := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  have hs : star s2 = s2 := Complex.conj_ofReal _
  rw [star_add, star_mul', D_star ha, D_star hb, hs]

/-- D[√2] as a subring of ℂ. Its carrier is the Spec definition `DSqrt2`. -/
def DSqrt2ring : Subring ℂ where
  carrier := DSqrt2
  mul_mem' := DSqrt2_mul
  one_mem' := DSqrt2_of_D D_one
  add_mem' := DSqrt2_add
  zero_mem' := DSqrt2_of_D D_zero
  neg_mem' := DSqrt2_neg

/-! ## The generator set (7) in the framework -/

lemma H_DSqrt2 : MatIn DSqrt2ring H := fun a b => by
  refine ⟨0, D_zero, (σ a b : ℂ) / 2, ⟨σ a b, 1, by norm_num⟩, ?_⟩
  simp only [H_apply, div_eq_mul_inv, s2_inv]
  ring

lemma MatIn_DSqrt2_of_MatD {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℂ} (h : MatD M) :
    MatIn DSqrt2ring M := fun i j => DSqrt2_of_D (h i j)

lemma generatorsDSqrt2_genFamily : GenFamily DSqrt2ring generatorsDSqrt2 :=
  ((levelSet_genFamily negOne_unitary (MatIn_DSqrt2_of_MatD negOne_D)).union
    (levelSet_genFamily X_unitary (MatIn_DSqrt2_of_MatD X_D))).union
    (levelSet_genFamily H_unitary H_DSqrt2)

/-! ## ℤ[√2] and congruences (Def 3.1, §3.1) -/

/-- Def 3.1 (p. 4), first item: ℤ[√2] = {x₀ + x₁√2 | x₀, x₁ ∈ ℤ}, as a subset of ℂ. -/
def ZSqrt2 : Set ℂ := { (x₀ : ℂ) + x₁ * s2 | (x₀ : ℤ) (x₁ : ℤ) }

/-- §3.1 (p. 5): s ≡ s′ (mod r) in ℤ[√2] if s − s′ belongs to the ideal (r), i.e.
s − s′ = r t for some t ∈ ℤ[√2]. -/
def ModZS2 (r a b : ℂ) : Prop := ∃ t ∈ ZSqrt2, a - b = r * t

lemma ZSqrt2_mk (x y : ℤ) : (x : ℂ) + y * s2 ∈ ZSqrt2 := ⟨x, y, rfl⟩

lemma ZSqrt2_add {a b : ℂ} (ha : a ∈ ZSqrt2) (hb : b ∈ ZSqrt2) : a + b ∈ ZSqrt2 := by
  obtain ⟨x, y, rfl⟩ := ha
  obtain ⟨x', y', rfl⟩ := hb
  exact ⟨x + x', y + y', by push_cast; ring⟩

lemma ZSqrt2_s2_mul {a : ℂ} (ha : a ∈ ZSqrt2) : s2 * a ∈ ZSqrt2 := by
  obtain ⟨x, y, rfl⟩ := ha
  exact ⟨2 * y, x, by push_cast; linear_combination (-(y : ℂ)) * s2_mul_self⟩

/-- Prop 3.4 (p. 5), first item, ℤ[√2]/(2) = {0, 1, √2, 1+√2}, in the form the paper's
proof gives: two elements of ℤ[√2] are congruent modulo 2 if and only if their
coordinates are congruent modulo 2. -/
lemma modZS2_two_iff (x y x' y' : ℤ) :
    ModZS2 2 ((x : ℂ) + y * s2) ((x' : ℂ) + y' * s2) ↔ (x - x') % 2 = 0 ∧ (y - y') % 2 = 0 := by
  constructor
  · rintro ⟨t, ⟨a, b, rfl⟩, ht⟩
    have := coord_eq (x := x - x') (y := y - y') (x' := 2 * a) (y' := 2 * b)
      (by push_cast; linear_combination ht)
    omega
  · rintro ⟨hx, hy⟩
    refine ⟨((x - x') / 2 : ℤ) + ((y - y') / 2 : ℤ) * s2, ZSqrt2_mk _ _, ?_⟩
    have ex : (x - x' : ℤ) = 2 * ((x - x') / 2) := by omega
    have ey : (y - y' : ℤ) = 2 * ((y - y') / 2) := by omega
    have ex' : (x : ℂ) - x' = 2 * (((x - x') / 2 : ℤ) : ℂ) := by exact_mod_cast ex
    have ey' : (y : ℂ) - y' = 2 * (((y - y') / 2 : ℤ) : ℂ) := by exact_mod_cast ey
    linear_combination ex' + s2 * ey'

/-- An element of ℤ[√2] is ≡ 0 (mod √2) if and only if its first coordinate is even. -/
lemma modZS2_s2_zero_iff (x y : ℤ) : ModZS2 s2 ((x : ℂ) + y * s2) 0 ↔ x % 2 = 0 := by
  constructor
  · rintro ⟨t, ⟨a, b, rfl⟩, ht⟩
    have := coord_eq (x := x) (y := y) (x' := 2 * b) (y' := a)
      (by push_cast; linear_combination ht + (b : ℂ) * s2_mul_self)
    omega
  · intro hx
    refine ⟨(y : ℂ) + ((x / 2 : ℤ) : ℂ) * s2, ZSqrt2_mk _ _, ?_⟩
    have ex : (x : ℂ) = 2 * ((x / 2 : ℤ) : ℂ) := by exact_mod_cast (by omega : x = 2 * (x / 2))
    linear_combination ex - ((x / 2 : ℤ) : ℂ) * s2_mul_self

/-! ## Lemma 5.12 -/

/-- Lemma 5.12 (p. 13). -/
theorem lemma_5_12 (u₁ u₂ : ℂ) (_h₁ : u₁ ∈ ZSqrt2) (h₂ : u₂ ∈ ZSqrt2) (h : ModZS2 2 u₁ u₂) :
    ∃ u₁' u₂' : ℂ, u₁' ∈ ZSqrt2 ∧ u₂' ∈ ZSqrt2 ∧ ModZS2 s2 u₁' 0 ∧ ModZS2 s2 u₂' 0 ∧
      H *ᵥ ![u₁, u₂] = ![u₁', u₂'] := by
  obtain ⟨t, ht, hdiff⟩ := h
  refine ⟨s2 * (u₂ + t), s2 * t, ZSqrt2_s2_mul (ZSqrt2_add h₂ ht), ZSqrt2_s2_mul ht,
    ⟨u₂ + t, ZSqrt2_add h₂ ht, by ring⟩, ⟨t, ht, by ring⟩, ?_⟩
  funext i
  fin_cases i <;>
    simp [H, mulVec, dotProduct, Fin.sum_univ_two, s2_inv] <;>
    linear_combination (s2 / 2) * hdiff

/-! ## √2-denominator exponents (Def 3.8 with p = √2, R = ℤ[√2]) -/

/-- Def 3.8 (p. 6), for vectors, p = √2 and R = ℤ[√2]: `q` is a √2-denominator exponent
of `v`. -/
def IsDenomExpS2 {n : ℕ} (v : Fin n → ℂ) (q : ℕ) : Prop := ∀ i, s2 ^ q * v i ∈ ZSqrt2

/-- Def 3.8 (p. 6), for vectors: the least √2-denominator exponent `lde_√2(v)`. -/
noncomputable def ldeS2 {n : ℕ} (v : Fin n → ℂ) : ℕ := sInf {q | IsDenomExpS2 v q}

lemma IsDenomExp_mono {n : ℕ} {v : Fin n → ℂ} {q : ℕ} (k : ℕ) (h : IsDenomExp v q) :
    IsDenomExp v (q + k) := fun i => by
  obtain ⟨z, hz⟩ := h i
  refine ⟨2 ^ k * z, ?_⟩
  push_cast
  rw [pow_add, mul_comm ((2 : ℂ) ^ q) ((2 : ℂ) ^ k), mul_assoc, hz]

lemma exists_denomExpS2 {n : ℕ} {v : Fin n → ℂ} (hv : ∀ i, v i ∈ DSqrt2) :
    ∃ q, IsDenomExpS2 v q := by
  have hv' : ∀ i, ∃ a ∈ D, ∃ b ∈ D, a + b * s2 = v i := hv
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
  refine ⟨za, zb, ?_⟩
  rw [← hab i, ← hza, ← hzb, pow_mul, sq, s2_mul_self]
  ring

lemma ldeS2_spec {n : ℕ} {v : Fin n → ℂ} (hv : ∀ i, v i ∈ DSqrt2) :
    IsDenomExpS2 v (ldeS2 v) := by
  obtain ⟨q, hq⟩ := exists_denomExpS2 hv
  exact Nat.sInf_mem (s := {q | IsDenomExpS2 v q}) ⟨q, hq⟩

lemma ldeS2_le {n : ℕ} {v : Fin n → ℂ} {q : ℕ} (h : IsDenomExpS2 v q) : ldeS2 v ≤ q :=
  Nat.sInf_le (s := {q | IsDenomExpS2 v q}) h

/-! ## The unit condition in coordinates -/

/-- If v = u/√2^q is a unit vector over D[√2] with uᵢ = xᵢ + yᵢ√2, then
Σ (xᵢ² + 2yᵢ²) = 2^q and Σ xᵢyᵢ = 0. -/
lemma sumsq_S2 {n : ℕ} {v : Fin n → ℂ} (hD : ∀ i, v i ∈ DSqrt2) (hunit : star v ⬝ᵥ v = 1)
    {q : ℕ} {x y : Fin n → ℤ} (hxy : ∀ i, (x i : ℂ) + y i * s2 = s2 ^ q * v i) :
    ∑ i, (x i ^ 2 + 2 * y i ^ 2) = 2 ^ q ∧ ∑ i, x i * y i = 0 := by
  have hs : ∀ i, star (v i) = v i := fun i => DSqrt2_star (hD i)
  have h1 : ∑ i, v i * v i = 1 := by
    rw [← hunit]
    simp only [dotProduct, Pi.star_apply, hs]
  have e1 : ∑ i, ((x i : ℂ) + y i * s2) ^ 2 = 2 ^ q := by
    calc ∑ i, ((x i : ℂ) + y i * s2) ^ 2 = ∑ i, (s2 ^ q * v i) ^ 2 := by simp only [hxy]
      _ = (s2 ^ q) ^ 2 * ∑ i, v i * v i := by
        rw [Finset.mul_sum]
        congr 1
        funext i
        ring
      _ = 2 ^ q := by rw [h1, mul_one, ← pow_mul, mul_comm q 2, pow_mul, sq, s2_mul_self]
  have e2 : ∀ i, ((x i : ℂ) + y i * s2) ^ 2 =
      ((x i ^ 2 + 2 * y i ^ 2 : ℤ) : ℂ) + ((2 * (x i * y i) : ℤ) : ℂ) * s2 := fun i => by
    push_cast
    linear_combination ((y i : ℂ) ^ 2) * s2_mul_self
  have e3 : ∑ i, ((x i : ℂ) + y i * s2) ^ 2 =
      ((∑ i, (x i ^ 2 + 2 * y i ^ 2) : ℤ) : ℂ) + ((∑ i, 2 * (x i * y i) : ℤ) : ℂ) * s2 := by
    rw [Finset.sum_congr rfl (fun i _ => e2 i), Finset.sum_add_distrib, ← Finset.sum_mul,
      Int.cast_sum, Int.cast_sum]
  obtain ⟨hA, hB⟩ := coord_eq (x := ∑ i, (x i ^ 2 + 2 * y i ^ 2)) (y := ∑ i, 2 * (x i * y i))
    (x' := 2 ^ q) (y' := 0) (by rw [← e3, e1]; simp)
  refine ⟨hA, ?_⟩
  rw [← Finset.mul_sum] at hB
  omega

/-- The number of odd values of `f` has the parity of `Σ f`. -/
lemma sum_emod_two {n : ℕ} (f : Fin n → ℤ) :
    (∑ i, f i) % 2 = ((Finset.univ.filter (fun i => Odd (f i))).card : ℤ) % 2 := by
  rw [Finset.sum_int_mod,
    Finset.sum_congr rfl (fun i _ => (?_ : f i % 2 = if Odd (f i) then 1 else 0)),
    Finset.sum_boole]
  split_ifs with h
  · exact Int.odd_iff.1 h
  · exact Int.not_odd_iff.1 h

/-! ## Two-level matrices on a pair of indices -/

lemma pair_comp {n : ℕ} (a b : Fin n) (h : a ≠ b) (x : Fin n → ℂ) :
    x ∘ pair a b h = ![x a, x b] := by
  funext k
  fin_cases k <;> rfl

lemma mL_pair_fst {n : ℕ} (W : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin n) (h : a ≠ b)
    (x : Fin n → ℂ) : (multiLevel W (pair a b h) *ᵥ x) a = (W *ᵥ ![x a, x b]) 0 := by
  have := mL_mulVec_emb W (pair a b h) x 0
  rwa [pair_zero, pair_comp] at this

lemma mL_pair_snd {n : ℕ} (W : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin n) (h : a ≠ b)
    (x : Fin n → ℂ) : (multiLevel W (pair a b h) *ᵥ x) b = (W *ᵥ ![x a, x b]) 1 := by
  have := mL_mulVec_emb W (pair a b h) x 1
  rwa [pair_one, pair_comp] at this

lemma mL_pair_other {n : ℕ} (W : Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin n) (h : a ≠ b)
    (x : Fin n → ℂ) {i : Fin n} (hia : i ≠ a) (hib : i ≠ b) :
    (multiLevel W (pair a b h) *ᵥ x) i = x i := by
  apply mL_mulVec_of_not_mem
  simp only [Set.mem_range, Fin.exists_fin_two, pair_zero, pair_one, not_or]
  exact ⟨Ne.symm hia, Ne.symm hib⟩

/-! ## Grouping the odd entries in pairs (proof of Lemma 5.13) -/

/-- "We can therefore group these entries in sets of size 2 and apply Lemma 5.12 to each such
set", by induction on the number of entries with odd first coordinate. -/
lemma pair_reduce {n : ℕ} (k : ℕ) : ∀ x y : Fin n → ℤ,
    (Finset.univ.filter (fun i => Odd (x i))).card = 2 * k →
    Even (Finset.univ.filter (fun i => Odd (x i) ∧ Odd (y i))).card →
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ), (∀ G ∈ Gs, G ∈ generatorsDSqrt2 n) ∧
      ∃ x' y' : Fin n → ℤ, (∀ i, Even (x' i)) ∧
        Gs.prod *ᵥ (fun i => (x i : ℂ) + y i * s2) = fun i => (x' i : ℂ) + y' i * s2 := by
  induction k with
  | zero =>
    intro x y hx _
    refine ⟨[], by simp, x, y, fun i => ?_, by simp⟩
    by_contra hne
    have hi : i ∈ Finset.univ.filter (fun i => Odd (x i)) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Int.not_even_iff_odd.1 hne⟩
    rw [Finset.card_eq_zero.1
      (show (Finset.univ.filter (fun i => Odd (x i))).card = 0 by omega)] at hi
    simp at hi
  | succ k ih =>
    intro x y hx hC2
    -- two distinct entries with the same residue modulo 2: both first coordinates odd,
    -- second coordinates of the same parity
    obtain ⟨a, b, hab, hxa, hxb, hyab⟩ : ∃ a b : Fin n, a ≠ b ∧ Odd (x a) ∧ Odd (x b) ∧
        (y a - y b) % 2 = 0 := by
      by_cases h2 : 1 < (Finset.univ.filter (fun i => Odd (x i) ∧ Odd (y i))).card
      · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have h1 := Int.odd_iff.1 ha.2
        have h2 := Int.odd_iff.1 hb.2
        exact ⟨a, b, hab, ha.1, hb.1, by omega⟩
      · have hC0 : (Finset.univ.filter (fun i => Odd (x i) ∧ Odd (y i))).card = 0 := by
          obtain ⟨m, hm⟩ := hC2
          omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega :
          1 < (Finset.univ.filter (fun i => Odd (x i))).card)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have hy : ∀ i, Odd (x i) → (y i) % 2 = 0 := fun i hi => by
          by_contra hne
          have hmem : i ∈ Finset.univ.filter (fun i => Odd (x i) ∧ Odd (y i)) :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, Int.odd_iff.2 (by omega)⟩
          rw [Finset.card_eq_zero.1 hC0] at hmem
          simp at hmem
        have h1 := hy a ha
        have h2 := hy b hb
        exact ⟨a, b, hab, ha, hb, by omega⟩
    -- Lemma 5.12 on the pair (u_a, u_b)
    have hcong : ModZS2 2 ((x a : ℂ) + y a * s2) ((x b : ℂ) + y b * s2) := by
      have h1 := Int.odd_iff.1 hxa
      have h2 := Int.odd_iff.1 hxb
      exact (modZS2_two_iff _ _ _ _).2 ⟨by omega, hyab⟩
    obtain ⟨ua, ub, hua, hub, hua0, hub0, hH⟩ :=
      lemma_5_12 _ _ (ZSqrt2_mk (x a) (y a)) (ZSqrt2_mk (x b) (y b)) hcong
    obtain ⟨xa, ya, rfl⟩ := hua
    obtain ⟨xb, yb, rfl⟩ := hub
    have hxa0 : xa % 2 = 0 := (modZS2_s2_zero_iff _ _).1 hua0
    have hxb0 : xb % 2 = 0 := (modZS2_s2_zero_iff _ _).1 hub0
    set x₁ : Fin n → ℤ := Function.update (Function.update x a xa) b xb with hx₁
    set y₁ : Fin n → ℤ := Function.update (Function.update y a ya) b yb with hy₁
    have hstep : multiLevel H (pair a b hab) *ᵥ (fun i => (x i : ℂ) + y i * s2) =
        fun i => (x₁ i : ℂ) + y₁ i * s2 := by
      funext i
      by_cases hib : i = b
      · subst hib
        rw [mL_pair_snd, hH]
        simp [hx₁, hy₁]
      · by_cases hia : i = a
        · subst hia
          rw [mL_pair_fst, hH]
          simp [hx₁, hy₁, hab]
        · rw [mL_pair_other _ _ _ _ _ hia hib]
          simp [hx₁, hy₁, hia, hib]
    -- the odd entries lose a and b; the class "≡ 1 + √2" stays even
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
    have hC2₁ : Finset.univ.filter (fun i => Odd (x₁ i) ∧ Odd (y₁ i)) =
        ((Finset.univ.filter (fun i => Odd (x i) ∧ Odd (y i))).erase a).erase b := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hib : i = b
      · subst hib
        simp [hx₁, Int.odd_iff, hxb0]
      · by_cases hia : i = a
        · subst hia
          simp [hx₁, Int.odd_iff, hxa0, hab]
        · simp [hx₁, hy₁, hia, hib]
    have hamem : a ∈ Finset.univ.filter (fun i => Odd (x i)) := by simp [hxa]
    have hbmem : b ∈ (Finset.univ.filter (fun i => Odd (x i))).erase a := by
      simp [hxb, Ne.symm hab]
    have hcard₁ : (Finset.univ.filter (fun i => Odd (x₁ i))).card = 2 * k := by
      rw [hodd₁, Finset.card_erase_of_mem hbmem, Finset.card_erase_of_mem hamem, hx]
      omega
    have hEven₁ : Even (Finset.univ.filter (fun i => Odd (x₁ i) ∧ Odd (y₁ i))).card := by
      rw [hC2₁]
      have hyy : Odd (y a) ↔ Odd (y b) := by
        rw [Int.odd_iff, Int.odd_iff]
        constructor <;> intro h <;> omega
      by_cases haC : a ∈ Finset.univ.filter (fun i => Odd (x i) ∧ Odd (y i))
      · have hya : Odd (y a) := (Finset.mem_filter.1 haC).2.2
        have hbC : b ∈ (Finset.univ.filter (fun i => Odd (x i) ∧ Odd (y i))).erase a := by
          simp [hxb, hyy.1 hya, Ne.symm hab]
        have h2 : 1 < (Finset.univ.filter (fun i => Odd (x i) ∧ Odd (y i))).card :=
          Finset.one_lt_card.2 ⟨a, haC, b, Finset.mem_of_mem_erase hbC, hab⟩
        rw [Finset.card_erase_of_mem hbC, Finset.card_erase_of_mem haC]
        obtain ⟨m, hm⟩ := hC2
        exact ⟨m - 1, by omega⟩
      · have hbC : b ∉ (Finset.univ.filter (fun i => Odd (x i) ∧ Odd (y i))).erase a := by
          intro hb
          apply haC
          have hyb : Odd (y b) := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hb)).2.2
          simp [hxa, hyy.2 hyb]
        rw [Finset.erase_eq_self.2 hbC, Finset.erase_eq_self.2 haC]
        exact hC2
    obtain ⟨Gs, hGs, x', y', hx', hfin⟩ := ih x₁ y₁ hcard₁ hEven₁
    refine ⟨Gs ++ [multiLevel H (pair a b hab)], ?_, x', y', hx', ?_⟩
    · intro G hG
      rcases List.mem_append.1 hG with h | h
      · exact hGs G h
      · rw [List.mem_singleton.1 h]
        exact Or.inr ⟨pair a b hab, rfl⟩
    · rw [List.prod_append, List.prod_singleton, ← mulVec_mulVec, hstep, hfin]

/-! ## Lemma 5.13 -/

/-- Lemma 5.13 (p. 13). -/
theorem lemma_5_13 {n : ℕ} (v : Fin n → ℂ) (hD : ∀ i, v i ∈ DSqrt2)
    (hunit : star v ⬝ᵥ v = 1) (hlde : 0 < ldeS2 v) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ), (∀ G ∈ Gs, G ∈ generatorsDSqrt2 n) ∧
      ∃ v' : Fin n → ℂ, Gs.prod *ᵥ v = v' ∧ ldeS2 v' < ldeS2 v := by
  have hspec : ∀ i, ∃ a b : ℤ, (a : ℂ) + b * s2 = s2 ^ ldeS2 v * v i := ldeS2_spec hD
  choose x y hxy using hspec
  obtain ⟨hsum, hcross⟩ := sumsq_S2 hD hunit hxy
  obtain ⟨q, hq⟩ : ∃ q, ldeS2 v = q + 1 := ⟨ldeS2 v - 1, by omega⟩
  -- the number of entries with odd first coordinate is even
  have hodd : Even (Finset.univ.filter (fun i => Odd (x i))).card := by
    have hsplit : ∑ i, (x i ^ 2 + 2 * y i ^ 2) = ∑ i, x i ^ 2 + 2 * ∑ i, y i ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    have hfil : Finset.univ.filter (fun i => Odd (x i ^ 2)) =
        Finset.univ.filter (fun i => Odd (x i)) := by
      ext i
      simp [pow_two, Int.odd_mul]
    have h := sum_emod_two (fun i => x i ^ 2)
    rw [hfil] at h
    rw [hq, pow_succ] at hsum
    apply Nat.even_iff.2
    omega
  -- the number of entries ≡ 1 + √2 (mod 2) is even
  have hC2 : Even (Finset.univ.filter (fun i => Odd (x i) ∧ Odd (y i))).card := by
    have hfil : Finset.univ.filter (fun i => Odd (x i * y i)) =
        Finset.univ.filter (fun i => Odd (x i) ∧ Odd (y i)) := by
      ext i
      simp [Int.odd_mul]
    have h := sum_emod_two (fun i => x i * y i)
    rw [hfil] at h
    apply Nat.even_iff.2
    omega
  obtain ⟨k, hk⟩ : ∃ k, (Finset.univ.filter (fun i => Odd (x i))).card = 2 * k := by
    obtain ⟨m, hm⟩ := hodd
    exact ⟨m, by omega⟩
  obtain ⟨Gs, hGs, x', y', hx', hfin⟩ := pair_reduce k x y hk hC2
  refine ⟨Gs, hGs, Gs.prod *ᵥ v, rfl, ?_⟩
  have hU : (s2 ^ ldeS2 v) • v = fun i => (x i : ℂ) + y i * s2 := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (hxy i).symm
  have hW : (s2 ^ ldeS2 v) • (Gs.prod *ᵥ v) = fun i => (x' i : ℂ) + y' i * s2 := by
    rw [← mulVec_smul, hU, hfin]
  have hden : IsDenomExpS2 (Gs.prod *ᵥ v) q := fun i => by
    have h := congrFun hW i
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [hq, pow_succ] at h
    obtain ⟨m, hm⟩ := hx' i
    have hm' : (x' i : ℂ) = 2 * m := by
      rw [hm]
      push_cast
      ring
    refine ⟨y' i, m, ?_⟩
    apply mul_right_cancel₀ sqrt2_ne_zero
    linear_combination (-1 : ℂ) * h + (-1 : ℂ) * hm' + (m : ℂ) * s2_mul_self
  have := ldeS2_le hden
  omega

/-! ## Lemma 5.14 -/

/-- The base case of the column lemmas: ±e_{j′} is reduced to e_j with the generators
(−1)_[a] and X_[a,b], which belong to (2), (7) and (9). -/
lemma signed_basis_reduce {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)}
    (hneg : ∀ a : Fin n, multiLevel negOne (pt a) ∈ G)
    (hX : ∀ (a b : Fin n) (h : a ≠ b), multiLevel X (pair a b h) ∈ G)
    (j j' : Fin n) (c : ℤ) (hc : c = 1 ∨ c = -1) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ), (∀ g ∈ Gs, g ∈ G) ∧
      Gs.prod *ᵥ Pi.single j' (c : ℂ) = Pi.single j 1 := by
  have hneg' : multiLevel negOne (pt j') *ᵥ Pi.single j' (-1 : ℂ) = Pi.single j' 1 := by
    rw [negOne_at_mulVec]
    funext i
    by_cases hi : i = j'
    · subst hi
      simp
    · simp [Function.update_of_ne hi, Pi.single_eq_of_ne hi]
  by_cases hjj : j' = j
  · subst hjj
    rcases hc with rfl | rfl
    · refine ⟨[], by simp, ?_⟩
      rw [List.prod_nil, one_mulVec]
      simp
    · refine ⟨[multiLevel negOne (pt j')], ?_, ?_⟩
      · intro g hg
        rw [List.mem_singleton.1 hg]
        exact hneg j'
      · rw [List.prod_singleton]
        push_cast
        exact hneg'
  · have hX' : multiLevel X (pair j j' (Ne.symm hjj)) *ᵥ Pi.single j' (1 : ℂ) =
        Pi.single j 1 := by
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
    rcases hc with rfl | rfl
    · refine ⟨[multiLevel X (pair j j' (Ne.symm hjj))], ?_, ?_⟩
      · intro g hg
        rw [List.mem_singleton.1 hg]
        exact hX _ _ _
      · rw [List.prod_singleton]
        push_cast
        exact hX'
    · refine ⟨[multiLevel X (pair j j' (Ne.symm hjj)), multiLevel negOne (pt j')], ?_, ?_⟩
      · intro g hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact hX _ _ _
        · exact hneg j'
      · rw [List.prod_cons, List.prod_singleton, ← mulVec_mulVec]
        push_cast
        rw [hneg', hX']

/-- Lemma 5.14 (p. 13). -/
theorem lemma_5_14 {n : ℕ} (j : Fin n) (v : Fin n → ℂ) (hD : ∀ i, v i ∈ DSqrt2)
    (hunit : star v ⬝ᵥ v = 1) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ), (∀ G ∈ Gs, G ∈ generatorsDSqrt2 n) ∧
      Gs.prod *ᵥ v = Pi.single j 1 := by
  suffices H : ∀ q, ∀ v : Fin n → ℂ, (∀ i, v i ∈ DSqrt2) → star v ⬝ᵥ v = 1 → ldeS2 v = q →
      ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ), (∀ G ∈ Gs, G ∈ generatorsDSqrt2 n) ∧
        Gs.prod *ᵥ v = Pi.single j 1 from H _ v hD hunit rfl
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro v hD hunit hq
    rcases Nat.eq_zero_or_pos q with h0 | hpos
    · -- lde_√2(v) = 0: v is a unit vector in ℤ[√2]ⁿ, hence v = ±e_{j'}
      have hspec : ∀ i, ∃ a b : ℤ, (a : ℂ) + b * s2 = s2 ^ ldeS2 v * v i := ldeS2_spec hD
      choose x y hxy using hspec
      obtain ⟨hsum, -⟩ := sumsq_S2 hD hunit hxy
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
    · obtain ⟨Gs, hGs, v', hv', hlt⟩ := lemma_5_13 v hD hunit (hq ▸ hpos)
      have hD' : ∀ i, v' i ∈ DSqrt2 := by
        rw [← hv']
        exact mulVec_in (R := DSqrt2ring)
          (MatIn_list_prod _ fun g hg => generatorsDSqrt2_genFamily.entries (hGs g hg)) hD
      have hunit' : star v' ⬝ᵥ v' = 1 := by
        rw [← hv', unit_preserved
          (list_prod_mem fun g hg => generatorsDSqrt2_genFamily.unitary (hGs g hg)), hunit]
      obtain ⟨Gs', hGs', hfin⟩ := ih (ldeS2 v') (by omega) v' hD' hunit' rfl
      refine ⟨Gs' ++ Gs, ?_, ?_⟩
      · intro G hG
        rcases List.mem_append.1 hG with h | h
        · exact hGs' G h
        · exact hGs G h
      · rw [List.prod_append, ← mulVec_mulVec, hv', hfin]

/-- Lemma 5.14 with j the first index is the column lemma for the generator set (7). -/
lemma generatorsDSqrt2_column : ColumnLemma DSqrt2ring generatorsDSqrt2 :=
  fun _ v hv hunit => lemma_5_14 0 v hv hunit

end Sol
