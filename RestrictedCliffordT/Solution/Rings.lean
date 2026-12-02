import RestrictedCliffordT.Spec.Defs

/-!
# Rings (machine-checked)

Facts about the rings of §3.1 (closure of D) and matrices with entries in D.
-/

open Matrix
open scoped Kronecker

namespace Sol

/-! ## Dyadic fractions -/

lemma D_intCast (z : ℤ) : (z : ℂ) ∈ D := ⟨z, 0, by simp⟩

lemma D_zero : (0 : ℂ) ∈ D := by simpa using D_intCast 0

lemma D_one : (1 : ℂ) ∈ D := by simpa using D_intCast 1

lemma D_add {x y : ℂ} (hx : x ∈ D) (hy : y ∈ D) : x + y ∈ D := by
  obtain ⟨u, p, rfl⟩ := hx
  obtain ⟨v, q, rfl⟩ := hy
  refine ⟨u * 2 ^ q + v * 2 ^ p, p + q, ?_⟩
  push_cast
  field_simp
  ring

lemma D_mul {x y : ℂ} (hx : x ∈ D) (hy : y ∈ D) : x * y ∈ D := by
  obtain ⟨u, p, rfl⟩ := hx
  obtain ⟨v, q, rfl⟩ := hy
  refine ⟨u * v, p + q, ?_⟩
  push_cast
  field_simp
  ring

lemma D_neg {x : ℂ} (hx : x ∈ D) : -x ∈ D := by
  obtain ⟨u, p, rfl⟩ := hx
  exact ⟨-u, p, by push_cast; ring⟩

lemma D_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ s, f i ∈ D) :
    (∑ i ∈ s, f i) ∈ D :=
  Finset.sum_induction f (· ∈ D) (fun _ _ => D_add) D_zero h

lemma D_star {x : ℂ} (hx : x ∈ D) : star x = x := by
  obtain ⟨u, p, rfl⟩ := hx
  simp

/-- All entries of `M` lie in D. -/
def MatD {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) : Prop := ∀ i j, M i j ∈ D

lemma MatD_mul {l m n : ℕ} {A : Matrix (Fin l) (Fin m) ℂ} {B : Matrix (Fin m) (Fin n) ℂ}
    (hA : MatD A) (hB : MatD B) : MatD (A * B) := fun i k => by
  simp only [Matrix.mul_apply]
  exact D_sum _ _ (fun j _ => D_mul (hA i j) (hB j k))

lemma MatD_one {n : ℕ} : MatD (1 : Matrix (Fin n) (Fin n) ℂ) := fun i j => by
  by_cases h : i = j
  · subst h
    simpa using D_one
  · simpa [Matrix.one_apply_ne h] using D_zero

lemma MatD_list_prod {n : ℕ} (L : List (Matrix (Fin n) (Fin n) ℂ)) (h : ∀ G ∈ L, MatD G) :
    MatD L.prod := by
  induction L with
  | nil => rw [List.prod_nil]; exact MatD_one
  | cons G L ih =>
    rw [List.prod_cons]
    exact MatD_mul (h G List.mem_cons_self) (ih fun G' hG' => h G' (List.mem_cons_of_mem _ hG'))

lemma mulVec_D {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ} {v : Fin n → ℂ} (hA : MatD A)
    (hv : ∀ i, v i ∈ D) : ∀ i, (A *ᵥ v) i ∈ D := fun i => by
  simp only [mulVec, dotProduct]
  exact D_sum _ _ (fun j _ => D_mul (hA i j) (hv j))

/-- D as a subring of ℂ. Its carrier is the Spec definition `D`. -/
def Dring : Subring ℂ where
  carrier := D
  mul_mem' := D_mul
  one_mem' := D_one
  add_mem' := D_add
  zero_mem' := D_zero
  neg_mem' := D_neg

end Sol
