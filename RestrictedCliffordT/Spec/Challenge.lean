import RestrictedCliffordT.Spec.Defs

/-!
# Challenge (human-reviewed)

The main results of the paper, stated with `sorry` as proofs. This is the challenge
file for `lake comparator` (see `comparator.json`). `RestrictedCliffordT/Solution.lean`
restates each theorem under the same name and proves it.
-/

/- "If V is an n-dimensional unitary matrix with entries in D, then there exist
    generators G₁, …, G_ℓ from (2) such that G₁ ⋯ G_ℓ V = I."
-/
theorem thm_5_5 (n : ℕ) (V : Matrix (Fin n) (Fin n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) (hD : ∀ i j, V i j ∈ D) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ),
      (∀ G ∈ Gs, G ∈ generatorsDyadicRing n) ∧ Gs.prod * V = 1 := by
  sorry

/- "If V = W/√2^q is an n-dimensional unitary matrix such that W is an integer matrix,
    then there exist generators G₁, …, G_ℓ from (5) such that G₁ ⋯ G_ℓ V = I."
-/
theorem thm_5_10 (n : ℕ) (V : Matrix (Fin n) (Fin n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hW : ∃ (q : ℕ) (W : Matrix (Fin n) (Fin n) ℂ),
      (∀ i j, W i j ∈ Zint) ∧ V = (1 / (Real.sqrt 2 : ℂ) ^ q) • W) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ),
      (∀ G ∈ Gs, G ∈ generatorsSuperIntegral n) ∧ Gs.prod * V = 1 := by
  sorry

/- "If V is an n-dimensional unitary matrix with entries in D[√2], then there exist
    generators G₁, …, G_ℓ from (7) such that G₁ ⋯ G_ℓ V = I."
-/
theorem thm_5_15 (n : ℕ) (V : Matrix (Fin n) (Fin n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) (hD : ∀ i j, V i j ∈ DSqrt2) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ),
      (∀ G ∈ Gs, G ∈ generatorsDSqrt2 n) ∧ Gs.prod * V = 1 := by
  sorry

/- "If V is an n-dimensional unitary matrix with entries in D[i√2], then there exist
    generators G₁, …, G_ℓ from (9) such that G₁ ⋯ G_ℓ V = I."
-/
theorem thm_5_20 (n : ℕ) (V : Matrix (Fin n) (Fin n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) (hD : ∀ i j, V i j ∈ DISqrt2) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ),
      (∀ G ∈ Gs, G ∈ generatorsDISqrt2 n) ∧ Gs.prod * V = 1 := by
  sorry

/- "If V is an n-dimensional unitary matrix with entries in D[i], then there exist
    generators G₁, …, G_ℓ from (10) such that G₁ ⋯ G_ℓ V = I."
-/
theorem thm_5_26 (n : ℕ) (V : Matrix (Fin n) (Fin n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) (hD : ∀ i j, V i j ∈ DI) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ),
      (∀ G ∈ Gs, G ∈ generatorsDI n) ∧ Gs.prod * V = 1 := by
  sorry

/- "If V = W/√2^q is an n-dimensional unitary matrix such that W is a matrix over ℤ[i],
    then there exist generators G₁, …, G_ℓ from (13) such that G₁ ⋯ G_ℓ V = I."
-/
theorem thm_5_30 (n : ℕ) (V : Matrix (Fin n) (Fin n) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hW : ∃ (q : ℕ) (W : Matrix (Fin n) (Fin n) ℂ),
      (∀ i j, W i j ∈ ZI) ∧ V = (1 / (Real.sqrt 2 : ℂ) ^ q) • W) :
    ∃ Gs : List (Matrix (Fin n) (Fin n) ℂ),
      (∀ G ∈ Gs, G ∈ generatorsSuperGaussian n) ∧ Gs.prod * V = 1 := by
  sorry

/- E1, the result of [GS13] used in the proof of Proposition 4.1 (stated and quoted in
   `Spec/Assumptions.lean`). It is proved, not assumed.
-/
theorem gs13_permutations : GS13Permutations := by
  sorry

/- E2, the Gray code construction ([NC, Sec. 4.5.2]) used in the proof of Proposition 4.1
   (stated and quoted in `Spec/Assumptions.lean`). It is proved, not assumed.
-/
theorem gray_code : GrayCode := by
  sorry

/- E3, the result of [BBC95] used in the proof of Proposition 4.1 (stated and quoted in
   `Spec/Assumptions.lean`). It is proved, not assumed.
-/
theorem bbc95 : BBC95 := by
  sorry

/-! ## Circuit characterizations (§5 corollaries and §1)

Readings (agreed):
* "V can be exactly represented by an n-qubit circuit over G" is
  `∃ m, RepresentsClean G n m V`: a circuit over G on n + m wires, m clean ancillas.
* "a single ancilla suffices" is `RepresentsClean G n 1 V`.
* "V can be exactly represented by an ancilla-free n-qubit circuit over G" is
  `RepresentsClean G n 0 V`: a circuit over G on the n wires alone, with m = 0 ancillas.
* The cited results E2 (`GrayCode`) and E3 (`BBC95`) (`Spec/Assumptions.lean`) are used in the
  proofs. They are proved as `gray_code` and `bbc95` above, so they are not hypotheses here.
-/

/- "A matrix V can be exactly represented by an n-qubit circuit over {X, CX, CCX, H⊗H} if
    and only if V ∈ U_{2ⁿ}(D). Moreover, a single ancilla always suffices to construct a
    circuit for V."
-/
-- n ≥ 1 is added to the single-ancilla part: for n = 0 it fails for V = −1 (FINDINGS.md, I10).
theorem cor_5_6 (n : ℕ)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨2, HH⟩} n m V) ↔
      V ∈ unitaryOver D n) ∧
    (1 ≤ n → (∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨2, HH⟩} n m V) →
      RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨2, HH⟩} n 1 V) := by
  sorry

/- "A matrix V can be exactly represented by an n-qubit circuit over {X, CX, CCX, H} if and
    only if V is a 2ⁿ-dimensional unitary matrix such that V = W/√2^q for some integer
    matrix W and some q ∈ ℕ. Moreover, a single ancilla always suffices to construct a
    circuit for V."
-/
theorem cor_5_11 (n : ℕ)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩} n m V) ↔
      (V ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ ∧
        ∃ (q : ℕ) (W : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
          (∀ i j, W i j ∈ Zint) ∧ V = (1 / (Real.sqrt 2 : ℂ) ^ q) • W)) ∧
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩} n m V) →
      RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩} n 1 V) := by
  sorry

/- "A matrix V can be exactly represented by an n-qubit quantum circuit over the gate set
    {X, CX, CCX, H, CH} if and only if V ∈ U_{2ⁿ}(D[√2]). Moreover, a single ancilla always
    suffices to construct a circuit for V."
-/
theorem cor_5_16 (n : ℕ)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩, ⟨2, CH⟩} n m V) ↔
      V ∈ unitaryOver DSqrt2 n) ∧
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩, ⟨2, CH⟩} n m V) →
      RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩, ⟨2, CH⟩} n 1 V) := by
  sorry

/- "A matrix V can be exactly represented by an n-qubit circuit over {X, CX, CCX, F} if and
    only if V ∈ U_{2ⁿ}(D[i√2]). Moreover, a single ancilla always suffices to construct a
    circuit for V."
-/
theorem cor_5_21 (n : ℕ)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, F⟩} n m V) ↔
      V ∈ unitaryOver DISqrt2 n) ∧
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, F⟩} n m V) →
      RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, F⟩} n 1 V) := by
  sorry

/- "Let n ≥ 4. A matrix V ∈ U_{2ⁿ}(D[i√2]) can be exactly represented by an ancilla-free
    n-qubit circuit over {X, CX, CCX, F} if and only if det V = 1."
-/
theorem cor_5_22 (n : ℕ) (hn : 4 ≤ n)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hV : V ∈ unitaryOver DISqrt2 n) :
    RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, F⟩} n 0 V ↔ V.det = 1 := by
  sorry

/- "A matrix V can be exactly represented by an n-qubit circuit over {X, CX, CCX, ωH, S} if
    and only if V ∈ U_{2ⁿ}(D[i]). Moreover, a single ancilla always suffices to construct a
    circuit for V."
-/
theorem cor_5_27 (n : ℕ)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, omegaH⟩, ⟨1, S⟩} n m V) ↔
      V ∈ unitaryOver DI n) ∧
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, omegaH⟩, ⟨1, S⟩} n m V) →
      RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, omegaH⟩, ⟨1, S⟩} n 1 V) := by
  sorry

/- "Let n ≥ 4. A matrix V ∈ U_{2ⁿ}(D[i]) can be exactly represented by an ancilla-free
    n-qubit circuit over {X, CX, CCX, ωH, S} if and only if det V = 1."
-/
theorem cor_5_28 (n : ℕ) (hn : 4 ≤ n)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hV : V ∈ unitaryOver DI n) :
    RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, omegaH⟩, ⟨1, S⟩} n 0 V ↔ V.det = 1 := by
  sorry

/- "A matrix V can be exactly represented by an n-qubit circuit over {X, CX, CCX, H, S} if
    and only if V is a 2ⁿ-dimensional unitary matrix such V = W/√2^q for some matrix W over
    ℤ[i] and some q ∈ ℕ. Moreover, a single ancilla always suffices to construct a circuit
    for V."
-/
theorem cor_5_31 (n : ℕ)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩, ⟨1, S⟩} n m V) ↔
      (V ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ ∧
        ∃ (q : ℕ) (W : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
          (∀ i j, W i j ∈ ZI) ∧ V = (1 / (Real.sqrt 2 : ℂ) ^ q) • W)) ∧
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩, ⟨1, S⟩} n m V) →
      RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩, ⟨1, S⟩} n 1 V) := by
  sorry

/- §1, Theorem: "A 2ⁿ × 2ⁿ unitary matrix V can be exactly represented by an n-qubit
    circuit over
      (i) {X, CX, CCX, H⊗H} if and only if V ∈ U_{2ⁿ}(ℤ[1/2]),
      (ii) {X, CX, CCX, H, CH} if and only if V ∈ U_{2ⁿ}(ℤ[1/√2]),
      (iii) {X, CX, CCX, F} if and only if V ∈ U_{2ⁿ}(ℤ[1/i√2]), and
      (iv) {X, CX, CCX, ωH, S} if and only if V ∈ U_{2ⁿ}(ℤ[1/2, i]),
    where ω = e^{iπ/4} and F ∝ √H. Moreover, in (i)-(iv), a single ancilla is sufficient."
-/
-- One theorem per item, each with its single-ancilla part. In (i), n ≥ 1 is added to the
-- single-ancilla part, as in Corollary 5.6 (FINDINGS.md, I10).
theorem thm_intro_i (n : ℕ)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨2, HH⟩} n m V) ↔
      V ∈ unitaryOver Zhalf n) ∧
    (1 ≤ n → (∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨2, HH⟩} n m V) →
      RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨2, HH⟩} n 1 V) := by
  sorry

theorem thm_intro_ii (n : ℕ)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩, ⟨2, CH⟩} n m V) ↔
      V ∈ unitaryOver ZinvSqrt2 n) ∧
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩, ⟨2, CH⟩} n m V) →
      RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩, ⟨2, CH⟩} n 1 V) := by
  sorry

theorem thm_intro_iii (n : ℕ)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, F⟩} n m V) ↔
      V ∈ unitaryOver ZinvISqrt2 n) ∧
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, F⟩} n m V) →
      RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, F⟩} n 1 V) := by
  sorry

theorem thm_intro_iv (n : ℕ)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, omegaH⟩, ⟨1, S⟩} n m V) ↔
      V ∈ unitaryOver ZhalfI n) ∧
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, omegaH⟩, ⟨1, S⟩} n m V) →
      RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, omegaH⟩, ⟨1, S⟩} n 1 V) := by
  sorry

/- §1, Corollary: "A 2ⁿ × 2ⁿ unitary matrix V can be exactly represented by an n-qubit
    circuit over
      (i) {X, CX, CCX, H} if and only if V = W/√2^q for some matrix W over ℤ and some
          q ∈ ℕ, and
      (ii) {X, CX, CCX, H, S} if and only if V = W/√2^q for some matrix W over ℤ[i] and
          some q ∈ ℕ.
    Moreover, in (i) and (ii), a single ancilla is sufficient."
-/
theorem cor_intro_i (n : ℕ)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩} n m V) ↔
      ∃ (q : ℕ) (W : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
        (∀ i j, W i j ∈ Zint) ∧ V = (1 / (Real.sqrt 2 : ℂ) ^ q) • W) ∧
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩} n m V) →
      RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩} n 1 V) := by
  sorry

theorem cor_intro_ii (n : ℕ)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩, ⟨1, S⟩} n m V) ↔
      ∃ (q : ℕ) (W : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
        (∀ i j, W i j ∈ ZI) ∧ V = (1 / (Real.sqrt 2 : ℂ) ^ q) • W) ∧
    ((∃ m, RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩, ⟨1, S⟩} n m V) →
      RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, H⟩, ⟨1, S⟩} n 1 V) := by
  sorry

/- §1, Corollary: "Let n ≥ 4. A 2ⁿ × 2ⁿ unitary matrix V can be exactly represented by an
    n-qubit ancilla-free circuit over
      (i) {X, CX, CCX, F} if and only if V ∈ U_{2ⁿ}(ℤ[1/i√2]) and det V = 1, and
      (ii) {X, CX, CCX, ωH, S} if and only if V ∈ U_{2ⁿ}(ℤ[1/2,i]) and det V = 1.
    In (i) and (ii), the requirement that det V = 1 can be dropped for n < 4."
-/
-- One theorem per item for n ≥ 4. The last sentence (n < 4) has no proof in the paper and does
-- not hold in every case (FINDINGS.md, I1 and P7): it holds for (i) with 1 ≤ n ≤ 3 and for
-- (ii) with n = 1, and fails for (ii) with n = 2, 3 and for n = 0. Those cases are stated after
-- these two.
theorem cor_intro_anc_free_i (n : ℕ) (hn : 4 ≤ n)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, F⟩} n 0 V ↔
      V ∈ unitaryOver ZinvISqrt2 n ∧ V.det = 1 := by
  sorry

theorem cor_intro_anc_free_ii (n : ℕ) (hn : 4 ≤ n)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, omegaH⟩, ⟨1, S⟩} n 0 V ↔
      V ∈ unitaryOver ZhalfI n ∧ V.det = 1 := by
  sorry

-- The last sentence, (i) with 1 ≤ n ≤ 3: the requirement det V = 1 is dropped.
theorem cor_intro_anc_free_i_small (n : ℕ) (hn1 : 1 ≤ n) (hn : n < 4)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, F⟩} n 0 V ↔
      V ∈ unitaryOver ZinvISqrt2 n := by
  sorry

-- The last sentence, (ii) with n = 1: the requirement det V = 1 is dropped.
theorem cor_intro_anc_free_ii_one (n : ℕ) (hn : n = 1)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, omegaH⟩, ⟨1, S⟩} n 0 V ↔
      V ∈ unitaryOver ZhalfI n := by
  sorry

-- The last sentence fails for (ii) with n = 2 and n = 3: diag(i, 1, …, 1) is a unitary over
-- ℤ[1/2,i] with no ancilla-free circuit (every gate on 2 or 3 wires has determinant ±1).
theorem cor_intro_anc_free_ii_counter (n : ℕ) (hn : n = 2 ∨ n = 3) :
    Matrix.diagonal (fun j : Fin (2 ^ n) => if (j : ℕ) = 0 then Complex.I else 1) ∈
        unitaryOver ZhalfI n ∧
      ¬ RepresentsClean {⟨1, X⟩, ⟨2, CX⟩, ⟨3, CCX⟩, ⟨1, omegaH⟩, ⟨1, S⟩} n 0
        (Matrix.diagonal (fun j : Fin (2 ^ n) => if (j : ℕ) = 0 then Complex.I else 1)) := by
  sorry
