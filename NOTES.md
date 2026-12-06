# Notes

Changes from the paper that we agreed on, proofs the paper omits that we wrote ourselves, and problems we found in the paper.

## Deviations from the paper

- **Indexing: [n] is encoded as `Fin n`.** The paper writes [n] = {1, …, n} (§3.1). Lean uses `Fin n` = {0, …, n−1}, so paper index k is Lean index k−1. This is only a relabelling, and no statement depends on the labels: "distinct elements of [n]" becomes "distinct elements of `Fin n`". We chose `Fin n` because Mathlib's matrices and concrete matrix notation are built on it. (Agreed 2026-12-01.)
- **Lemma 5.9: Lemma 5.7 is not used in the induction step.** The paper's induction step uses Lemma 5.7 twice: to say that all √2-denominator exponents of the first column v are odd, and to say that V″ has odd least √2-denominator exponent. Neither is needed.
  - Lemma 5.8 only needs v = u/√2^q for one odd q, and the first column of V = W/√2^q gives that directly.
  - The induction hypothesis only needs V″ = W″/√2^{q″} for one odd q″. The Lean proof gets it by tracking the exponent: the step multiplies V only by matrices with entries in D (products of generators from (2), and the conjugate transpose of one such product), and each multiplication changes the exponent by an even number.

  The Lean proof uses Lemma 5.7 only in the base case n = 1. (Agreed 2026-12-03.)
- **Corollary 4.5, Propositions 4.6, 4.8 and 4.9 on 0 qubits: direct circuits for the phase generators.** The paper builds every generator with Corollary 4.3, which needs at least one control wire beyond the qubits W acts on (see the Corollary 4.3 issue below, which also covers the 1-qubit cases). On 0 qubits the only generators are the phases (−1)_[a] = [−1] and i_[a] = [i], and the paper does not say how to build them. With one clean ancilla, the circuit must apply −I or iI to that single wire. The Lean proofs use:
  - −I = ZXZX, with Z = HXH for Corollary 4.5 and Proposition 4.8, and Z = F⁶XF² for Proposition 4.9 (which follows from the paper's identity F⁶·CX·F² = CZ);
  - iI = XSXS for Proposition 4.6, and so also for Corollary 4.7.

  The statements are the paper's; only these proof steps are ours. (Agreed 2026-12-06.)

## Omitted proofs, written by us

The paper states these results without proofs, or only says they are similar to earlier ones. Our proofs follow the earlier proofs the paper points to; where a detail had to differ, it is listed.

- **Lemma 5.14 and Theorem 5.15.** The paper says these "are established like the corresponding ones in the previous section" (Lemma 5.4 and Theorem 5.5) and omits the proofs. We wrote them with the same structure: induction on lde_√2 for Lemma 5.14, and the column recursion for Theorem 5.15. Two details differ from Lemma 5.4:
  - **Base case.** Lemma 5.4 argues "v is a unit vector in ℤⁿ. Hence v = ±e_j", which works because a nonzero integer has square at least 1. That fails in ℤ[√2], where nonzero elements can be small (for example (√2 − 1)² ≈ 0.17). Our proof writes u_k = x_k + y_k√2 and uses that √2 is irrational to split Σu_k² = 1 into Σ(x_k² + 2y_k²) = 1 and Σx_ky_k = 0. That forces every y_k = 0 and exactly one x_k = ±1, so v = ±e_{j′}.
  - **No case split on the dimension.** Lemma 5.4 first treats n < 4 separately (Lemma 5.1), because Lemma 5.3 needs n ≥ 4 to find four odd entries. Lemma 5.13 only pairs two entries and has no dimension hypothesis, so our proof of Lemma 5.14 handles every n the same way and needs no analogue of Lemma 5.1.

  (Agreed 2026-12-02.)
- **Lemma 5.19 and Theorem 5.20.** The paper states them without proofs. We wrote them with the same structure as Lemma 5.4 and Theorem 5.5: induction on lde_{i√2} for Lemma 5.19, and the column recursion for Theorem 5.20. Two details differ from Lemma 5.4:
  - **Base case.** Writing u_k = x_k + y_k i√2, the unit condition is Σ(x_k² + 2y_k²) = 1. That forces every y_k = 0 and exactly one x_k = ±1, so v = ±e_{j′}, which (−1)_[j′] and X_[j,j′] reduce to e_j. Unlike Lemma 5.14, this needs no irrationality argument: x_k and y_k√2 are the real and imaginary parts of u_k.
  - **No case split on the dimension**, for the same reason as in Lemma 5.14: Lemma 5.18 only pairs two entries.

  (Agreed 2026-12-03.)
- **Lemma 5.25 and Theorem 5.26.** The paper says "We reason as in the previous cases" and gives no proofs. We wrote them with the same structure as Lemma 5.4 and Theorem 5.5: induction on lde_{(1+i)} for Lemma 5.25, and the column recursion for Theorem 5.26. Two details differ from Lemma 5.4:
  - **Base case.** A unit vector in ℤ[i]ⁿ is i^m e_{j′} for some m ∈ {0, 1, 2, 3}, not just ±e_{j′}: its single nonzero entry can be 1, i, −1 or −i. Writing u_k = x_k + y_k i, the unit condition Σ(x_k² + y_k²) = 1 forces exactly one (x_k, y_k) ∈ {(±1, 0), (0, ±1)}. The generator set (10) contains no (−1)_[a], so the phase is removed with i_[j′] applied 3m times (i^{3m} · i^m = 1), followed by X_[j,j′].
  - **No case split on the dimension**, for the same reason as in Lemma 5.14: Lemma 5.24 only pairs two entries.

  (Agreed 2026-12-02.)
- **Lemma 5.29.** The paper's proof is "Similar to the proof of Lemma 5.7." We followed Lemma 5.7's argument. Suppose q < q′ are √2-denominator exponents of V with different parity, so q′ = q + 2m + 1. For an entry V_ij ≠ 0, a = √2^q V_ij is a nonzero element of ℤ[i], and √2^{q′} V_ij = 2^m √2 · a. That cannot be in ℤ[i] (see the issue on "√2 ∉ ℤ[i]" below), so q and q′ have the same parity. Theorem 5.30's proof does not use Lemma 5.29; we prove it because the paper states it. (Agreed 2026-12-03.)
- **Corollaries 5.6, 5.11, 5.16, 5.21, 5.27 and 5.31, and the §1 statements.** The paper gives no proofs. In §5.1 it says only "This, together with Prop 4.4 establishes our characterization", and later sections say "As in the previous cases". Our proofs have two directions.
  - **Circuit ⇒ matrix.** The paper's argument is one sentence: the gates "have entries in D", so any circuit "must represent a unitary matrix over D". We made it precise. A circuit's matrix is a product of gates placed on wires. Placing a gate keeps its entries in the ring, and so does a product. The matrix V that a circuit represents with clean ancillas is a block of the circuit's matrix (the rows and columns where every ancilla is 0), so V's entries are in the ring too. For Corollaries 5.11 and 5.31 the gate H has entries in (1/√2)·ℤ, so we track the form (1/√2)^q · W, with W over ℤ or ℤ[i], through products and placement.
  - **Matrix ⇒ circuit.** Theorem 5.x gives generators G₁, …, G_k from the section's generator set with G₁⋯G_k·V = I, so V = G_k⁻¹⋯G₁⁻¹. The §4 propositions give a circuit for each generator, not for its inverse. The paper never mentions this step. We use that every generator has finite order (g^(e+1) = I), so g⁻¹ = g^e is a product of copies of g:
    - X_[a,b], (−1)_[a], (H⊗H)_[a,b,c,d], H_[a,b] and (I⊗H)-type generators have order 2;
    - i_[a] has order 4;
    - ω-phase generators such as (ωH)_[a,b] have order 8;
    - F_[a,b] has order 24.

    Circuits that each use one clean ancilla compose into a circuit for the product that uses the same ancilla, because each circuit returns the ancilla to |0⟩. Where a §4 proposition needs no ancilla, we add an idle one.
  - **The §1 statements** follow from the corollaries once the rings are identified: ℤ[1/2] = D, ℤ[1/√2] = D[√2], ℤ[1/(i√2)] = D[i√2] and ℤ[1/2, i] = D[i]. The paper states these in §1 ("we wrote D for the ring ℤ[1/2] so that the rings ℤ[1/√2], ℤ[1/i√2], ℤ[1/2,i] … are denoted by D[√2], D[i√2], D[i]"). We prove each equality.

  (Agreed 2026-12-06.)

## Issues found in the paper

- **Def 3.7: the indices a₁, …, a_n must be distinct.** The paper only says a₁, …, a_n ∈ [n']. If two of them are equal, the defining formula is ambiguous, because one j matches two different j′. The result also need not be unitary, although the definition calls it "the n′ × n′ unitary matrix". In Lean, a is an injective map `Fin n ↪ Fin n'`, which also implies the paper's n ≤ n′. The generator set (2) and Theorem 5.5 are unaffected, because (2) already requires distinct indices. (Agreed 2026-12-01.)
- **Proposition 4.2, proof: the circuit for n > 1 does not work when m = 0.** The proof's circuit is CⁿX (the n controls onto the clean ancilla), then CW (the ancilla controlling W's m wires), then CⁿX again, and it says "each gate on the right has at least one dirty ancilla available for use".
  - **Why it fails for m = 0.** Each CⁿX uses the n controls and the ancilla, so its dirty ancilla has to be one of W's m wires. When m = 0, W is a 1 × 1 unitary, i.e. a phase λ, and CW = diag(1, λ) acts on one wire, so no wire is left over. For n ≥ 3, a CⁿX that may use only its own n + 1 wires cannot be built from X, CX and CCX. On four or more wires each of these gates permutes the basis states evenly, while CⁿX swaps just two of them. Every use of Proposition 4.2 in the paper has m ≥ 1.
  - **The statement still holds for m = 0, with a different circuit.** For n = 1 the paper's argument applies: CW with the clean ancilla serving as its dirty ancilla. For n ≥ 2, on the data wires 1, …, n and the clean ancilla, use U₁ U₂ U₁ P U₁ U₂ U₁, where:
    - U₁ = Cⁿ⁻¹X with controls data wires 1, …, n − 1 and target the ancilla. Data wire n is free to be its dirty ancilla, so E3 ([BBC95]) builds it over {X, CX, CCX}.
    - U₂ = CCX with controls the ancilla and data wire n, and target data wire 1. CCX is in the gate set.
    - P = CW on the ancilla. By the hypothesis it can be built with at most one dirty ancilla, and any other wire can serve.
  - **Why the circuit is correct.** Start from |x⟩|0⟩.
    - The first U₁ sets the ancilla to x₁⋯x_{n−1}.
    - U₂ flips x₁ exactly when x₁⋯x_n = 1, turning it to 0. Call the new bit x₁′ = x₁ ⊕ x₁⋯x_n.
    - The second U₁ adds x₁′x₂⋯x_{n−1} to the ancilla. This leaves the ancilla equal to x₂⋯x_{n−1}(x₁ ⊕ x₁′) = x₁x₂⋯x_n.
    - P multiplies by λ exactly when the ancilla is 1.
    - Each Uᵢ is its own inverse, so the last three gates undo the first three, and the result is λ^{x₁⋯x_n}|x⟩|0⟩ = (CⁿW|x⟩)|0⟩.

    Before formalizing, we checked the circuit numerically on every basis state for n = 2, …, 10.
  - **In Lean.** Proposition 4.2 is stated as in the paper, for every m. The case m = 0 is proved with the circuit above and the case m ≥ 1 with the paper's circuit. (Agreed 2026-12-05.)
- **Corollary 4.3: false when W_[a₁,…,a_{2^m}] is only 2^m × 2^m.** The statement does not say how big the multi-level matrix W_[a] is. The proof writes W_[a] = V†(CⁿW)V with V a 2^{n+m}-dimensional permutation matrix and applies Proposition 4.2, which needs n ≥ 1. So it only covers W_[a] of size 2^{n+m} with n ≥ 1.
  - **The case n = 0 can fail.** Take m = 1, W = H, and 𝒢 = {CH ⊗ I as a single 3-qubit gate}.
    - The hypothesis holds: CH is represented with one dirty ancilla, by that gate itself.
    - The conclusion fails: H_[1,2] = H on one qubit, with at most one clean ancilla, would be a circuit on at most 2 wires. Only X and CX fit there, so the circuit is a permutation matrix, and its entries (0 and 1) cannot give H's entries 1/√2.
  - **The paper's results are not affected.** Propositions 4.4–4.9 do use the case n = 0, for example (H⊗H)_[a,b,c,d] on two qubits, and (−1)_[a] (via Z), X_[a,b], i_[a] (via S), ωH_[a,b] and F_[a,b] on one qubit. For their concrete gate sets these cases have direct circuits:
    - (H⊗H)_[a,b,c,d] is a permutation, then the gate H⊗H, then a permutation. The clean ancilla serves as Proposition 4.1's dirty ancilla.
    - Z on one qubit, with one clean ancilla, is (H⊗H) X (H⊗H) on the qubit and the ancilla.
    - X_[a,b], i_[a], ωH_[a,b] and F_[a,b] on one qubit are X, S, ωH or F, conjugated by X if needed.
  - **In Lean.** Corollary 4.3 is stated for W_[a] of size 2^{n+m} with n ≥ 1, as its proof uses it. Propositions 4.4–4.9 handle the case n = 0 with the direct circuits above. (Agreed 2026-12-05.)
- **Proposition 4.4: false for (−1)_[a] on 0 qubits.** The statement does not say how many qubits the matrices act on. On 0 qubits, (−1)_[a] is the 1 × 1 matrix [−1]. This is the counterexample in the Corollary 5.6 entry below: with at most one clean ancilla the circuit is a single wire, the only gate of {X, CX, CCX, H⊗H} that fits there is X, and neither I nor X sends |0⟩ to −|0⟩.
  - **The other generators are not affected.** X_[a,b] needs at least 1 qubit and (H⊗H)_[a,b,c,d] at least 2.
  - **Propositions 4.6, 4.8 and 4.9 are not affected.** Their gate sets reach −1 on one wire.
  - **In Lean.** Proposition 4.4 is stated for N ≥ 1 qubits. (Agreed 2026-12-05.)
- **Proposition 4.6, proof: the CS circuit as drawn gives CS†.** The circuit uses the dirty ancilla as its third wire. In time order, the gates on that wire are S†, X (controlled by the first two wires), ωH, X (controlled), (ωH)†, S, X (controlled), with S = diag(1, i) and ω = e^{iπ/4} as in the paper. This circuit equals CS† ⊗ I = diag(1, 1, 1, −i) ⊗ I, not CS ⊗ I.
  - **The fix.** Swapping S and S† (S first, S† after (ωH)†) gives exactly CS ⊗ I. Applying the printed circuit three times also works, since (CS†)³ = CS. Swapping only ωH and (ωH)† does not work. We checked all of this numerically on every basis state.
  - **The paper's results are not affected.** The corrected circuit uses the same gates.
  - **In Lean.** Proposition 4.6 is stated as in the paper and proved with the circuit with S and S† swapped. (Agreed 2026-12-05.)
- **Proposition 4.9, proof: "(ZXF)^2" is missing "= I".** The proof reads "by first noting that (ZXF)^2 and X(ZXF)X(ZXF)X = ZXF". The appendix lemma on the two-level ZXF gate states both facts in full: (ZXF)² = I and X(ZXF)X(ZXF)X = ZXF. We checked both numerically. The Lean proof doesn't use them: it verifies the paper's CF circuit directly. (Agreed 2026-12-06.)
- **Lemma 5.3, proof: "q > 1" should be q ≥ 1, and q should be lde₂(v).** The proof begins "Write v as v = u/2^q where u ∈ ℤⁿ and q > 1". This has two problems.
  - **q > 1 leaves out lde₂(v) = 1.** The lemma's hypothesis lde₂(v) > 0 allows lde₂(v) = 1, which "q > 1" excludes. For example, v = (½, ½, ½, ½) is a unit vector over D with lde₂(v) = 1. The argument itself works for q = 1, since 4¹ ≡ 0 (mod 4).
  - **q is never tied to lde₂(v).** Neither eq. (3) nor Def 3.8 makes q the least exponent, and unlike Lemma 5.1's proof ("q = lde₂(v)"), Lemma 5.3's proof doesn't say so either. The argument shows that q − 1 is an exponent of v′, which gives lde₂(v′) < lde₂(v) only when q = lde₂(v). For example, writing v = (½, ½, ½, ½) as (2, 2, 2, 2)/2² gives no odd entries, so no generators are applied, and lde₂(v′) = lde₂(v) = 1.
  - The Lean proof takes q = lde₂(v) ≥ 1. (Agreed 2026-12-02.)
- **Lemma 5.8, proof: the X gates in the base case.** The paper writes "X_[0,j] X_[1,j′] (−1)^{m_j}_[j] (−1)^{m_{j′}}_[j′] v = (1/√2)(1, 1, 0, …, 0)ᵀ". This has three problems.
  - **The indices are 0-based.** The paper's indices start at 1 ([n] = {1, …, n}, §3.1), so this should be X_[1,j] X_[2,j′].
  - **X_[a,a] is not a generator.** If j = 1 or j′ = 2, the formula uses X_[1,1] or X_[2,2]. Generator set (5) requires distinct indices.
  - **The first swap can move the other entry.** If j = 2 and j′ ≠ 1, the first swap X_[2,j′] moves the j-entry to position j′ before X_[1,j] acts. For example, v = (0, 1, 1)/√2 becomes (1, 0, 1)/√2.
  - The Lean proof first moves j to position 1, with no gate if j = 1. It then moves the j′-entry from wherever it is now to position 2, with no gate if it is already there. (Agreed 2026-12-03.)
- **Lemma 5.8, proof: "Σ u_k² = 2^q = 4^{q′}" is false.** q is odd, so 2^q is not a power of 4. The phrase seems to be carried over from Lemma 5.3, where Σ u_k² = 4^q. The step only needs 4 ∣ 2^q, which holds for q ≥ 2. Odd squares are ≡ 1 (mod 4) and even squares are ≡ 0 (mod 4), so the number of odd u_k is ≡ Σ u_k² ≡ 0 (mod 4), which is the paper's next claim. The Lean proof uses 4 ∣ 2^q. (Agreed 2026-12-03.)
- **Lemma 5.9, proof: the unit condition does not give "one additional ±(1/√2) entry".** After Lemma 5.8 makes the first column of GV equal to (1, 1, 0, …, 0)/√2, the proof says "It can then be observed from the unit condition on u₁ and u₂, that they each have one additional ±(1/√2) entry, and are 0 everywhere else."
  - **The unit and orthogonality conditions don't imply this.** For example, A = (I₃ ⊗ H)(1 ⊕ (H ⊗ H) ⊕ 1) is a 6 × 6 unitary of the form W/√2³ with W an integer matrix. Its first column is (1, 1, 0, 0, 0, 0)/√2, but its first row is (1/√2, 1/√8, 1/√8, 1/√8, 1/√8, 0). In odd dimension no such matrix exists (that is what the lemma proves), so the claim is never false there, but the reason the paper gives does not prove it.
  - **How the Lean proof fills the gap.** It keeps the paper's induction on n and adds one step after Lemma 5.8. Take the first row of GV without its first entry and multiply it by √2. This is a unit vector over D: its entries are integers divided by √2^{q′−1} with q′ − 1 even, and its squared length is 2(1 − ½) = 1. By Lemma 5.4, generators K acting on the last n − 1 indices turn it into the first basis vector. Multiplying GV on the right by K† leaves the first column unchanged, so GVK† has first row and first column both equal to (1, 1, 0, …, 0)/√2. Orthogonality of the first column to the others then makes the second row 0 after its first two entries.
  - **The rest follows the paper.** The lower right block is the paper's V″: it is unitary, has odd dimension n − 2, and has the form W″/√2^{q″} with q″ odd, which contradicts the induction hypothesis. The new step replaces the paper's (−1)^m_[2] X_[2,j]. (Agreed 2026-12-03.)
- **Lemma 5.9, proof: for n = 1, "V = 1" should be V = ±1.** The proof says "If n = 1, then the only possibility is V = 1". A 1 × 1 unitary V = W/√2^q with W an integer matrix is a real number of absolute value 1, so V = 1 or V = −1. The argument works for both: √2⁰V = ±1 is an integer, so 0 is a √2-denominator exponent of V, and by Lemma 5.7 every √2-denominator exponent of V is even. The Lean proof covers V = ±1. (Agreed 2026-12-03.)
- **Lemma 5.12, proof: "(mod 2)" should be "(mod √2)".** The statement says that if u₁ ≡ u₂ (mod 2), then H(u₁, u₂)ᵀ = (u₁′, u₂′)ᵀ with u₁′ ≡ u₂′ ≡ 0 (mod √2). The proof instead ends with "for some u₁′ ≡ u₂′ ≡ 0 (mod 2)". That is false: u₁ = u₂ = 1 gives H(1, 1)ᵀ = (√2, 0)ᵀ, and √2 ≢ 0 (mod 2), since √2 = 2t would need t = 1/√2 ∉ ℤ[√2]. The statement's "mod √2" is correct, and the Lean proof proves the statement as written. (Agreed 2026-12-02.)
- **Lemma 5.13, proof: q is not tied to lde_√2(v).** The proof begins "Write v as v = u/√2^q where u ∈ ℤ[√2] and q > 0", without saying q = lde_√2(v); this is the same gap as in Lemma 5.3. The argument shows that q − 1 is a √2-denominator exponent of v′, which lowers lde_√2 only when q = lde_√2(v). For example, v = (1, 1)/√2 has lde_√2(v) = 1. Written instead with q = 2 as v = (√2, √2)/√2², every entry has even first coordinate, so no pairs are formed, no generators are applied, and lde_√2 does not decrease. The Lean proof takes q = lde_√2(v). (Agreed 2026-12-02.)
- **Lemma 5.13, proof: the scope of Σ in the displayed equation.** The paper writes "2^q = Σ x_j² + 2y_j² + x_jy_j2√2". As typeset, the Σ covers only x_j². What is meant is 2^q = Σ_j (x_j² + 2y_j² + 2√2·x_jy_j), and the Lean proof uses that. (Agreed 2026-12-02.)
- **Lemma 5.18, proof: "(−2)^q = Σ u_j†u_j" should be 2^q.** From v = u/(i√2)^q and v†v = 1 we get Σ u_j†u_j = ((i√2)^q)†(i√2)^q = 2^q, since (i√2)†(i√2) = 2. The paper's (−2)^q = (i√2)^{2q} leaves out the complex conjugate. The argument only uses that the sum is ≡ 0 (mod 2), which holds either way. The Lean proof uses 2^q. (Agreed 2026-12-03.)
- **Lemma 5.18, proof: q is not tied to lde_{i√2}(v).** The proof begins "Write v as v = u/i√2^q where u ∈ ℤ[i√2] and q > 0", without saying q = lde_{i√2}(v); this is the same gap as in Lemmas 5.3 and 5.13. The argument shows that q − 1 is an i√2-denominator exponent of v′, which lowers lde_{i√2} only when q = lde_{i√2}(v). For example, v = (1, 1)/(i√2) has lde_{i√2}(v) = 1. Written instead with q = 2 as v = (i√2, i√2)/(i√2)², every entry has u_j†u_j = 2 ≡ 0 (mod 2), so no pairs are formed, no generators are applied, and lde_{i√2} does not decrease. The Lean proof takes q = lde_{i√2}(v). (Agreed 2026-12-03.)
- **Lemma 5.23, proof: "u₁, u₂ ∈ ℤ" should be ℤ[i].** The proof says "Hence, given u₁, u₂ ∈ ℤ such that u₁² ≡ u₂² ≡ 1 (mod 2), we can find m₁ and m₂ …", but the lemma is about u₁, u₂ ∈ ℤ[i]. The Lean lemma follows the statement (ℤ[i]). (Agreed 2026-12-02.)
- **Lemma 5.24, proof: "q > 1" should be q ≥ 1, and q should be lde_{(1+i)}(v).** The proof begins "Write v as v = u/(1+i)^q where u ∈ ℤ[i] and q > 1". These are the same two problems as in Lemma 5.3.
  - **q > 1 leaves out lde_{(1+i)}(v) = 1.** The lemma's hypothesis lde_{(1+i)}(v) > 0 allows lde_{(1+i)}(v) = 1. For example, v = (1, 1)/(1+i) is a unit vector over D[i] with lde_{(1+i)}(v) = 1. The argument works for q = 1, since Σu_j†u_j = 2^q is still even.
  - **q is never tied to lde_{(1+i)}(v).** The argument shows that q − 1 is an exponent of v′, which lowers lde_{(1+i)} only when q = lde_{(1+i)}(v).
  - The Lean proof takes q = lde_{(1+i)}(v) ≥ 1. (Agreed 2026-12-02.)
- **§5.4 and Lemma 5.29: "√2 ∉ ℤ[i]" is not enough.** §5.4 says that, for the √2-denominator exponents of form (12), "we make use of the fact that √2 ∉ ℤ[i]", and Lemma 5.29's proof refers to Lemma 5.7, which ends "since V ≠ 0 and √2 ∉ ℤ". The argument needs more: that 2^m √2 · a ∉ ℤ[i] for every nonzero a ∈ ℤ[i]. That does not follow from √2 ∉ ℤ[i] alone; compare ½ ∉ ℤ while ½ · 2 ∈ ℤ. It does follow from √2 being irrational: if 2^m √2 (x + yi) = c + di with x ≠ 0, then √2 = c/(2^m x) is rational, and similarly with y. The Lean proof uses the irrationality of √2. Lemma 5.7 has the same gap with ℤ in place of ℤ[i]. (Agreed 2026-12-03.)
- **Corollary 5.6 and §1 Theorem* (i): "a single ancilla always suffices" is false for n = 0.** For n = 0, U₁(D) = {[1], [−1]}. With one ancilla the circuit has a single wire, and the only gate of {X, CX, CCX, H⊗H} that fits on one wire is X, so the circuit's matrix is I or X. Neither sends |0⟩ to −|0⟩, so V = [−1] has no circuit with one ancilla.
  - **Where the paper's proof stops.** The single-ancilla construction goes through Corollary 4.3, which uses Proposition 4.2 with n ≥ 1 controls, so it only builds matrices on at least one qubit. The paper never considers n = 0, and its statements never exclude it.
  - **The characterization itself still holds for n = 0.** V = [−1] is exactly represented with two clean ancillas: X₀ (H⊗H) X₀ (H⊗H) X₀ sends |00⟩ to −|00⟩.
  - **The other corollaries are not affected.** For n = 0 their gate sets reach every allowed phase on one wire: XHXHX = diag(−1, 1) for Corollaries 5.11, 5.16 and 5.31, F²XF² = diag(−1, 1) for Corollary 5.21, and powers of XSX for Corollary 5.27.
  - The Lean statements of Corollary 5.6 and Theorem* (i) add n ≥ 1 only to the "single ancilla" part. The "if and only if" is stated for every n, and its n = 0 case is proved with the two-ancilla circuit, which the paper does not give. (Agreed 2026-12-04.)
