import RestrictedCliffordT.Spec.Rings
import RestrictedCliffordT.Spec.MultiLevel
import RestrictedCliffordT.Spec.Gates
import RestrictedCliffordT.Spec.Generators
import RestrictedCliffordT.Spec.Circuits
import RestrictedCliffordT.Spec.Assumptions

/-!
# Definitions (human-reviewed)

Only the definitions needed to *state* the results in `Challenge.lean`. They are split
by section of the paper:

* `Spec/Rings.lean`: the rings of §3.1 (D, D[√2], D[i]) and ω.
* `Spec/MultiLevel.lean`: Definition 3.7 (multi-level matrices).
* `Spec/Gates.lean`: the gates of §4 (−1, i, H, X, F, S, H ⊗ H, ωH, CH, CX, CCX, CⁿG).
* `Spec/Generators.lean`: the generator sets of §5 (equations (2), (5), (7), (9), (10), (13)).
* `Spec/Circuits.lean`: circuits, clean and dirty ancillas (§4), U_{2ⁿ}(R) (§1).
* `Spec/Assumptions.lean`: results cited from other papers (E1 [GS13], E2 Gray codes,
  E3 [BBC95]).

This file only imports them, so that `Challenge.lean` and `Solution.lean` can import
all definitions at once.
-/
