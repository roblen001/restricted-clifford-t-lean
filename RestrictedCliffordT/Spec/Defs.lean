import RestrictedCliffordT.Spec.Rings
import RestrictedCliffordT.Spec.MultiLevel
import RestrictedCliffordT.Spec.Gates
import RestrictedCliffordT.Spec.Generators

/-!
# Definitions (human-reviewed)

Only the definitions needed to *state* the results in `Challenge.lean`. They are split
by section of the paper:

* `Spec/Rings.lean`: the rings of §3.1 (D, D[√2], D[i]) and ω.
* `Spec/MultiLevel.lean`: Definition 3.7 (multi-level matrices).
* `Spec/Gates.lean`: the gates of §4 (−1, i, H, X, H ⊗ H, ωH).
* `Spec/Generators.lean`: the generator sets of §5 (equations (2), (7), (10)).

This file only imports them, so that `Challenge.lean` and `Solution.lean` can import
all definitions at once.
-/
