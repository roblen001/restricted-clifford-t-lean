import RestrictedCliffordT.Spec.Rings
import RestrictedCliffordT.Spec.MultiLevel
import RestrictedCliffordT.Spec.Gates
import RestrictedCliffordT.Spec.Generators

/-!
# Definitions (human-reviewed)

Only the definitions needed to *state* the results in `Challenge.lean`. They are split
by section of the paper:

* `Spec/Rings.lean`: the rings of §3.1 (D).
* `Spec/MultiLevel.lean`: Definition 3.7 (multi-level matrices).
* `Spec/Gates.lean`: the gates of §4 (−1, H, X, H ⊗ H).
* `Spec/Generators.lean`: the generator sets of §5 (equation (2)).

This file only imports them, so that `Challenge.lean` and `Solution.lean` can import
all definitions at once.
-/
