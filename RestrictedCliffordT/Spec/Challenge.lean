import RestrictedCliffordT.Spec.Defs

/-!
# Challenge (human-reviewed)

The main results of the paper, stated with `sorry` as proofs. This is the challenge
file for `lake comparator` (see `comparator.json`). `RestrictedCliffordT/Solution.lean`
restates each theorem under the same name and proves it. The comparator checks that
the two statements are identical, that the proof uses only the permitted axioms, and
that the kernel accepts it.

The comparator does not check that these statements say what the paper says. That
check is done by a human reading this file and `Defs.lean`.

Do not import this file together with `Solution.lean`, because both declare the same
theorem names.
-/
