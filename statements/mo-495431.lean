import Mathlib

/-!
# Infinitely many A4-quartic fields of prime square discriminant?

Source: https://mathoverflow.net/questions/495431
Credit: @petepp2

A quartic field `K` is an `A₄`-quartic field if the Galois group of its Galois closure is `A₄`.
Are there infinitely many such fields with discriminant `p²`, `p` prime?

Formalization note: among the transitive subgroups of `S₄` (`C₄, V₄, D₄, A₄, S₄`), those contained
in `A₄` (square discriminant) are `V₄` and `A₄`; a `V₄`-quartic field has quadratic subfields,
while the stabilizer `C₃` of a point is maximal in `A₄`. So a quartic field with discriminant
`p²` is an `A₄`-quartic field exactly when it has no intermediate field strictly between `ℚ`
and `K`, which is how we state it.
-/

namespace OMA.S_mo_495431

/-- MathOverflow 495431: infinitely many primes `p` occur as `√disc` of an `A₄`-quartic field. -/
theorem main : Set.Infinite {p : ℕ | p.Prime ∧ ∃ (K : Type) (_ : Field K) (_ : NumberField K),
    Module.finrank ℚ K = 4 ∧ NumberField.discr K = (p : ℤ) ^ 2 ∧
    ∀ L : IntermediateField ℚ K, L = ⊥ ∨ L = ⊤} := by
  sorry

end OMA.S_mo_495431
