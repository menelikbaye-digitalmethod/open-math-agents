import Mathlib

/-!
# Banach spaces admitting no proper quasi-affinity

Source: https://mathoverflow.net/questions/171778
Credit: @MBMMurad

The question asks for examples of Banach spaces `X` satisfying: "(1) Every (continuous linear)
injective operator T : X → X with dense range is surjective. (2) X is isomorphic to its
hyperplanes." The asker notes that such a space must be non-separable and can have no infinite
dimensional separable complemented subspace, and that known examples satisfy one condition but
not the other; a comment adds that `ℓ_∞` fails (1). No answer has been posted.

Formalization notes:
* Real Banach spaces in `Type` (the question does not fix the scalars).
* A hyperplane is a closed subspace of codimension one, i.e. the kernel of a nonzero continuous
  linear functional. All hyperplanes of a Banach space are isomorphic to each other, so (2) says
  that `X` is isomorphic to `ker f` for some nonzero `f`.
* `main` is the existence of such a space.
-/

namespace OMA.S_mo_171778

/-- Some Banach space has no proper quasi-affinity and is isomorphic to its hyperplanes. -/
theorem main : ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X),
    (∀ T : X →L[ℝ] X, Function.Injective T → DenseRange T → Function.Surjective T) ∧
      ∃ f : X →L[ℝ] ℝ, f ≠ 0 ∧ Nonempty (X ≃L[ℝ] LinearMap.ker f.toLinearMap) := by
  sorry

end OMA.S_mo_171778
