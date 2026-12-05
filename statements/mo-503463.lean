import Mathlib

/-!
# Finite generation of a cone with finitely many faces

Source: https://mathoverflow.net/questions/503463

The question asks whether a pointed convex cone with finitely many faces that equals
its algebraic double dual is finitely generated, in a vector space over a complete
ordered field.

`main` gives an affirmative answer. A disproof would give a cone satisfying the
three hypotheses that is not the conical hull of any finite set.

Formalization notes:
* The complete ordered scalar field is represented by the reals, as in the source.
  The real vector space has no topology or finite-dimensionality assumption.
* `PointedCone` models a cone containing zero and closed under addition and
  nonnegative scaling. The source's pointedness condition is the separate hypothesis
  excluding nonzero vectors whose negatives also belong to the cone.
* `PointedCone.IsFaceOf` is equivalent over the reals to the source's
  sum condition by `PointedCone.IsFaceOf.of_mem_of_add_mem_left` and
  `PointedCone.IsFaceOf.add_mem_iff_mem`.
* The double dual consists of the vectors on which every linear form nonnegative
  on the cone is also nonnegative. The conclusion uses Mathlib's conical hull.
-/

namespace OMA.S_mo_503463

theorem main : ∀ (V : Type*) [AddCommGroup V] [Module ℝ V] (C : PointedCone ℝ V),
    {F : PointedCone ℝ V | F.IsFaceOf C}.Finite →
    (∀ x : V, x ∈ C ↔ ∀ φ : V →ₗ[ℝ] ℝ, (∀ y ∈ C, 0 ≤ φ y) → 0 ≤ φ x) →
    (∀ x ∈ C, x ≠ 0 → -x ∉ C) →
    ∃ s : Finset V, PointedCone.hull ℝ (s : Set V) = C := by
  sorry

end OMA.S_mo_503463
