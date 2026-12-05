import Mathlib

/-!
# Holomorphic foliation and Morse-Bott function
Source: https://mathoverflow.net/questions/332858

Here a foliation determined by `f` means the codimension-one foliation by the
connected components of regular levels, with the question being whether it can
extend as a regular holomorphic foliation across the critical set. We give a
counterexample on the complex manifold `ℂ × ℂ`. Its critical set is a singleton,
hence a compact zero-dimensional complex submanifold with full normal space.
The last clause rules out even a local nonzero holomorphic tangent field at the
critical point, a necessary condition for such a regular extension. It does not
rule out the singular holomorphic foliation defined by `df`.
-/
namespace OMA.S_mo_332858

abbrev E := ℂ × ℂ

theorem main :
    ∃ f : E → ℂ,
      Differentiable ℂ f ∧
      {p | fderiv ℂ f p = 0} = ({0} : Set E) ∧
      IsCompact ({0} : Set E) ∧
      DifferentiableAt ℂ (fderiv ℂ f) 0 ∧
      (∀ v : E, (∀ w : E, fderiv ℂ (fderiv ℂ f) 0 v w = 0) → v = 0) ∧
      ¬ ∃ (U : Set E) (V : E → E),
        IsOpen U ∧ 0 ∈ U ∧ DifferentiableOn ℂ V U ∧ V 0 ≠ 0 ∧
          ∀ p ∈ U, fderiv ℂ f p (V p) = 0 := by
  sorry

end OMA.S_mo_332858
