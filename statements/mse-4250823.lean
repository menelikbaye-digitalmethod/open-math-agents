import Mathlib

/-!
# Boundedness and the Euler characteristic in the derived category

Source: https://math.stackexchange.com/questions/4250823

The question asks why bounded derived categories are useful even when unbounded
resolutions exist. Bounded cohomology guarantees that the usual alternating
dimension sum is finite, whereas in the unbounded derived category this sum
can fail to exist even when every cohomology group is one-dimensional.
-/

open CategoryTheory

namespace OMA.S_mse_4250823

noncomputable def eulerTerm [HasDerivedCategory (ModuleCat.{0} ℚ)]
    (X : DerivedCategory (ModuleCat.{0} ℚ)) (i : ℤ) : ℤ :=
  (Int.negOnePow i : ℤ) *
    (Module.finrank ℚ ((DerivedCategory.homologyFunctor (ModuleCat.{0} ℚ) i).obj X) : ℤ)

theorem main : ∀ [HasDerivedCategory (ModuleCat.{0} ℚ)],
    (∀ X : DerivedCategory (ModuleCat.{0} ℚ),
      (∃ a b : ℤ, ∀ i : ℤ, i ∉ Set.Icc a b →
        Limits.IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} ℚ) i).obj X)) →
      Summable (eulerTerm X)) ∧
    (∃ X : DerivedCategory (ModuleCat.{0} ℚ),
      (∀ i : ℤ, Nonempty
        ((DerivedCategory.homologyFunctor (ModuleCat.{0} ℚ) i).obj X ≅ ModuleCat.of ℚ ℚ)) ∧
      ¬ Summable (eulerTerm X)) := by
  sorry

end OMA.S_mse_4250823
