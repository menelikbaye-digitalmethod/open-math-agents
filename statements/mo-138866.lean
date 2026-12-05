import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Finset.Max
import Mathlib.Data.Prod.Lex

/-!
# The minimum-distance version of Borsuk's problem in the plane
Every finite planar set can be partitioned into at most four parts so that
all distances between distinct points within each part exceed the original
minimum distance. The complex plane carries its Euclidean metric.
Source: https://mathoverflow.net/questions/138866
-/

namespace OMA.S_mo_138866

theorem main :
    ∀ (S : Finset ℂ) (d : ℝ), 0 < d →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ dist x y) →
      ∃ c : ℂ → Fin 4, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x = c y → d < dist x y := by sorry

end OMA.S_mo_138866
