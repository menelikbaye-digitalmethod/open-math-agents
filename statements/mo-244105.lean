import Mathlib

/-!
# MathOverflow 244105: Is every bijective analytic map bi-analytic?

Source: https://mathoverflow.net/questions/244105
Credit: @YevhenDiachenko0

The post: `E`, `F` complex Banach spaces, `U ⊂ E` and `V ⊂ F` open subsets, `f : U → V` analytic
and bijective; is the inverse `V → U` analytic? Stated in the direction of the question (yes).
`f` is a total function `E → F` that is analytic at every point of `U` (`AnalyticOnNhd`) and maps
`U` bijectively onto `V` (`Set.BijOn`); the inverse is a total `g : F → E`, analytic at every point
of `V`, with `g (f x) = x` on `U`. As in the post, `U` and `V` are arbitrary open sets: they are
not assumed connected, and `E`, `F` are not assumed finite-dimensional.
-/

namespace OMA.S_mo_244105

theorem main :
    ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      (U : Set E) (V : Set F) (f : E → F),
      IsOpen U → IsOpen V → AnalyticOnNhd ℂ f U → Set.BijOn f U V →
      ∃ g : F → E, AnalyticOnNhd ℂ g V ∧ ∀ x ∈ U, g (f x) = x := by
  sorry

end OMA.S_mo_244105
