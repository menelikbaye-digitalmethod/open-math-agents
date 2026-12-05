import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.Function

/-!
# A uniformly positive convex combination

Source: https://mathoverflow.net/questions/379138
Wang Ming, 2020. The question and subsequent discussion are CC BY-SA 4.0.

The functions are convex on the entire closed interval. No continuity at its
endpoints, differentiability or Lipschitz hypothesis is added. Their values
outside the interval are immaterial. The positive epsilon and strict maximum
inequality match the source, and the single coefficient must work at every
point. The source answer by katago discusses supporting lines; comments by
Denis Serre and Jason Gaitonde identify the connection with minimax theory.
-/

namespace OMA.S_mo_379138

theorem main :
    ∀ (f g : ℝ → ℝ) (ε : ℝ),
      ConvexOn ℝ (Set.Icc 0 1) f → ConvexOn ℝ (Set.Icc 0 1) g →
      0 < ε → (∀ x ∈ Set.Icc (0 : ℝ) 1, ε < max (f x) (g x)) →
      ∃ w ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        0 < w * f x + (1 - w) * g x := by
  sorry

end OMA.S_mo_379138
