import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Set.Card
import Mathlib.Data.Real.Basic

/-!
# Characterizing curves that bound strictly convex regions

Source: https://mathoverflow.net/questions/86597
Credit: @yhay81

The question asks whether closed plane curves whose translates and dilates meet the curve at
most twice are exactly the boundaries of strictly convex regions. The only comment gives the
hint "Strictly convex function has at most two zeros". That hint is stated here, for a real
function strictly convex on any (convex) set `s ⊆ ℝ`: the set of its zeros in `s` has at most
two elements (in particular it is finite).

Not stated here: the question itself (the characterization of curves bounding strictly convex
regions), and the asker's sketch of one direction.
-/

namespace OMA.S_mo_86597

/-- A function strictly convex on `s ⊆ ℝ` has at most two zeros in `s`. -/
theorem main :
    ∀ (s : Set ℝ) (f : ℝ → ℝ), StrictConvexOn ℝ s f → {x | x ∈ s ∧ f x = 0}.encard ≤ 2 := by
  sorry

end OMA.S_mo_86597
