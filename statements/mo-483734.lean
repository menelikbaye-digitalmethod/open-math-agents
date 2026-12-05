import Mathlib

/-!
# Chromatic number of the unit distance graph of ℝ^n

Source: https://mathoverflow.net/questions/483734
Credit: @jarrettbranch

The question: *Consider the graph whose vertices are the elements of ℝ^n with an edge between x and
y iff d(x,y)=1. ... It is obvious that these chromatic numbers are increasing with n, are they
strictly increasing? i.e. is χ(ℝ^n) < χ(ℝ^{n+1}) for each n?*

Conventions:
* `ℝ^n` is `EuclideanSpace ℝ (Fin n)` with its Euclidean distance. `unitDistanceGraph n` joins `x`
  and `y` when `dist x y = 1` (this already forces `x ≠ y`).
* `χ` is Mathlib's `SimpleGraph.chromaticNumber`, valued in `ℕ∞`. (Each `χ(ℝ^n)` is known to be
  finite.)
* `main` states the affirmative answer: `χ(ℝ^n) < χ(ℝ^(n+1))` for every `n ≥ 1`.
-/

namespace OMA.S_mo_483734

/-- The unit distance graph of `ℝ^n` (`SimpleGraph.fromRel` adds `x ≠ y`, which `dist x y = 1`
implies anyway, and symmetrizes the already symmetric relation). -/
def unitDistanceGraph (n : ℕ) : SimpleGraph (EuclideanSpace ℝ (Fin n)) :=
  SimpleGraph.fromRel (fun x y => dist x y = 1)

/-- The question of mo-483734, in the affirmative: the chromatic numbers of the unit distance graphs
of `ℝ^n` are strictly increasing. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    (unitDistanceGraph n).chromaticNumber < (unitDistanceGraph (n + 1)).chromaticNumber := by
  sorry

end OMA.S_mo_483734
