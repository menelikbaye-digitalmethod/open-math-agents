import Mathlib

/-!
# Two red points at unit distance and one more red point between them

Source: https://mathoverflow.net/questions/506774
Credit: @jarrettbranch

The question: *Is there an n such that for every 100-coloring of ℝ^n there are three collinear,
identically colored points, a,b,c, such that the distance of a and c is exactly 1, and b is between
them?* (The asker notes that 100 stands for any fixed number of colors `r`, and that the question
asks for `n` given `r = 100`.)

Conventions:
* `ℝ^n` is `EuclideanSpace ℝ (Fin n)`, and a 100-coloring is a map to `Fin 100`.
* "Three collinear points with `b` between `a` and `c`" is `b ∈ openSegment ℝ a c`, i.e. `b` is
  strictly between them (otherwise `b = a` would reduce the question to a monochromatic unit
  distance pair). `dist a c = 1` forces `a ≠ c`.
* `main` states the affirmative answer.
-/

namespace OMA.S_mo_506774

/-- The question of mo-506774, in the affirmative: for some `n`, every 100-coloring of `ℝ^n`
contains monochromatic `a, b, c` with `dist a c = 1` and `b` strictly between `a` and `c`. -/
theorem main : ∃ n : ℕ, ∀ f : EuclideanSpace ℝ (Fin n) → Fin 100, ∃ a b c : EuclideanSpace ℝ (Fin n),
    dist a c = 1 ∧ b ∈ openSegment ℝ a c ∧ f a = f b ∧ f b = f c := by
  sorry

end OMA.S_mo_506774
