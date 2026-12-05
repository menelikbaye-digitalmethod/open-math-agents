import Mathlib

/-!
# Has anybody studied continued fractions in function spaces?

Source: https://mathoverflow.net/questions/261818
Credit: @yhay81

The question defines `f^∞(x) = lim_{n→∞} fⁿ(x)` for the iterates `fⁿ = f ∘ ⋯ ∘ f`, and as its
motivating example states that for `f(x) = 1 + 1/x` on the reals, `f^∞(x) = [1; 1, 1, …] = Φ =
(1 + √5)/2` for every `x > 0`.

That example is stated here: for every real `x > 0`, the iterates `fⁿ(x)` of `f(y) = 1 + 1/y`
converge to the golden ratio `(1 + √5)/2`.

Not stated here: the question itself, whether such continued fractions have been studied in
function spaces `ℝ → ℝ` (a request for literature).
-/

namespace OMA.S_mo_261818

open Filter Topology in
theorem main :
    ∀ x : ℝ, 0 < x →
      Tendsto (fun n : ℕ => (fun y : ℝ => 1 + 1 / y)^[n] x) atTop (𝓝 ((1 + Real.sqrt 5) / 2)) := by
  sorry

end OMA.S_mo_261818
