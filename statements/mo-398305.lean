import Mathlib

/-!
# What are the possible asymptotics of the measure of a parametrised semialgebraic set?

Source: https://mathoverflow.net/questions/398305
Credit: @yhay81

The question asks which asymptotic behaviours the Lebesgue measure `|S_t|` of a semialgebraic
family `S_t ⊆ [0, 1]^d` can have as `t → 0`, and illustrates it with two examples:

* Example 1: for `S_t = {x ∈ [0, 1] : t^p - x^q ≥ 0}` with `p, q ∈ ℕ`, `|S_t| = t^(p/q)`;
* Example 2: for `S_t = {(x, y) ∈ [0, 1]^2 : xy ≤ t}`, a simple computation shows
  `|S_t| = t + t log (1/t)` for `t` small enough.

Both computations are stated here, for every `t` with `0 < t ≤ 1` (in Example 1 also `q ≥ 1`),
with `volume` the Lebesgue measure on `ℝ` and on `ℝ × ℝ`.

Not stated here: the classification of the possible asymptotics, which the question asks for.
-/

namespace OMA.S_mo_398305

open MeasureTheory

theorem main :
    (∀ (p q : ℕ) (t : ℝ), 0 < q → 0 < t → t ≤ 1 →
      volume {x : ℝ | x ∈ Set.Icc 0 1 ∧ 0 ≤ t ^ p - x ^ q} =
        ENNReal.ofReal (t ^ ((p : ℝ) / q))) ∧
    ∀ t : ℝ, 0 < t → t ≤ 1 →
      volume {z : ℝ × ℝ | z.1 ∈ Set.Icc 0 1 ∧ z.2 ∈ Set.Icc 0 1 ∧ z.1 * z.2 ≤ t} =
        ENNReal.ofReal (t + t * Real.log (1 / t)) := by
  sorry

end OMA.S_mo_398305
