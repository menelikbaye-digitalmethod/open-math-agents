import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Lower & upper bound on the maximal component given the system of power sums

Source: https://mathoverflow.net/questions/458204
Credit: @yhay81

For a vector `x = (x_1, ..., x_n)` with positive entries, put `a_k = x_1^k + ... + x_n^k`.
The question asks for bounds on `max_i x_i` in terms of `n, a_1, ..., a_m` only. Before asking
for the general case, it states the bounds for `m = 1` and `m = 2`:

* `m = 1`: `a_1 / n ≤ max_i x_i ≤ a_1`;
* `m = 2`: `max_i x_i ≤ (a_1 + √((n - 1)(n a_2 - a_1^2))) / n` and
  `(a_1 + √((n a_2 - a_1^2) / (n - 1))) / n ≤ max_i x_i`.

These four inequalities are stated here, for every `n ≥ 1` (for `n = 1` the quotient by
`n - 1 = 0` is read as `0`, as Lean's division does, and the bounds still hold).

Not stated here: that these bounds are sharp, and the open requests of the question (closed-form
sharp bounds for general `m`, and bounds that improve as `m` grows).
-/

namespace OMA.S_mo_458204

open Finset

/-- The `m = 1` and `m = 2` bounds on the largest entry of a positive vector quoted in the
question, with `a_1 = ∑ x_i`, `a_2 = ∑ x_i ^ 2`. -/
theorem main :
    ∀ (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ), (∀ i, 0 < x i) →
    (∑ i, x i) / n ≤ univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ x ∧
    univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ x ≤ ∑ i, x i ∧
    univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ x ≤
      ((∑ i, x i) + √(((n : ℝ) - 1) * (n * ∑ i, x i ^ 2 - (∑ i, x i) ^ 2))) / n ∧
    ((∑ i, x i) + √((n * ∑ i, x i ^ 2 - (∑ i, x i) ^ 2) / ((n : ℝ) - 1))) / n ≤
      univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ x := by
  sorry

end OMA.S_mo_458204
