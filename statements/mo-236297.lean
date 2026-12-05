import Mathlib

/-!
# Density of `n {n ξ}` in the positive reals

Source: https://mathoverflow.net/questions/236297
Credit: @marcusbuffett

Question (MathOverflow 236297, 2016). Let `ξ` be an irrational number. Is it true that the
numbers `n {n ξ}` (`n ∈ ℕ`, where `{·}` is the fractional part) are dense in `ℝ⁺`?

`main` states the negative answer: it is not true that for every irrational `ξ` the set
`{n {n ξ} : n ∈ ℕ}` is dense in the positive reals, i.e. that every `x > 0` is approximated
to within every `ε > 0` by some `n {n ξ}`.
-/

namespace OMA.S_mo_236297

/-- Not every irrational `ξ` makes `{n * fract (n ξ) : n ∈ ℕ}` dense in `(0, ∞)`. -/
theorem main :
    ¬ ∀ ξ : ℝ, Irrational ξ →
      ∀ x : ℝ, 0 < x → ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, |(n : ℝ) * Int.fract ((n : ℝ) * ξ) - x| < ε := by
  sorry

end OMA.S_mo_236297
