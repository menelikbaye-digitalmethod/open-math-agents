import Mathlib

/-!
# Stability of ODEs with exponentials in the vector field

Source: https://mathoverflow.net/questions/298511 (demitau, 23 April 2018).
Credit: @yhay81

The question studies `ẋ = A x + b + φ(x)` with `A` stable, `b` constant and `φ` growing faster
than linearly, with `φ(x) = c exp(x)`, `c > 0`, as the main example. It claims: for `d = 1` it is
easy to see that there is a stable fixed point `x_s`, followed by an unstable one `x_u > x_s`.

That one-dimensional claim is stated here for `φ(x) = c exp(x)`: for every `a < 0`, every `b`
and every `c > 0`, the vector field `f(x) = a x + b + c exp(x)` has zeros `x_s < x_u` with
`f'(x_s) < 0` (stable) and `f'(x_u) > 0` (unstable), where `f'(x) = a + c exp(x)`.
A comment answers it with `ẋ = -x + exp(x)`, which has no equilibrium at all (and the asker
added an update agreeing that a stable point need not exist), so the expected answer is a
disproof.

Not stated here: the behaviour of solutions beyond `x_u`, the higher-dimensional questions and
the request for references.
-/

namespace OMA.S_mo_298511

theorem main :
    ∀ a b c : ℝ, a < 0 → 0 < c →
      ∃ xs xu : ℝ, xs < xu ∧
        a * xs + b + c * Real.exp xs = 0 ∧ a * xu + b + c * Real.exp xu = 0 ∧
          a + c * Real.exp xs < 0 ∧ 0 < a + c * Real.exp xu := by
  sorry

end OMA.S_mo_298511
