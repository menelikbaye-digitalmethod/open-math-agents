import Mathlib.NumberTheory.Divisors

/-!
# A linear equation with many solutions among the divisors of one integer

Source: https://mathoverflow.net/questions/459343 (Stanley Yao Xiao, 28 November 2023).
Credit: @yhay81

The question takes positive integers `a, b, c` and asks whether, for every `k`, some positive
integer `N` admits at least `k` solutions of `a x - b y = c` with `x` and `y` both dividing
`N` and both of size about `N^θ` for a fixed `θ ∈ (1/4, 1/3)`. The question says that
without the size bound the answer is clearly yes, taking a solution `(x₀, y₀)` and `N` the
product of the `x₀ + j b` and `y₀ + j a`. That statement without the size bound is stated
here, for coprime `a` and `b` (so that the equation is solvable). Solutions are counted as
pairs `(x, y)` of positive divisors of `N`.

Not stated here: the question's actual problem with the bound `N^θ ≪ x, y ≪ N^θ`, which is
left open there.
-/

namespace OMA.S_mo_459343

theorem main :
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → Nat.Coprime a b → ∀ k : ℕ, ∃ N : ℕ, 0 < N ∧
      k ≤ ((N.divisors ×ˢ N.divisors).filter
        (fun p : ℕ × ℕ => (a : ℤ) * p.1 - b * p.2 = c)).card := by
  sorry

end OMA.S_mo_459343
