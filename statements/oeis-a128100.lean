import Mathlib

/-!
# A128100: irreducibility of the numerators of f(n,x) = 1 + (x + 1)/f(n-1,x)

Source: https://oeis.org/A128100
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

Comment of Clark Kimberling (Oct 22 2014) in A128100: let `p(n,x)` be the numerator of the
rational function `f(n,x) = 1 + (x + 1)/f(n-1,x)`, where `f(0,x) = 1`.
Conjecture: for `n > 2`, `p(n,x)` is irreducible if and only if `n` is a (prime - 2).

Formalization notes:
* Writing `f(n,x) = p(n,x)/q(n,x)`, the recursion gives `p(n) = p(n-1) + (x + 1) q(n-1)` and
  `q(n) = p(n-1)`, hence `p(0) = 1`, `p(1) = x + 2` and `p(n+2) = p(n+1) + (x + 1) p(n)`.
  These fractions are already in lowest terms (`p(n)` takes the value `1` at `x = -1`, and
  consecutive `p`'s are coprime by induction), so this `p(n)` is the numerator.
* First values: `p(2) = 2x + 3`, `p(3) = x^2 + 5x + 5` (irreducible, `3 + 2 = 5` is prime),
  `p(4) = 3x^2 + 10x + 8 = (3x + 4)(x + 2)` (reducible, `4 + 2 = 6` is not prime),
  `p(5) = x^3 + 9x^2 + 20x + 13` (irreducible, `7` is prime). So `p(n)` has the coefficients of
  row `n + 1` of the triangle A128100; with the comment's literal "row n" the conjecture would
  already fail at `n = 4`, so the recursion (with `f(0,x) = 1`) is the reading used here.
* Irreducibility is over the rationals, the usual meaning for integer polynomials.
* "n is a (prime - 2)" means that `n + 2` is prime.
-/

namespace OMA.S_oeis_a128100

open Polynomial

/-- The numerator `p(n,x)` of `f(n,x) = 1 + (x + 1)/f(n-1,x)`, `f(0,x) = 1`. -/
noncomputable def p : ℕ → Polynomial ℚ
  | 0 => 1
  | 1 => X + 2
  | (n + 2) => p (n + 1) + (X + 1) * p n

/-- Kimberling's conjecture: for `n > 2`, `p(n,x)` is irreducible iff `n + 2` is prime. -/
theorem main : ∀ n : ℕ, 2 < n → (Irreducible (p n) ↔ (n + 2).Prime) := by
  sorry

end OMA.S_oeis_a128100
