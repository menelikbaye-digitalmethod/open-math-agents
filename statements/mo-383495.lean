import Mathlib

/-!
# Irreducibility of x^n - x - 1 modulo a small prime

Source: https://mathoverflow.net/questions/383495
Credit: @jarrettbranch

Selmer proved that `x^n - x - 1` is irreducible over `ℚ` for every `n > 1`. The question: *Is it
true that for any integer n > 1 the polynomial x^n - x - 1 is irreducible modulo some prime
p < n(n+3)/2?* The asker's computations support a positive answer.

Conventions:
* `p < n(n+3)/2` is stated as `2p < n(n+3)`, which is exact.
* Irreducible modulo `p` means irreducible in `(ZMod p)[X]`.
* `main` states the affirmative answer.
-/

namespace OMA.S_mo_383495

open Polynomial

/-- The question of mo-383495, in the affirmative. -/
theorem main : ∀ n : ℕ, 1 < n → ∃ p : ℕ, p.Prime ∧ 2 * p < n * (n + 3) ∧
    Irreducible (X ^ n - X - 1 : (ZMod p)[X]) := by
  sorry

end OMA.S_mo_383495
