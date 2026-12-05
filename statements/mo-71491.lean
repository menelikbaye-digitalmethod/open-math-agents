import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Defs

/-!
# Another Question About Powers mod p

Source: https://mathoverflow.net/questions/71491 (user4535, 28 July 2011).
Credit: @yhay81

The question asks to show: given any positive integer `n` and prime number `p`, one can write
`n` as a sum `a + b` of positive integers so that `a ^ a * b ^ b` is not congruent to `n ^ n`
modulo `p`. This claim is stated here for every `n ≥ 2` and every prime `p`. The value `n = 1`
is left out because `1` is not a sum of two positive integers, so the claim is empty there;
every `n ≥ 2` that the question covers is kept.
-/

namespace OMA.S_mo_71491

/-- Every `n ≥ 2` is `a + b` with `a, b > 0` and `a ^ a * b ^ b ≢ n ^ n (mod p)`, for each prime `p`. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n → ∀ p : ℕ, p.Prime →
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧ ¬ (a ^ a * b ^ b ≡ n ^ n [MOD p]) := by
  sorry

end OMA.S_mo_71491
