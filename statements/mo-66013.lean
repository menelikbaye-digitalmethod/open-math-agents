import Mathlib

/-!
# The sum of the reciprocals of the strictly non-palindromic numbers

Source: https://mathoverflow.net/questions/66013
-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

Question (Stanley Yao Xiao, MathOverflow 66013, 2011). A number `n` is strictly non-palindromic if
it is not a palindrome in any base `b` with `2 ≤ b ≤ n - 2` (OEIS A016038:
`0, 1, 2, 3, 4, 6, 11, 19, 47, 53, 79, 103, 137, …`); those larger than `6` are prime. The source
asks: what is their relative density in the primes? Does the sum of their reciprocals converge? If
not, do they contain arbitrarily long arithmetic progressions? Are they known to be an additive
basis of any order?

Formalized here: the second question. `main` states the affirmative answer: the sum of `1 / n` over
the strictly non-palindromic numbers converges. A disproof shows that this sum diverges.

Conventions:
* `n` is a palindrome in base `b` when its base-`b` digits `Nat.digits b n` (least significant
  first, no leading zeros) equal their reverse.
* The base range `2 ≤ b ≤ n - 2` is empty for `n ≤ 3`; the term of `n = 0` is `1 / 0 = 0`. Finitely
  many terms do not affect convergence.
* The sum is over the subtype of strictly non-palindromic numbers; its terms are nonnegative, so
  `Summable` is convergence of the series.
-/

namespace OMA.S_mo_66013

/-- `n` is a palindrome in base `b`: its base-`b` digits read the same in both directions. -/
def IsPalindromeInBase (b n : ℕ) : Prop :=
  (Nat.digits b n).reverse = Nat.digits b n

/-- `n` is strictly non-palindromic: it is not a palindrome in any base `b` with `2 ≤ b ≤ n - 2`. -/
def StrictlyNonPalindromic (n : ℕ) : Prop :=
  ∀ b : ℕ, 2 ≤ b → b ≤ n - 2 → ¬ IsPalindromeInBase b n

/-- The sum of the reciprocals of the strictly non-palindromic numbers converges. -/
theorem main :
    Summable (fun n : {n : ℕ // StrictlyNonPalindromic n} => (1 : ℝ) / ((n : ℕ) : ℝ)) := by
  sorry

end OMA.S_mo_66013
