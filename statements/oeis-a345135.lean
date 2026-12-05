import Mathlib

/-!
# A345135: Hanna's generating function for minimal-Sackin binary trees

Source: https://oeis.org/A345135 (OEIS Foundation, CC BY-SA 4.0).
Credit: @mbilenko03

`a(n)` is the number of ordered rooted binary trees with `n` leaves and minimal Sackin index,
with `a(0) = 1` by convention. We use the closed form given in the entry,
`a(n) = binomial(A053644(n), n - A053644(n))`, where `A053644(n) = 2^floor(log_2(n))` is the
largest power of `2` that is at most `n`.

Conjecture (Paul D. Hanna, Jul 18 2024):
`Sum_{n>=0} a(n)*x^n = 1 + x + Sum_{m>=0} x^(2^m) * ((1 + x)^(2^m) - 1)`.
We compare coefficients. The summand for `m` has no `x^n` term once `2^m > n`, so for `x^n` the
sum over `m` can stop at `m = n`.
-/

namespace OMA.S_oeis_a345135

open PowerSeries

/-- `a(n) = binomial(2^floor(log_2 n), n - 2^floor(log_2 n))`, and `a(0) = 1`. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 1 else (2 ^ Nat.log 2 n).choose (n - 2 ^ Nat.log 2 n)

theorem main : ∀ n : ℕ, (a n : ℤ) =
    coeff n (1 + X + ∑ m ∈ Finset.range (n + 1), X ^ (2 ^ m) * ((1 + X) ^ (2 ^ m) - 1) :
      PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a345135
