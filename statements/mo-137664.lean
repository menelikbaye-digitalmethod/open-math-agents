import Mathlib

/-!
# The gcd of two Fibonacci numbers

The question asks whether `∑ q^(Fₙ)` over the Fibonacci numbers `Fₙ` has a closed form in theta
functions. Formalized here: the basic divisibility property of those exponents:
`gcd(Fₘ, Fₙ) = F_(gcd(m, n))`.

Source: https://mathoverflow.net/questions/137664
-/

namespace OMA.S_mo_137664

theorem main : ∀ m n : ℕ, Nat.fib (Nat.gcd m n) = Nat.gcd (Nat.fib m) (Nat.fib n) := by
  sorry

end OMA.S_mo_137664
