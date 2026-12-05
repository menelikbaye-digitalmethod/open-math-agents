import Mathlib

/-!
# OEIS A339247: primes whose bitwise inversion is twice a prime

Source: https://oeis.org/A339247
Credit: Sudharsan Rajendiran

A339247 lists the primes `p` such that inverting every bit of the binary expansion of `p` yields
twice a prime, i.e. `T(p) = inv(p) / 2` is prime (data 11, 17, 37, 41, 53, 59, 89, ...). The entry
conjectures that each prime can be created by applying this transformation to at least one other
prime, e.g. `T(11) = 2`, `T(549755813881) = 3`, `T(53) = 5`, `T(17) = 7`, `T(41) = 11`.

Conventions: `inv p` replaces each binary digit `d` of `p` (without leading zeros) by `1 - d`
(this is A035327). Since any `p` with `inv p = 2 q`, `q` prime, lies in A339247 and has `T(p) = q`,
the conjecture is stated as: for every prime `q` there is a prime `p` with `inv p = 2 q`.
-/

namespace OMA.S_oeis_a339247

/-- Bitwise inversion of the binary expansion of `p` (A035327). -/
def inv (p : ℕ) : ℕ :=
  Nat.ofDigits 2 ((Nat.digits 2 p).map fun d => 1 - d)

theorem main : ∀ q : ℕ, q.Prime → ∃ p : ℕ, p.Prime ∧ inv p = 2 * q := by
  sorry

end OMA.S_oeis_a339247
