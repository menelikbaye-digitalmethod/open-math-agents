import Mathlib

/-!
# Primes such that a given number has very small order

Source: https://mathoverflow.net/questions/472452

Credit: @max-otc

Claim: for every integer a > 1 and every f in Z[x] with positive leading coefficient, there is a prime p not dividing a such that the order m of a in (Z/pZ)^× satisfies f(m) < p.
Conventions: the order is `orderOf (a : ZMod p)`. The condition p ∤ a is imposed so that a is a unit mod p. The inequality f(m) < p is in ℤ.
Not stated here: the reformulation via the largest prime factor of a^m - 1, and the Mersenne-type remarks.
-/

namespace OMA.S_mo_472452

theorem main : ∀ a : ℕ, 1 < a → ∀ f : Polynomial ℤ, 0 < f.leadingCoeff →
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ a ∧ f.eval (orderOf (a : ZMod p) : ℤ) < (p : ℤ) := by
  sorry

end OMA.S_mo_472452
