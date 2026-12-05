import Mathlib

/-!
# A297844: a(n) = Sum_{d|n} max(d, n/d)^5.

Source: https://oeis.org/A297844
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A297844 (Seiichi Manyama, Jan 07 2018), converse
conjectured in the comment: If p is a prime, then 2*p^5 belongs to this sequence. Conjecture: The
converse is true.

Conventions:
* The sequence has offset 1 (data 1, 64, 486, 2080, 6250, 16038, 33614, 67584, 118341, 206250,
  322102, 515264, ...).
* a(m) = Sum_(d|m) max(d, m/d)^5 (helper `a`, summing over `Nat.divisors m`). The converse says
  that whenever 2*p^5 is a term, i.e. 2*p^5 = a(m) for some m >= 1 (the offset), p is prime.
-/

namespace OMA.S_oeis_a297844

/-- a(m) = Sum_(d|m) max(d, m/d)^5. -/
def a (m : ℕ) : ℕ := ∑ d ∈ m.divisors, (max d (m / d)) ^ 5

/-- The conjecture recorded in A297844. -/
theorem main : ∀ p m : ℕ, 1 ≤ m → a m = 2 * p ^ 5 → p.Prime := by
  sorry

end OMA.S_oeis_a297844
