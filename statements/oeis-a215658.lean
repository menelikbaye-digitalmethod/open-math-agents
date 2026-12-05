import Mathlib

/-!
# A215658 is not the same sequence as A192579

Source: https://oeis.org/A215658

Credit: @max-otc

Claim: the set of primes in A215658 differs from the set of primes in A192579 (the site notes that A192579 is finite).
Conventions: A215658 is the set of primes p such that the least positive k with p# + k a perfect square satisfies p# + k = k^2, where p# is Mathlib's primorial.
A192579 is the set of primes p such that no prime q ≡ 3 (mod 4) with q < p is a quadratic residue mod p.
Not stated here: the finiteness of A192579 is a remark in the source, not part of the conjecture, so it is not stated separately.
-/

namespace OMA.S_oeis_a215658

/-- The least positive k such that p# + k is a perfect square. -/
noncomputable def leastK (p : ℕ) : ℕ := sInf {k : ℕ | 0 < k ∧ IsSquare (primorial p + k)}

/-- Primes p whose least k satisfies p# + k = k^2 (A215658). -/
def A215658 : Set ℕ := {p | p.Prime ∧ primorial p + leastK p = (leastK p) ^ 2}

/-- Primes p with no prime q ≡ 3 (mod 4), q < p, that is a quadratic residue mod p (A192579). -/
def A192579 : Set ℕ :=
  {p | p.Prime ∧ ∀ q : ℕ, q.Prime → q % 4 = 3 → q < p → ¬ IsSquare ((q : ℕ) : ZMod p)}

theorem main : A215658 ≠ A192579 := by
  sorry

end OMA.S_oeis_a215658
