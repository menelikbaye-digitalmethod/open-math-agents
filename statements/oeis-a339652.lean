import Mathlib

/-!
# A339652: least k with 2k+1 having exactly n representations p + 2q

Source: https://oeis.org/A339652
-- Credit: @julianibarz

Statement:
a(n) is the least number k such that 2*k+1 has exactly n expressions as p+2*q
where p and q are primes, or 0 if there is no such k.
Conjecture: all a(n) > 0.

Conventions:
- Offset 0: a(0), a(1), ... = 1, 3, 4, 10, 8, 16, 22, ...
- `r k` counts the representations 2k+1 = p + 2q with p, q prime. Such a
  representation is determined by q, and p = 2k+1-2q is at least 2, so q is at
  most k; hence we count primes q in [0, k] with 2k+1-2q prime (no truncation
  occurs in this range). This matches A046927 and the PARI program in the entry.
- k ranges over positive integers (the PARI program searches from k = 1, and
  a(0) = 1 although r 0 = 0); a(n) = 0 if no positive k works.
- The conjecture all a(n) > 0 is stated literally as 0 < a n for every n.
-/

namespace OMA.S_oeis_a339652

/-- Number of ways to write 2k+1 as p + 2q with p and q prime. -/
def r (k : ℕ) : ℕ :=
  ((Finset.range (k + 1)).filter (fun q => q.Prime ∧ (2 * k + 1 - 2 * q).Prime)).card

open Classical in
/-- A339652: least positive k with r k = n, or 0 if none exists. -/
noncomputable def a (n : ℕ) : ℕ :=
  if h : ∃ k, 0 < k ∧ r k = n then Nat.find h else 0

theorem main : ∀ n : ℕ, 0 < a n := by
  sorry

end OMA.S_oeis_a339652
