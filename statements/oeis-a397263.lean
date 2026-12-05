import Mathlib

/-!
# A397263: a(n) = min {nextprime(n^2)-n^2, (n+1)^2-prevprime((n+1)^2)}: distance of the primes
in the interval [n^2, (n+1)^2] from its border.

Source: https://oeis.org/A397263
Credit: @Mingjaam

The source relates a(n) to Legendre's conjecture, which is equivalent to a(n) <= n for all n > 0:
if there is a prime in the interval [n^2, (n+1)^2], it must be at a distance from the borders less
than half the width (n+1)^2 - n^2 = 2n+1 of the interval.

Reading used here: nextprime x = the least prime > x (exists by Euclid's theorem), prevprime x =
the greatest prime < x (via Nat.findGreatest; correct in the theorem's domain since (n+1)^2 >= 4
has the prime 2 below it), and the conjecture is that for all n > 0,
min(nextprime(n^2) - n^2, (n+1)^2 - prevprime((n+1)^2)) <= n.
Data check: a(0)..a(11) = 1, 1, 1, 2, 1, 4, 1, 3, 2, 2, 1, 5 (all reproduced).
-/

namespace OMA.S_oeis_a397263

/-- The least prime strictly greater than x (exists by Euclid's theorem). -/
noncomputable def nextprime (x : ℕ) : ℕ :=
  Nat.find (show ∃ p, x < p ∧ p.Prime from
    (show ∃ p, x + 1 ≤ p ∧ p.Prime from Nat.exists_infinite_primes (x + 1))
      |>.imp (fun _p hp => ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self x) hp.1, hp.2⟩))

/-- The greatest prime strictly less than x (for 3 < x this is a prime, since
2 < x; findGreatest falls back to x - 1 otherwise, which never happens in the
theorem's domain). -/
noncomputable def prevprime (x : ℕ) : ℕ :=
  Nat.findGreatest (fun p => p.Prime ∧ p < x) (x - 1)

theorem main : ∀ n : ℕ, 0 < n →
    min (nextprime (n * n) - n * n)
        ((n + 1) * (n + 1) - prevprime ((n + 1) * (n + 1))) ≤ n := by
  sorry

end OMA.S_oeis_a397263
