import Mathlib

/-!
# OEIS A395565: primes whose neighbouring primes are far apart

Source: https://oeis.org/A395565
Credit: @max-otc

Claim: a(n) is the n-th prime p (offset 1) with prime(k+1) - prime(k-1) > 2*log p, where p = prime(k), k ≥ 2.
The conjecture is lim_{n→∞} n / pi(a(n)) = 3/e^2.
Conventions: 2 is excluded (it has no preceding prime), so p ≥ 3. The index n starts at 1, and a n = Nat.nth Q (n-1).
-/

namespace OMA.S_oeis_a395565

/-- Q p: p is a prime at least 3 whose next prime minus previous prime exceeds 2*log p.
Here `Nat.count Nat.Prime p` is the 0-based index k of p among the primes. -/
def Q (p : ℕ) : Prop :=
  Nat.Prime p ∧ 3 ≤ p ∧
    ((Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) : ℝ)
      - (Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1) : ℝ) > 2 * Real.log (p : ℝ))

/-- a n, for n ≥ 1, is the n-th term of A395565. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth Q (n - 1)

theorem main :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) / (Nat.primeCounting (a n) : ℝ))
      Filter.atTop (nhds (3 / Real.exp 2)) := by
  sorry

end OMA.S_oeis_a395565
