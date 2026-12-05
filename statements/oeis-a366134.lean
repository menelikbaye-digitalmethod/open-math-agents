import Mathlib

/-!
# A366134: primes between prime(n) and prime(n)+2*log(prime(n))

Source: https://oeis.org/A366134
Credit: @max-otc

Claim: the density of n with a(n) = 0 tends to 1/e^2, i.e. the proportion of n in 1..N with a(n)=0 tends to 1/e^2 as N tends to infinity.
Conventions: offset 1, prime(n) = Nat.nth Nat.Prime (n-1); a(n) counts primes q with prime(n) < q < prime(n)+2*log(prime(n)) (exclusive, real log). The search range q < 3*prime(n) is sufficient since 2*log p < 2p.
-/

namespace OMA.S_oeis_a366134

/-- The n-th prime, with n starting at 1. -/
noncomputable def pr (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

open Classical in
/-- A366134: number of primes strictly between prime(n) and prime(n)+2*log(prime(n)). -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.Ioo (pr n) (3 * pr n)).filter
    (fun q => Nat.Prime q ∧ (q : ℝ) < (pr n : ℝ) + 2 * Real.log (pr n))).card

open Classical in
/-- Conjecture: the proportion of n in 1..N with a(n)=0 tends to 1/e^2. -/
theorem main :
    Filter.Tendsto
      (fun N : ℕ => (((Finset.Icc 1 N).filter (fun n => a n = 0)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 / Real.exp 2)) := by
  sorry

end OMA.S_oeis_a366134
