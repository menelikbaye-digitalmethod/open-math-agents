import Mathlib

/-!
# OEIS A365573: primes strictly between prime(n) and prime(n)+log(prime(n))

Source: https://oeis.org/A365573
Credit: @max-otc

Claim: the density of n with a(n) = 0 tends to 1/e (A068985), i.e. the proportion of n in 1..N with a(n) = 0 tends to exp(-1) as N tends to infinity.
Conventions: offset 1, prime(n) = Nat.nth Nat.Prime (n-1), log is the natural logarithm (real), bounds exclusive.
-/

namespace OMA.S_oeis_a365573

open Classical in
/-- a n = number of primes q with prime(n) < q < prime(n) + log prime(n). Since log p < p, such q lie in (p, 2p]. -/
noncomputable def a (n : ℕ) : ℕ :=
  let p := Nat.nth Nat.Prime (n - 1)
  ((Finset.Ioc p (2 * p)).filter (fun q => Nat.Prime q ∧ (q : ℝ) < (p : ℝ) + Real.log (p : ℝ))).card

open Classical in
theorem main : Filter.Tendsto
    (fun N : ℕ => (((Finset.Icc 1 N).filter (fun n => a n = 0)).card : ℝ) / (N : ℝ))
    Filter.atTop (nhds (Real.exp (-1))) := by
  sorry

end OMA.S_oeis_a365573
