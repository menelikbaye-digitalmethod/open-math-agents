import Mathlib

/-!
# OEIS A249679: terms of A007504 divisible by 3

Source: https://oeis.org/A249679

Credit: @max-otc

Claim: a(n) ~ 4.5 n^2 log n (Greathouse's conjecture), where a lists the sums of the first m primes (m ≥ 0, empty sum 0 included) that are divisible by 3, in increasing order.
Conventions: offset 1, so a 1 = 0, a 2 = 129, a 3 = 381. Here a n is the partial sum at the (n-1)-th (0-indexed) m with 3 dividing the sum. The asymptotic is stated over ℝ with Real.log.
-/

namespace OMA.S_oeis_a249679

/-- Sum of the first m primes (A007504), with the empty sum equal to 0. -/
noncomputable def S (m : ℕ) : ℕ := ∑ i ∈ Finset.range m, Nat.nth Nat.Prime i

/-- A249679 with offset 1: the n-th term of A007504 that is divisible by 3. -/
noncomputable def a (n : ℕ) : ℕ := S (Nat.nth (fun m => 3 ∣ S m) (n - 1))

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (9 / 2 : ℝ) * (n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
  sorry

end OMA.S_oeis_a249679
