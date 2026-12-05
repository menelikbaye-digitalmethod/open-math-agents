import Mathlib

/-!
# OEIS A317474: solutions of sigma(x) = sigma(x+1) below 10^n

Source: https://oeis.org/A317474
Credit: @max-otc

Conjecture: a(n)/A300285(n) tends to 1 as n tends to infinity. Here a(n) counts x with sigma(x) = sigma(x+1), and A300285(n) counts x with phi(x) = phi(x+1).
Conventions: x ranges over 1 ≤ x < 10^n (offset 1), and sigma is the sum of the divisors of x. The ratio is taken in ℝ.
-/

namespace OMA.S_oeis_a317474

/-- A317474: number of x with 1 ≤ x < 10^n and sigma(x) = sigma(x+1). -/
def a (n : ℕ) : ℕ :=
  ((Finset.Ico 1 (10 ^ n)).filter
    (fun x => ∑ d ∈ Nat.divisors x, d = ∑ d ∈ Nat.divisors (x + 1), d)).card

/-- A300285: number of x with 1 ≤ x < 10^n and phi(x) = phi(x+1). -/
def b (n : ℕ) : ℕ :=
  ((Finset.Ico 1 (10 ^ n)).filter
    (fun x => Nat.totient x = Nat.totient (x + 1))).card

theorem main : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (b n : ℝ)) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a317474
