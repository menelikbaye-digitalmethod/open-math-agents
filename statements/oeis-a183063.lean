import Mathlib

/-!
# A183063: Number of even divisors of n.

Source: https://oeis.org/A183063
Credit: @xor2k

Velin Yanev (Dec 16 2019), in the formula section of A183063:
  Conjecture: a(n) = lim_{x->n} f(Pi*x), where f(x) = sin(x)*Sum_{k>0} (cot(x/(2*k))/(2*k) - 1/x).

Conventions:
* a(n) is the number of divisors d of n with d even (offset 1, the entry name).
* The sum over k > 0 is a `tsum` over `k : ℕ` with k + 1 in place of k. For x ≠ 0 the terms are
  O(x^2/k^2), so the series converges absolutely wherever no term has a pole.
* `Real.cot y = cos y / sin y`; at a pole Lean gives it a junk value. For even n the function f
  has poles at Pi*n (from the k with 2k | n), so the limit is the limit of the real variable x
  tending to n with x ≠ n (punctured neighbourhood `𝓝[≠] n`). The punctured neighbourhood avoids
  all poles near Pi*n, so junk values play no role. For odd n, f is continuous at Pi*n and the
  punctured limit coincides with the ordinary one.
* The claim is stated for every n ≥ 1.

Numerical check: a Python copy of the definition gives 0, 1, 0, 2, 0, 2, 0, 3, 0, 2, 0, 4, 0, 2, 0, 4,
0, 3, 0, 4 for n = 1..20; compared with DATA: identical for all 86 terms of the entry. A float evaluation
of f(Pi*(n +- 1e-7)) agrees with a(n) for n = 1..20.
-/

namespace OMA.S_oeis_a183063

open Filter Topology

/-- A183063: the number of even divisors of n. -/
def a (n : ℕ) : ℕ := ((Nat.divisors n).filter Even).card

/-- Yanev's function f(x) = sin(x) * Sum_{k>0} (cot(x/(2k))/(2k) - 1/x). -/
noncomputable def f (x : ℝ) : ℝ :=
  Real.sin x * ∑' k : ℕ, (Real.cot (x / (2 * ((k : ℝ) + 1))) / (2 * ((k : ℝ) + 1)) - 1 / x)

/-- Yanev's conjecture: a(n) = lim_{x -> n} f(Pi*x) for every n ≥ 1. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    Tendsto (fun x : ℝ => f (Real.pi * x)) (𝓝[≠] (n : ℝ)) (𝓝 (a n : ℝ)) := by
  sorry

end OMA.S_oeis_a183063
