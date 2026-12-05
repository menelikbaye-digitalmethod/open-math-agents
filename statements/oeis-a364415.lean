import Mathlib

/-!
# A364415: a(n) is the least k such that Sum_{j=1..k} 1/(j^(1 + 1/j)) >= n.

Source: https://oeis.org/A364415
Credit: @xor2k

Hugo Pfoertner (Jul 29 2023), in the formula section of A364415:
  Conjecture: Limit_{n->oo} a(n)/a(n-1) = e.

Conventions:
* `T k` is the finite sum Sum_{j=1..k} 1/(j^(1 + 1/j)), a real number; the exponent 1 + 1/j is the
  real number 1 + 1/j and the power is the real power (`Real.rpow`).
* Offset 0: `a n` is the least natural number k with T k ≥ n (non-strict, as in the name and the
  PARI program), written as the infimum in ℕ of the set of such k. In particular a(0) = 0 (empty
  sum), as in the DATA. The set is nonempty for every n because the series diverges (comment of
  the entry), so the convention sInf ∅ = 0 never applies; this is not assumed here, it is part of
  what a proof has to show.
* The limit is the limit of the real quotients a(n)/a(n-1) as n → ∞, equal to e = exp 1. The
  quotient at n = 0 (truncated n - 1) and at n = 1 (division by a(0) = 0) does not affect the limit.
* Only this conjecture of the entry is stated (the formula a(n) >= A004080(n) is not a conjecture).

Numerical check: a Python copy of the definition (floating point sums) gives
0, 1, 6, 22, 65, 185, 512, 1402, 3825, 10412, 28318, 76995, 209314, 568995 for a(0..13);
compared with DATA: identical for the first 14 terms. The DATA ratio a(24)/a(23) is 2.7182818330.
-/

namespace OMA.S_oeis_a364415

/-- The finite sum Sum_{j=1..k} 1/(j^(1 + 1/j)). -/
noncomputable def T (k : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 k, 1 / (j : ℝ) ^ (1 + 1 / (j : ℝ))

/-- A364415 (offset 0): the least k such that T k ≥ n. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | (n : ℝ) ≤ T k}

/-- Pfoertner's conjecture: a(n)/a(n-1) tends to e. -/
theorem main : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (a (n - 1) : ℝ)) Filter.atTop
    (nhds (Real.exp 1)) := by
  sorry

end OMA.S_oeis_a364415
