import Mathlib

/-!
# A105563: four Fibonacci numbers with n digits

Source: https://oeis.org/A105563

A105563 (offset 1): a(n) = if (exactly 4 Fibonacci numbers exist with exactly n digits) then 1,
otherwise 0. Data 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, ...

Comment and conjecture (Hans J. H. Tuenter, Aug 28 2025): Asymptotically, a fraction of
1-alpha=0.215028... of the terms are 1. For the partial sums S(n) = Sum_{k=1..n} a(k), this implies
S(n)~(1-alpha)*n. Conjecture: -beta < S(n)-(1-alpha)*n < 1-beta. The constants alpha and beta are
as defined in the formula section.

The formula section defines alpha=log(10)/log(phi)-4, beta=log(5)/(2*log(phi))-1, and
phi = (1+sqrt(5))/2 = A001622, the golden ratio.

Formalization: the conjecture is the two-sided bound
`-beta < S(n) - (1 - alpha) * n < 1 - beta` for every `n >= 1`, with `S(n) = sum_{k=1..n} a(k)`
computed in the reals. Fibonacci numbers are `Nat.fib k` for `k >= 0` (the values 1, 1 at k = 1, 2
are counted as two Fibonacci numbers, as in the data: for n = 1 the count is 6, so a(1) = 0). The
count of indices is taken over the range `[0, 5 * n + 10)`, a safe cutoff since `Nat.fib` grows like
`phi ^ k`, so no index beyond it can have `n` digits for `n >= 1`. These conventions are those of the
formalized sibling A105565 (exactly five Fibonacci numbers).
-/

namespace OMA.S_oeis_a105563

open Nat Finset Real

/-- `a(n) = 1` if exactly four Fibonacci numbers have exactly `n` digits, else `0`. -/
def a (n : ℕ) : ℕ :=
  if n > 0 then
    let lowerBound : ℕ := 10 ^ (n - 1)
    let upperBound : ℕ := 10 ^ n
    let maxK : ℕ := 5 * n + 10
    let count : ℕ :=
      (filter (fun k => lowerBound ≤ Nat.fib k ∧ Nat.fib k < upperBound) (range maxK)).card
    if count = 4 then 1 else 0
  else
    0

/-- The golden ratio `phi = (1 + sqrt 5) / 2`. -/
noncomputable def phi : ℝ := Real.goldenRatio

/-- The constant `alpha = log 10 / log phi - 4`. -/
noncomputable def alphaConst : ℝ := Real.log 10 / Real.log phi - 4

/-- The constant `beta = log 5 / (2 * log phi) - 1`. -/
noncomputable def betaConst : ℝ := Real.log 5 / (2 * Real.log phi) - 1

/-- The partial sum `S(n) = sum_{k=1..n} a(k)`. -/
noncomputable def s (n : ℕ) : ℝ :=
  (Icc 1 n).sum (fun k => (a k : ℝ))

/-- OEIS A105563: `-beta < S(n) - (1 - alpha) * n < 1 - beta` for every `n >= 1`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      -betaConst < s n - (1 - alphaConst) * (n : ℝ) ∧
        s n - (1 - alphaConst) * (n : ℝ) < 1 - betaConst := by
  sorry

end OMA.S_oeis_a105563
