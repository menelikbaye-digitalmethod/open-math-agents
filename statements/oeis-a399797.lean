import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Logic.Function.Iterate

/-!
# OEIS A399797: cycles in a prime and divisor-pair iteration

Sources: https://oeis.org/A399797, https://oeis.org/A063655, https://oeis.org/A010709
Conjectures: Chen Honghao.

On a prime p, use k*p + 1. On a composite n, use the smallest sum
d + n/d over positive divisors d. The fold starts with n + 1,
the sum of the factor pair (1,n). Only starting values at least two
and positive multipliers are considered.

For k = 2 the conjectured destinations are the fixed point 4 and the
cycle through 5. The second conjecture asks for an orbit tending to
infinity for some positive multiplier. On this deterministic map
an unbounded orbit cannot visit any state twice, so it tends to infinity.
-/

namespace OMA.S_oeis_a399797

def minFactorSum (n : ℕ) : ℕ :=
  (List.range' 1 n).foldl
    (fun best d => if n % d = 0 then min best (d + n / d) else best) (n + 1)

def step (k n : ℕ) : ℕ :=
  if n.Prime then k * n + 1 else minFactorSum n

theorem main :
    (∀ n : ℕ, 2 ≤ n → ∃ t : ℕ, (step 2)^[t] n = 4 ∨ (step 2)^[t] n = 5) ∧
    (∃ k n : ℕ, 0 < k ∧ 2 ≤ n ∧
      ∀ B : ℕ, ∃ T : ℕ, ∀ t : ℕ, T ≤ t → B < (step k)^[t] n) := by
  sorry

end OMA.S_oeis_a399797
