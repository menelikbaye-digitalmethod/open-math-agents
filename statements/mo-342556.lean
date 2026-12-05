import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs

namespace OMA.S_mo_342556

open Finset

/-- `p k n m` represents the source's `p_k(n+1,m)`. -/
def p : ℕ → ℕ → ℕ → ℚ
  | 0, n, m => if m = 0 then n.factorial else 0
  | k+1, n, m => (k+1 : ℚ) * n.factorial *
    ∑ s ∈ range (n+1), (p k s (m+1) + p k m s) / s.factorial

def closed (k n m : ℕ) : ℚ :=
  (k.factorial : ℚ) * ∑ s ∈ range k,
    ((n+(k+s)/2).choose (n+s) : ℚ) *
      (m+(k+s-1)/2).choose (m+s) * (n+s).factorial * (m+s).factorial /
        s.factorial

/-- The displayed binomial sum solves the recurrence for positive order. -/
theorem main :
    ∀ k n m : ℕ, 0 < k → p k n m = closed k n m := by
  sorry

end OMA.S_mo_342556
