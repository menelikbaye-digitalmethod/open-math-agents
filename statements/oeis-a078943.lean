import Mathlib

/-!
# OEIS A078943: a(1)=1; a(n+1) is either a(n)-n or a(n)+n, where we choose the smallest positive integer that is not among the values a(1), ..., a(n).

Source: https://oeis.org/A078943
Conjecture (A356080 is a related target): the sequence never dead-ends. Here: each step is a(n) - n or a(n) + n.
-/

namespace OMA.S_oeis_a078943

/-- Reversed list of the terms `a 1, ..., a (k+1)` (newest first). -/
def L : ℕ → List ℕ
  | 0 => [1]
  | k + 1 =>
      (if k + 1 < (L k).headD 0 ∧ (L k).headD 0 - (k + 1) ∉ L k
        then (L k).headD 0 - (k + 1) else (L k).headD 0 + (k + 1)) :: L k

/-- A078943, offset 1. -/
def a (n : ℕ) : ℕ := (L (n - 1)).headD 0

theorem main : ∀ n : ℕ, 1 ≤ n → (a (n + 1) = a n + n ∨ a (n + 1) + n = a n) := by
  sorry

end OMA.S_oeis_a078943
