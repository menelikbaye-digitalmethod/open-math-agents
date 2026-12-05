import Mathlib

/-!
# OEIS A379525: every positive integer appears

Source: https://oeis.org/A379525

Credit: @max-otc

Claim: every positive integer appears in the sequence at least once.
Conventions: offset 1, a(1) = 1. If a(n-1) is a first appearance, a(n) is the sum of squares of its digits (A003132). If a(n-1) has now occurred k > 1 times (counting the occurrence at n-1), a(n) = k*a(n-1).
-/

namespace OMA.S_oeis_a379525

/-- A003132: sum of squares of the decimal digits. -/
def ds (n : ℕ) : ℕ := ((Nat.digits 10 n).map (fun d => d ^ 2)).sum

/-- `build n` is the list of the first `n+1` terms, latest term first. -/
def build : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    match build n with
    | [] => []
    | x :: t =>
      (if (x :: t).count x = 1 then ds x else (x :: t).count x * x) :: x :: t

/-- The sequence with offset 1: `a 1 = 1`. -/
def a (n : ℕ) : ℕ := (build (n - 1)).headD 0

theorem main : ∀ m : ℕ, 0 < m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a379525
