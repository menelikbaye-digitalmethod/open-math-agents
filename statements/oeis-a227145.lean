import Mathlib

/-!
# OEIS A227145: numbers satisfying an infinite nested recurrence relation

Source: https://oeis.org/A227145
Credit: @max-otc

Claim: a(F_n) = F_{n-2} for all n > 1, and a(n) ~ n*(3-sqrt 5)/2 as n tends to infinity.
Conventions: offset 1, with a(m) = 0 for m ≤ 1 (including a(0) = 0). For m ≥ 2,
a(m) = m - 1 - sum_{j=1}^{m-1} a^[j](m-j). Terms with m-j ≤ 0 are 0, so the sum is finite.
Values are computed with a list of earlier terms, valued in ℤ. F is Nat.fib.
-/

namespace OMA.S_oeis_a227145

/-- List of the values a(0), ..., a(n), with a(0) = 0 as a placeholder. -/
def seqList : ℕ → List ℤ
  | 0 => [0]
  | n + 1 =>
    let l := seqList n
    let m := n + 1
    l ++ [if m ≤ 1 then 0 else
      (m : ℤ) - 1 - ∑ j ∈ Finset.range (m - 1),
        (((fun y : ℕ => (l.getD y 0).toNat)^[j + 1] (m - (j + 1)) : ℕ) : ℤ)]

/-- The sequence A227145, offset 1. -/
def a (n : ℕ) : ℤ := (seqList n).getD n 0

/-- The two conjectures: a(F_n) = F_{n-2} for n > 1, and a(n) ~ n*(3-√5)/2. -/
theorem main :
    (∀ n : ℕ, 1 < n → a (Nat.fib n) = (Nat.fib (n - 2) : ℤ)) ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (n : ℝ) * (3 - Real.sqrt 5) / 2) := by
  sorry

end OMA.S_oeis_a227145
