import Mathlib

/-!
# OEIS A072491: greedy prime-subtraction iteration count is O(log* n) under Cramér

Source: https://oeis.org/A072491
Credit: @max-otc

Let f(1) = 0 and f(n) = n - p for n ≥ 2, where p is the largest prime ≤ n. Then a(n) is the number of
iterations of f needed to reach 0 starting from n (offset 0, with a(0) = 0 and f(0) = 0).
Claim: if Cramér's conjecture holds, then a(n) = O(log* n). Cramér's conjecture is taken in the form
p_{k+1} - p_k = O((log p_k)^2).
The iterated logarithm log* x is the least k such that the k-fold iterate of Real.log at x is ≤ 1.
-/

namespace OMA.S_oeis_a072491

/-- One step: f 0 = f 1 = 0, and f n = n minus the largest prime ≤ n for n ≥ 2. -/
def f (n : ℕ) : ℕ := if n ≤ 1 then 0 else n - Nat.findGreatest Nat.Prime n

/-- a n = number of iterations of f needed to reach 0 starting from n. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | f^[k] n = 0}

/-- Iterated logarithm: least k with the k-fold iterate of Real.log at x being ≤ 1. -/
noncomputable def logStar (x : ℝ) : ℕ := sInf {k : ℕ | Real.log^[k] x ≤ 1}

/-- Cramér's conjecture: consecutive prime gaps are O((log p)^2). -/
def Cramer : Prop :=
  ∃ C : ℝ, ∃ N : ℕ, ∀ p q : ℕ, p.Prime → q.Prime → N ≤ p → p < q →
    (∀ r, p < r → r < q → ¬ r.Prime) → ((q : ℝ) - p) ≤ C * (Real.log p) ^ 2

theorem main : Cramer →
    (fun n : ℕ => (a n : ℝ)) =O[Filter.atTop] (fun n : ℕ => (logStar (n : ℝ) : ℝ)) := by
  sorry

end OMA.S_oeis_a072491
