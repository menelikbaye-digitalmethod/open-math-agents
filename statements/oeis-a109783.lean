import Mathlib

/-!
# A109783: length of the largest polydivisible number in base n

Source: https://oeis.org/A109783

Credit: @max-otc

Claim: the conjunction of Conjecture 1 (a(n) is finite for every n > 1) and Conjecture 2 (a(n) ~ n*e).
Conventions: a(n) is the supremum of the set of K ≥ 1 for which a K-digit base-n number M (leading digit nonzero)
exists whose first N digits form a number divisible by N for every N = 1..K. The first N digits of M are M / n^(K-N).
Finiteness of a(n) is stated as the set of such K being bounded above. Offset is 2, and the asymptotic is as n → ∞.
-/

namespace OMA.S_oeis_a109783

/-- The set of lengths K ≥ 1 for which a K-digit base-n polydivisible number exists. -/
def lens (n : ℕ) : Set ℕ :=
  {K | 1 ≤ K ∧ ∃ M : ℕ, n ^ (K - 1) ≤ M ∧ M < n ^ K ∧
    ∀ N : ℕ, 1 ≤ N → N ≤ K → N ∣ M / n ^ (K - N)}

/-- a(n): the largest possible length (supremum of the set of possible lengths). -/
noncomputable def a (n : ℕ) : ℕ := sSup (lens n)

theorem main :
    (∀ n : ℕ, 2 ≤ n → BddAbove (lens n)) ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (n : ℝ) * Real.exp 1) := by
  sorry

end OMA.S_oeis_a109783
