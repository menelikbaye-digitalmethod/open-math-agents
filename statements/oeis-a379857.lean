import Mathlib

/-!
# OEIS A379857: number of k such that n is a sum of k distinct positive squares

Source: https://oeis.org/A379857
Credit: @max-otc

Claim: a(n) < (3n)^(1/3) for n > 0, and (conjectured) a(n) ~ (3n)^(1/3) as n → ∞.
Conventions: offset 0, a(0) = 1 (empty sum, k = 0). The statement is the conjunction of the bound and the asymptotic equivalence.
A set of distinct positive squares is encoded as a subset s of {1..n} with the sum of x^2 over s equal to n; a(n) counts the distinct cardinalities of such subsets.
-/

namespace OMA.S_oeis_a379857

/-- a n = number of distinct sizes k of subsets s of {1..n} with sum of x^2 over s equal to n. -/
def a (n : ℕ) : ℕ :=
  (((Finset.Icc 1 n).powerset.filter (fun s => ∑ x ∈ s, x ^ 2 = n)).image Finset.card).card

theorem main :
    (∀ n : ℕ, 0 < n → (a n : ℝ) < ((3 * (n : ℝ)) ^ ((1 : ℝ) / 3))) ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (3 * (n : ℝ)) ^ ((1 : ℝ) / 3)) := by
  sorry

end OMA.S_oeis_a379857
