import Mathlib

/-!
# OEIS A285493: permutation conjecture

Source: https://oeis.org/A285493

Credit: @max-otc

Claim: the sequence a (offset 1), defined greedily as the least unused positive integer such that no two distinct unordered pairs of points (n, a n), (m, a m) have the same midpoint, is a permutation of the positive integers.
Conventions: indices start at 1. Degenerate pairs (n = m) are allowed, which matches the data and the 'no 3-term AP' comment: for example a 3 = 3 is rejected. So the condition is that p+q = r+s and a p + a q = a r + a s force {p,q} = {r,s} as multisets.
The sequence is specified by its greedy characterization, which determines it uniquely. The conjecture is that any such a is a bijection from the positive integers to the positive integers.
-/

namespace OMA.S_oeis_a285493

/-- Midpoint-distinctness for all index pairs within `1..n`. -/
def Good (n : ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ p q r s : ℕ, 1 ≤ p → p ≤ n → 1 ≤ q → q ≤ n → 1 ≤ r → r ≤ n → 1 ≤ s → s ≤ n →
    p + q = r + s → a p + a q = a r + a s → (p = r ∧ q = s) ∨ (p = s ∧ q = r)

/-- Greedy specification: `a n` is the least positive unused value keeping the prefix good. -/
def Spec (a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    0 < a n ∧ (∀ m, 1 ≤ m → m < n → a m ≠ a n) ∧ Good n a ∧
    ∀ v : ℕ, 0 < v → (∀ m, 1 ≤ m → m < n → a m ≠ v) →
      Good n (Function.update a n v) → a n ≤ v

theorem main : ∀ a : ℕ → ℕ, Spec a →
    Set.BijOn a {n | 0 < n} {k | 0 < k} := by
  sorry

end OMA.S_oeis_a285493
