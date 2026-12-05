import Mathlib

/-!
# OEIS A218976: all terms except a(5) are 1 mod 5

Source: https://oeis.org/A218976
Credit: @max-otc

Claim: every term of A218976 except a(5) is congruent to 1 mod 5 (R. J. Cano's conjecture).
Conventions: offset 1. a(n) is the smallest positive integer x such that, with the earlier terms a(1..n-1),
10^(2 + sum_{i<n} floor(k/a(i)) + floor(k/x)) divides (k+9)! for all k > 0. The terms are built greedily as a list.
The statement covers all n ≥ 1 with n ≠ 5.
-/

namespace OMA.S_oeis_a218976

/-- Lists of the first m terms, built greedily. -/
noncomputable def f : ℕ → List ℕ
  | 0 => []
  | m + 1 => f m ++ [sInf {x : ℕ | 0 < x ∧ ∀ k : ℕ, 0 < k →
      10 ^ (2 + ((f m ++ [x]).map (fun d => k / d)).sum) ∣ (k + 9).factorial}]

/-- The sequence a(n), offset 1. -/
noncomputable def a (n : ℕ) : ℕ := (f n).getD (n - 1) 0

theorem main : ∀ n : ℕ, 1 ≤ n → n ≠ 5 → a n % 5 = 1 := by
  sorry

end OMA.S_oeis_a218976
