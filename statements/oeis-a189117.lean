import Mathlib
/-
# A189117: pairs of consecutive perfect powers with a fixed difference

Source: https://oeis.org/A189117

Let `A001597` be the sorted list of perfect powers (numbers `a ^ b` with
`a > 0` and `b >= 2`, so `1` is included).  The sequence `a(n)` counts the
pairs of consecutive entries of that list whose difference is exactly `n`.

Pillai conjectured that `a(n)` is finite for every `n`.  Only `a(1) = 1`
is proved (the pair 8, 9, by Catalan's theorem); the OEIS entry reports
the values found by examining perfect powers up to `10 ^ 21`.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We state Pillai's conjecture in terms of the set of lower members `m` of
consecutive perfect-power pairs with difference `n`: this set must be
finite for every `n`.  We generated all perfect powers up to `10 ^ 14`
and reproduced the first 101 b-file terms exactly, with no missing or
extra pair.  The body remains `sorry` pending human review.
-/
namespace OMA.S_oeis_a189117

def isPerfectPower (m : ℕ) : Prop := ∃ a b : ℕ, 0 < a ∧ 2 ≤ b ∧ m = a ^ b

def consecutiveDiff (n m : ℕ) : Prop :=
  isPerfectPower m ∧ isPerfectPower (m + n) ∧
    ∀ k : ℕ, m < k → k < m + n → ¬ isPerfectPower k

theorem main :
    ∀ n : ℕ, Set.Finite {m : ℕ | consecutiveDiff n m} := by
  sorry

end OMA.S_oeis_a189117
