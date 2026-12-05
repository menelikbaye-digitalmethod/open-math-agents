import Mathlib

namespace OMA.S_mo_95244

/-- Ratios of consecutive value gaps for the first `k` increasing indices,
with each index jump at most `M`. -/
def IsExpander (x : ℕ → ℝ) (M N k : ℕ) : Prop :=
  ∃ i : ℕ → ℕ, StrictMono i ∧
    (∀ j, j + 1 < k → i (j + 1) - i j ≤ M) ∧
    ((∀ m n, m ≤ n → n + 1 < k →
      (x (i (n + 1)) - x (i n)) / (x (i (m + 1)) - x (i m)) ≤ (N : ℝ)) ∨
    (∀ m n, m ≤ n → n + 1 < k →
      (x (i (m + 1)) - x (i m)) / (x (i (n + 1)) - x (i n)) ≤ (N : ℝ)))

/-- Does every positive increasing unbounded sequence admit arbitrarily
long expanders for some fixed index and ratio bounds? -/
theorem main :
    ∀ x : ℕ → ℝ, StrictMono x → (∀ n, 0 < x n) →
      (∀ B : ℝ, ∃ n, B < x n) →
      ∃ M N : ℕ, 1 ≤ M ∧ 1 ≤ N ∧ ∀ k : ℕ, IsExpander x M N k := by
  sorry

end OMA.S_mo_95244
