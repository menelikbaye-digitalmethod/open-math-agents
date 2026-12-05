import Mathlib

/-!
# Series acceleration for the Conway–Maxwell–Poisson normalizer

Source: https://mathoverflow.net/questions/458768
Credit: @marcusbuffett

Bound a block by two geometric sums using the endpoint ratios.
This encloses a whole block without visiting its interior terms.
After the peak, an infinite geometric bound controls the omitted tail.
-/

namespace OMA.S_mo_458768

open scoped BigOperators

noncomputable def term (H β : ℝ) (k : ℕ) : ℝ :=
  (H ^ k / (k.factorial : ℝ)) ^ β

noncomputable def ratio (H β : ℝ) (k : ℕ) : ℝ :=
  (H / ((k : ℝ) + 1)) ^ β

noncomputable def geometric (r : ℝ) (m : ℕ) : ℝ :=
  if r = 1 then m else (1 - r ^ m) / (1 - r)

theorem main : ∀ H β : ℝ, 0 ≤ H → 0 < β → β < 1 →
    Summable (term H β) ∧
    (∀ n m : ℕ,
      term H β n * geometric (ratio H β (n + m)) m ≤
        (∑ j ∈ Finset.range m, term H β (n + j)) ∧
      (∑ j ∈ Finset.range m, term H β (n + j)) ≤
        term H β n * geometric (ratio H β n) m) ∧
    (∀ n : ℕ, H < (n : ℝ) + 1 →
      0 ≤ (∑' k, term H β k) - (∑ j ∈ Finset.range n, term H β j) ∧
      (∑' k, term H β k) - (∑ j ∈ Finset.range n, term H β j) ≤
        term H β n / (1 - ratio H β n)) := by
  sorry

end OMA.S_mo_458768
