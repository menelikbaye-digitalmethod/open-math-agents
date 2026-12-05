import OMAReductions.R_oeis_a387947_R2

/-!
# A387947, step `oeis-a387947.R2.H1` (odd `n`): split at `n = 3000`

* `H1`: `n ≤ 3000` (finite odd residual; settled by explicit witnesses);
* `H2`: `n > 3000` (the open core).

Mirrors the even-side split `oeis-a387947.R2.H2.R1` by @dogaozden.
-/

-- Credit: @cristianuibar

namespace OMA.R_oeis_a387947_R2_H1_R1

/-- The finite odd residual range. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n → Odd n →
    (∀ p : ℕ, p.Prime → 2 < p → p ∣ n → ¬ n / p ∣ p - 2) →
    n ≤ 3000 →
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ n = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ n ∧ d ∣ r - s ∧ e ∣ r + s - 2

/-- The remaining odd residual range. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → Odd n →
    (∀ p : ℕ, p.Prime → 2 < p → p ∣ n → ¬ n / p ∣ p - 2) →
    3000 < n →
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ n = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ n ∧ d ∣ r - s ∧ e ∣ r + s - 2

theorem main : H1 → H2 → OMA.R_oeis_a387947_R2.H1 := by
  intro h1 h2 n hn0 hn1 hn2
  by_cases h : n ≤ 3000
  · exact h1 n hn0 hn1 hn2 h
  · exact h2 n hn0 hn1 hn2 (by omega)

end OMA.R_oeis_a387947_R2_H1_R1
