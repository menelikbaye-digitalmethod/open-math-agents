import Mathlib

open Filter

namespace OMA.S_oeis_a327597

/-- A327597, with the first term at index zero. The reduced numerator
of the positive fraction is obtained by dividing by its gcd. -/
def term : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n + 2 =>
    let u := term (n + 1) + term n + 1
    u / Nat.gcd u (term (n + 1))

noncomputable def ratio (n : ℕ) : ℝ :=
  ((term (n + 1) : ℝ) + term n) / ((term (n + 1) : ℝ) - term n)

noncomputable def reduction (n : ℕ) : ℝ :=
  (term (n + 2) : ℝ) / ((term (n + 1) : ℝ) + term n + 1)

noncomputable def meanReduction (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range n, reduction k) / n

/-- The catalog's two asymptotic bounds on the successive-term ratio
and on the average reduction. -/
theorem main :
    (∀ᶠ n : ℕ in atTop, 32 < ratio n ∧ ratio n < (3235 : ℝ) / 100) ∧
    (∃ c : ℝ, (621 : ℝ) / 1000 < c ∧ c < (622 : ℝ) / 1000 ∧
      Tendsto meanReduction atTop (nhds c)) := by
  sorry

end OMA.S_oeis_a327597
