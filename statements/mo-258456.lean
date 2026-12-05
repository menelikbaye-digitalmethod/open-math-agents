import Mathlib

namespace OMA.S_mo_258456

/-- MathOverflow 258456, "Generalized Shared Birthday"
https://mathoverflow.net/questions/258456

`n` people get independent uniform birthdays in a year of `d` days (a function `f : Fin n → Fin d`,
all `d ^ n` of them equally likely). How large must `n` be to have, with probability at least `1/2`,
at least `k` pairs of people sharing a birthday? The answer shows the threshold is of order
`√(kd)`: with `n ≤ √(kd)` people the probability of `k` sharing pairs is below `1/2` (expectation and
Markov's inequality), while with `n ≥ √(2kd) + d` people there are always at least `k` such pairs
(Jensen's inequality). `main` states both bounds.

`orderedShared f` counts ordered pairs `(i, j)` with `i ≠ j` and `f i = f j`; every unordered pair of
people sharing a birthday is counted twice, so "at least `k` sharing pairs" is `2 * k ≤ orderedShared f`. -/
def orderedShared {n d : ℕ} (f : Fin n → Fin d) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ f p.1 = f p.2)).card

theorem main : ∀ d k n : ℕ, 0 < d → 0 < k →
    ((n : ℝ) ≤ Real.sqrt (k * d) →
      ((Finset.univ.filter (fun f : Fin n → Fin d => 2 * k ≤ orderedShared f)).card : ℝ) /
        (d : ℝ) ^ n < 1 / 2) ∧
    (Real.sqrt (2 * k * d) + d ≤ n → ∀ f : Fin n → Fin d, 2 * k ≤ orderedShared f) := by
  sorry

end OMA.S_mo_258456
