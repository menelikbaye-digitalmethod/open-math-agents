import Mathlib

namespace OMA.S_arxiv_2611_31067

open scoped BigOperators

/-- Periodic autocorrelation, with the second entry complex-conjugated. -/
def periodicAutocorrelation {L : ℕ} [NeZero L] (A : ZMod L → ℂ) (s : ZMod L) : ℂ :=
  ∑ i : ZMod L, A i * star (A (i + s))

/-- Conjecture 10 for ternary Legendre pairs of every admissible length. -/
theorem main :
    ∀ (L : ℕ) [NeZero L], 2 ≤ L → L % 3 = 2 →
      ∃ A B : ZMod L → ℂ,
        (∀ i, (A i)^3 = 1 ∧ (B i)^3 = 1) ∧
        ∀ s : ZMod L, s ≠ 0 →
          periodicAutocorrelation A s + periodicAutocorrelation B s = -2 := by
  sorry

end OMA.S_arxiv_2611_31067
