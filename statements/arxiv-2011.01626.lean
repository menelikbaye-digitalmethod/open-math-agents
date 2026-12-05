import Mathlib

namespace OMA.S_arxiv_2011_01626

noncomputable def entropy (a r d : ℕ) : ℝ :=
  let A : ℝ := a
  let large := Real.log ((A + 1) / (A - d))
  let small := Real.log ((A + 1) / A)
  let x := small / (small + ((r : ℝ) - 1) * large)
  Real.log (A + 1) - x ^ 2 * large - (1 - x) ^ 2 / ((r : ℝ) - 1) * small

/-- Proposition 3.3 of A. Nicholas Day, Victor Falgas-Ravry, and Andrew
Treglown, *Extremal problems for multigraphs* (https://arxiv.org/abs/2011.01626).
For a fixed (a), the entropy densities in (3.6) increase with (r)
and, within each fixed (r), decrease with (d). -/
theorem main :
    ∀ a r₁ r₂ d₁ d₂ : ℕ, 0 < r₁ → 0 < r₂ → d₁ < a → d₂ < a →
      (entropy a r₂ d₂ ≤ entropy a r₁ d₁ ↔
        r₂ < r₁ ∨ (r₁ = r₂ ∧ d₁ ≤ d₂)) := by
  sorry

end OMA.S_arxiv_2011_01626
