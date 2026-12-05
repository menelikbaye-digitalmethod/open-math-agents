import Mathlib

namespace OMA.S_arxiv_2611_12152

noncomputable section

/-- The completion in Sheth and Voo includes the conductor factor. -/
def completed {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  (N : ℂ) ^ (s / 2) * DirichletCharacter.completedLFunction χ s

def centralEvenDerivative {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (m : ℕ) : ℝ :=
  (iteratedDeriv (2 * m) (completed χ) (1 / 2 : ℂ)).re

/-- In the presence of an eventually increasing tail, at most one
turning point means that a strict increase is never followed by
a strict decrease. Equal adjacent values do not change direction. -/
def HasOneTurn (a : ℕ → ℝ) : Prop :=
  (∃ N : ℕ, ∀ m ≥ N, a m < a (m + 1)) ∧
  ∀ i j : ℕ, i < j → a i < a (i + 1) → a j ≤ a (j + 1)

/-- Sheth and Voo, Conjecture 1.5, for the even central derivatives of
the completed L-function of a primitive quadratic Dirichlet character. -/
theorem main :
    ∀ (N : ℕ) (hN : NeZero N),
      letI := hN
      ∀ χ : DirichletCharacter ℂ N, χ.IsPrimitive → χ ≠ 1 → χ * χ = 1 →
        HasOneTurn (centralEvenDerivative χ) := by
  sorry

end

end OMA.S_arxiv_2611_12152
