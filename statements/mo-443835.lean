import Mathlib

namespace OMA.S_mo_443835

/-- The squared Euclidean norm in Cartesian coordinates. -/
def weight {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, x i ^ 2

/-- Vary one Cartesian coordinate to take the corresponding partial derivative. -/
def coordLine {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  f (Function.update x i t)

/-- The coordinate components of the vector field consisting of the weight times the gradient. -/
noncomputable def flux {n : ℕ} (u : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  weight x * deriv (coordLine u x i) (x i)

/-- MathOverflow 443835 asks for the weak maximum principle with weight |x|².
We use classical boundary values (continuity on the closure) and require the coordinate
derivatives defining the operator to exist wherever the weight is nonzero. The inequality
is the negative divergence of the flux divided by the weight. The argument works on every
bounded open set, including the smooth bounded domains of the question. Connor Mooney’s
comment on the question gives a test-function argument under a weighted energy assumption. -/
theorem main :
    ∀ (n : ℕ) [NeZero n] (Ω : Set (Fin n → ℝ)) (u : (Fin n → ℝ) → ℝ),
    IsOpen Ω → Bornology.IsBounded Ω → ContinuousOn u (closure Ω) →
    (∀ x ∈ Ω, x ≠ 0 → ∀ i, DifferentiableAt ℝ (coordLine u x i) (x i) ∧
      DifferentiableAt ℝ (coordLine (flux u i) x i) (x i)) →
    (∀ x ∈ Ω, x ≠ 0 → -(∑ i, deriv (coordLine (flux u i) x i) (x i)) / weight x ≤ 0) →
    (∀ x ∈ frontier Ω, u x = 0) → ∀ x ∈ Ω, u x ≤ 0 := by
  sorry

end OMA.S_mo_443835
