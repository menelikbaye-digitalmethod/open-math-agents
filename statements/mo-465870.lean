import Mathlib

/-!
# A determinant inequality for an ordered exponential

Source: https://mathoverflow.net/questions/465870 (Pavel Gubkin).
Credit: @matteson

The source explicitly retracts coefficientwise positivity. This statement is
its remaining Weaker question: F(1) >= 1 + a₂. We use the source's formula
for a₂ as the sum of the variances of the two doubled primitives. The interval
has length one, so these variances need no additional normalizing factor.

The ordered exponential is specified by its defining initial-value problem.
Functions on [0,1] are represented by arbitrary extensions to the real line;
all continuity, derivatives, and integrals in the statement are restricted to
[0,1]. Derivatives at endpoints are taken within that interval.
-/

namespace OMA.S_mo_465870

open scoped Matrix.Norms.Elementwise

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

/-- The real symmetric trace-zero coefficient matrix. -/
def coefficient (a b : ℝ → ℝ) (t : ℝ) : Mat :=
  !![a t, b t; b t, -a t]

/-- The source's g_a(t) = 2 integral from zero to t of a. -/
noncomputable def primitive (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * ∫ u in (0 : ℝ)..t, a u

/-- Variance with respect to uniform measure on the unit interval. -/
noncomputable def unitVariance (g : ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..1, (g t) ^ 2) - (∫ t in (0 : ℝ)..1, g t) ^ 2

/-- The explicit second Taylor coefficient given in the source. -/
noncomputable def secondCoefficient (a b : ℝ → ℝ) : ℝ :=
  unitVariance (primitive a) + unitVariance (primitive b)

/-- A classical solution of the defining linear initial-value problem, entry by entry. -/
def IsOrderedExponential (a b : ℝ → ℝ) (X : ℝ → Mat) : Prop :=
  ContinuousOn X (Set.Icc 0 1) ∧ X 0 = 1 ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin 2,
      HasDerivWithinAt (fun u => X u i j)
        ((coefficient a b t * X t) i j) (Set.Icc 0 1) t

/-- The source's F(1), using the real transpose and interval integral. -/
noncomputable def determinantIntegral (X : ℝ → Mat) : ℝ :=
  Matrix.det (∫ t in (0 : ℝ)..1, X t * (X t).transpose)

/-- The source's remaining determinant lower-bound question. -/
theorem main :
    ∀ a b : ℝ → ℝ,
      ContinuousOn a (Set.Icc 0 1) → ContinuousOn b (Set.Icc 0 1) →
      ∀ X : ℝ → Mat, IsOrderedExponential a b X →
        1 + secondCoefficient a b ≤ determinantIntegral X := by
  sorry

end OMA.S_mo_465870
