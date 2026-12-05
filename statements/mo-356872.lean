import Mathlib

namespace OMA.S_mo_356872

open MeasureTheory FourierTransform
open scoped ContDiff

/-- Two-dimensional Euclidean space `ℝ²`. -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- Directional derivative `∂f/∂X` of a function `f : ℝ² → ℂ` along a vector field `X : ℝ² → ℝ²`. -/
noncomputable def dirDeriv (X : R2 → R2) (f : R2 → ℂ) (x : R2) : ℂ :=
  fderiv ℝ f x (X x)

/-- Partial derivative along coordinate `j : Fin 2`. -/
noncomputable def partialDeriv (j : Fin 2) (g : R2 → ℂ) (ξ : R2) : ℂ :=
  fderiv ℝ g ξ (EuclideanSpace.single j (1 : ℝ))

/-- Iterated partial derivative `∂₀^a ∂₁^b g`. -/
noncomputable def iterPartialDeriv (a b : ℕ) (g : R2 → ℂ) : R2 → ℂ :=
  (partialDeriv 0)^[a] ((partialDeriv 1)^[b] g)

/-- Multi-indices `(a, b)` of total order `a + b ≤ m`. -/
def multiIndicesLe (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun α => α.1 + α.2 ≤ m)

/-- Multi-indices `(a, b)` of total order `a + b = m`. -/
def multiIndicesEq (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun α => α.1 + α.2 = m)

/-- A linear partial differential operator of order `m` on `ℝ²` with coefficients `a`. -/
noncomputable def diffOp (m : ℕ) (a : ℕ × ℕ → R2 → ℂ) (g : R2 → ℂ) (ξ : R2) : ℂ :=
  ∑ α ∈ multiIndicesLe m, a α ξ * iterPartialDeriv α.1 α.2 g ξ

/-- Principal symbol of order `m` of a linear partial differential operator with coefficients `a`. -/
def principalSymbol (m : ℕ) (a : ℕ × ℕ → R2 → ℂ) (ξ η : R2) : ℂ :=
  ∑ α ∈ multiIndicesEq m, a α ξ * (η 0 : ℂ) ^ α.1 * (η 1 : ℂ) ^ α.2

/-- MathOverflow #356872 (Elliptic foliations of the plane):
A 1-dimensional foliation of `ℝ²` is called elliptic if it admits a non-vanishing smooth tangent
vector field `X` such that the directional derivative `D(f) = ∂f/∂X` keeps invariant the Schwartz
space `𝓢(ℝ², ℂ)` and the conjugated operator `𝓕⁻¹ D 𝓕` represents an elliptic differential
operator on all of `ℝ²`. Does there exist an elliptic foliation of `ℝ²`? -/
theorem main :
    ∃ (X : R2 → R2),
      ContDiff ℝ ∞ X ∧
      (∀ x : R2, X x ≠ 0) ∧
      (∀ f : SchwartzMap R2 ℂ, ∃ Df : SchwartzMap R2 ℂ, ∀ x : R2, Df x = dirDeriv X f x) ∧
      ∃ (m : ℕ) (a : ℕ × ℕ → R2 → ℂ),
        (∀ α ∈ multiIndicesLe m, ContDiff ℝ ∞ (a α)) ∧
        (∀ ξ η : R2, η ≠ 0 → principalSymbol m a ξ η ≠ 0) ∧
        (∀ g : SchwartzMap R2 ℂ, ∀ ξ : R2,
          𝓕⁻ (dirDeriv X (𝓕 (g : R2 → ℂ))) ξ = diffOp m a g ξ) := by
  sorry

end OMA.S_mo_356872
