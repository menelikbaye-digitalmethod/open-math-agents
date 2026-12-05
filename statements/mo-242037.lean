import Mathlib

/-!
# Solving a system of Laplace equations
[Source](https://mathoverflow.net/questions/242037)

We formalize the existence of nonzero smooth solutions `(u₀, u₁)` on a smooth domain
`Ω ⊂ ℝⁿ` to the coupled Laplace system
`Δ u₁ = C₁ ∂ᵢⱼ u₀`, `Δ u₀ = C₀ u₁`
with homogeneous Dirichlet boundary conditions `u₀|_{∂Ω} = 0` and `u₁|_{∂Ω} = 0`,
for any dimension `n ≥ 1`, any indices `i, j : Fin n`, and any nonzero constants
`C₀, C₁ ∈ ℝ` (with `C₀ * C₁ < 0` when `i = j`).
-/

namespace OMA.S_mo_242037

open scoped ContDiff

/-- Partial derivative `∂u / ∂xᵢ` of a function `u : (Fin n → ℝ) → ℝ`. -/
noncomputable def partialDeriv {n : ℕ} (i : Fin n) (u : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  lineDeriv ℝ u x (Pi.single i 1)

/-- Laplacian `Δ u = ∑ k, ∂²u / ∂xₖ²` of a function `u : (Fin n → ℝ) → ℝ`. -/
noncomputable def laplacian {n : ℕ} (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, partialDeriv k (partialDeriv k u) x

/-- A domain `Ω ⊂ ℝⁿ` has a smooth boundary if it admits a global smooth defining
function `φ ∈ C^∞(ℝⁿ, ℝ)` with `Ω = {φ > 0}`, `∂Ω = {φ = 0}`, and `Dφ(x) ≠ 0` on `∂Ω`. -/
def HasSmoothBoundary {n : ℕ} (Ω : Set (Fin n → ℝ)) : Prop :=
  ∃ φ : (Fin n → ℝ) → ℝ,
    ContDiff ℝ ∞ φ ∧
    (∀ x, x ∈ Ω ↔ 0 < φ x) ∧
    (∀ x, x ∈ frontier Ω ↔ φ x = 0) ∧
    (∀ x ∈ frontier Ω, fderiv ℝ φ x ≠ 0)

theorem main :
    ∀ (n : ℕ) (i j : Fin n) (C₀ C₁ : ℝ),
      C₀ ≠ 0 → C₁ ≠ 0 → (i = j → C₀ * C₁ < 0) →
      ∃ (Ω : Set (Fin n → ℝ)) (u₀ u₁ : (Fin n → ℝ) → ℝ),
        IsOpen Ω ∧
        Ω.Nonempty ∧
        Convex ℝ Ω ∧
        HasSmoothBoundary Ω ∧
        ContDiff ℝ ∞ u₀ ∧
        ContDiff ℝ ∞ u₁ ∧
        (∃ x ∈ Ω, u₀ x ≠ 0) ∧
        (∃ x ∈ Ω, u₁ x ≠ 0) ∧
        (∀ x ∈ frontier Ω, u₀ x = 0 ∧ u₁ x = 0) ∧
        (∀ x ∈ Ω, laplacian u₁ x = C₁ * partialDeriv i (partialDeriv j u₀) x) ∧
        (∀ x ∈ Ω, laplacian u₀ x = C₀ * u₁ x) := by
  sorry

end OMA.S_mo_242037
