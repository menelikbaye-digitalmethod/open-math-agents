import Mathlib

/-!
# Complete solution set of a convolutional equation

Source: https://mathoverflow.net/questions/190979 (user64076, 17 December 2014).

Functions live on the interval `I = [-1/2, 1/2]`, with the orthonormal even basis
`φ₀ = 1`, `φ₁(x) = √2 cos(2πx)`. The question conjectures: for a fixed real pair
`(α₀, α₁)` with `α₀ ≠ 0`, every real valued even function `f` on `I` satisfying the functional
equation `f ⊛ ln f = α₀ + α₁ φ₁` is either `f = β₀ + β₁ φ₁` or `f = γ₀ exp(γ₁ φ₁)` for some
constants `β₀, β₁, γ₀, γ₁`, where the convolution is circular over `I`.

Circular convolution over `I` is modelled on `1`-periodic functions on `ℝ` (the periodic
extensions of functions on `I`): `circConv f g x = ∫_{-1/2}^{1/2} f (x - y) g y dy`. Since
`ln f` must make sense, `f` is taken positive; it is also taken continuous, so that all the
integrals exist. These extra hypotheses only weaken the conjecture.

The statement records that the conjecture is false, as the answer on the source page
indicates: there are positive continuous even solutions with only the Fourier modes
`1, cos(2πx), cos(4πx)` that are of neither form.
-/

namespace OMA.S_mo_190979

open Real

/-- The basis function `φ₁(x) = √2 cos(2πx)`. -/
noncomputable def φ₁ (x : ℝ) : ℝ := √2 * Real.cos (2 * π * x)

/-- Circular convolution over `[-1/2, 1/2]` of two `1`-periodic functions. -/
noncomputable def circConv (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (-1 / 2 : ℝ)..(1 / 2), f (x - y) * g y

/-- The conjecture fails. -/
theorem main :
    ¬ ∀ α₀ α₁ : ℝ, α₀ ≠ 0 → ∀ f : ℝ → ℝ, Continuous f → Function.Periodic f 1 →
      (∀ x, f (-x) = f x) → (∀ x, 0 < f x) →
      (∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
        circConv f (fun y => Real.log (f y)) x = α₀ + α₁ * φ₁ x) →
      (∃ β₀ β₁ : ℝ, ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), f x = β₀ + β₁ * φ₁ x) ∨
      (∃ γ₀ γ₁ : ℝ, ∀ x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), f x = γ₀ * Real.exp (γ₁ * φ₁ x)) := by
  sorry

end OMA.S_mo_190979
