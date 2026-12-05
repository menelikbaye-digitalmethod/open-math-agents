import Mathlib

/-!
# Density of odd and even eigenstates of an integral operator

Source: https://mathoverflow.net/questions/146505
Credit: @Andyi955

Question (MathOverflow 146505, 2013):
Consider an integral operator `(K f)(x) = ∫_{-1}^{1} K(x - y) f(y) dy`, where the kernel
`K(-x) = K(x)` is an even function. Let `λ_n` be the ordered eigenvalues of `K` and `f_n(x)` the
corresponding eigenfunctions, which are either odd or even functions.

The post asks two questions:
1. Is it generally true that the eigenfunctions alternate in parity, i.e., if `f_n` is even then
   `f_{n+1}` is odd and vice versa?
2. Can one prove that the density of eigenvalues corresponding to even eigenfunctions equals the
   density of states corresponding to odd eigenfunctions?

`main` formalizes the first question (parity alternation of consecutive eigenvalues) under strong
regularity and positivity assumptions on the kernel `K`: smooth (`ContDiff ℝ ⊤`), even, strictly
positive everywhere, and strictly positive definite on continuous functions on `[-1, 1]`.

Conventions:
* For a continuous kernel `K : ℝ → ℝ`, `integralOp K f x = ∫ y in (-1 : ℝ)..1, K (x - y) * f y`.
* Because every nonzero `L²([-1, 1])` eigenfunction of a continuous convolution kernel agrees
  almost everywhere with a unique continuous (in fact smooth) function on `ℝ`, eigenfunctions are
  formalized as continuous functions `f : ℝ → ℝ` not identically zero on `[-1, 1]` satisfying
  `integralOp K f x = μ * f x` for all `x ∈ [-1, 1]`.
* Two eigenvalues `μ₁ > μ₂ > 0` are consecutive when no eigenvalue `μ` satisfies `μ₂ < μ < μ₁`.
* Each eigenvalue `μᵢ` is assumed simple (one-dimensional eigenspace on `[-1, 1]`), ensuring every
  eigenfunction for `μᵢ` has definite parity (even or odd on `[-1, 1]`).
* Question 2 (asymptotic density of states) is not formalized here.
-/

namespace OMA.S_mo_146505

/-- The convolution integral operator `(T_K f)(x) = ∫_{-1}^{1} K(x - y) f(y) dy`. -/
noncomputable def integralOp (K f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (-1 : ℝ)..1, K (x - y) * f y

/-- A kernel `K` is strictly positive definite on `[-1, 1]` if `⟨f, T_K f⟩ > 0` for every
continuous function `f` not identically zero on `[-1, 1]`. -/
def IsStrictlyPositiveDefinite (K : ℝ → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → (∃ x ∈ Set.Icc (-1 : ℝ) 1, f x ≠ 0) →
    0 < ∫ x in (-1 : ℝ)..1, f x * integralOp K f x

/-- `f` is a continuous eigenfunction of `integralOp K` on `[-1, 1]` with eigenvalue `μ`. -/
def IsEigenfunction (K : ℝ → ℝ) (μ : ℝ) (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ (∃ x ∈ Set.Icc (-1 : ℝ) 1, f x ≠ 0) ∧
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, integralOp K f x = μ * f x

/-- `μ` is an eigenvalue of `integralOp K`. -/
def IsEigenvalue (K : ℝ → ℝ) (μ : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, IsEigenfunction K μ f

/-- `μ` is a simple eigenvalue of `integralOp K`: all eigenfunctions for `μ` are scalar multiples
of one another on `[-1, 1]`. -/
def IsSimpleEigenvalue (K : ℝ → ℝ) (μ : ℝ) : Prop :=
  IsEigenvalue K μ ∧
    ∀ f g : ℝ → ℝ, IsEigenfunction K μ f → IsEigenfunction K μ g →
      ∃ c : ℝ, ∀ x ∈ Set.Icc (-1 : ℝ) 1, g x = c * f x

/-- `f` is even on `[-1, 1]`. -/
def IsEvenOn (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc (-1 : ℝ) 1, f (-x) = f x

/-- `f` is odd on `[-1, 1]`. -/
def IsOddOn (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc (-1 : ℝ) 1, f (-x) = -f x

/-- Question 1 of MathOverflow 146505: for every smooth, even, strictly positive, strictly positive
definite kernel `K`, must consecutive simple positive eigenvalues `μ₁ > μ₂ > 0` have eigenfunctions
of opposite parity? -/
theorem main :
    ∀ (K : ℝ → ℝ),
      ContDiff ℝ ⊤ K →
      (∀ t : ℝ, K (-t) = K t) →
      (∀ t : ℝ, 0 < K t) →
      IsStrictlyPositiveDefinite K →
      ∀ (μ₁ μ₂ : ℝ), 0 < μ₂ → μ₂ < μ₁ →
        IsSimpleEigenvalue K μ₁ →
        IsSimpleEigenvalue K μ₂ →
        (∀ μ : ℝ, μ₂ < μ → μ < μ₁ → ¬ IsEigenvalue K μ) →
        ∀ f₁ f₂ : ℝ → ℝ,
          IsEigenfunction K μ₁ f₁ →
          IsEigenfunction K μ₂ f₂ →
          (IsEvenOn f₁ ↔ IsOddOn f₂) := by
  sorry

end OMA.S_mo_146505
