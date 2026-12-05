import Mathlib

/-! # Make inference on parameter λ in Box-Cox transformation by MLE method
https://mathoverflow.net/questions/441649
-/
namespace OMA.S_mo_441649
open scoped BigOperators

noncomputable def boxCox (l x : ℝ) : ℝ := if l = 0 then Real.log x else (x ^ l - 1) / l

/-- The conventional Box–Cox Gaussian likelihood criterion, with common transformed
mean and variance: multiply the normal density and the Jacobian at each observation. -/
noncomputable def likelihood {n : ℕ} (y : Fin n → ℝ) (l μ v : ℝ) : ℝ :=
  ∏ i, (Real.exp (-((boxCox l (y i) - μ)^2) / (2*v)) /
    Real.sqrt (2 * Real.pi * v)) * (y i) ^ (l - 1)

/-- Log likelihood with the parameter-independent term `-n log(2π)/2` omitted. -/
noncomputable def logLik {n : ℕ} (y : Fin n → ℝ) (l μ v : ℝ) : ℝ :=
  (l-1)*(∑ i, Real.log (y i)) - (n : ℝ)/2 * Real.log v - (∑ i, (boxCox l (y i) - μ)^2)/(2*v)

theorem main : ∀ {n : ℕ} (y : Fin n → ℝ), (∀ i, 0 < y i) →
    (∃ i j, y i ≠ y j) →
    let m : ℝ → ℝ := fun l => (∑ i, boxCox l (y i)) / n
    let s : ℝ → ℝ := fun l => (∑ i, (boxCox l (y i) - m l)^2) / n
    let p : ℝ → ℝ := fun l => (l-1) * (∑ i, Real.log (y i)) - (n : ℝ)/2 * Real.log (s l)
    (∀ l x, 0 < x → HasDerivAt (boxCox l) (x ^ (l-1)) x) ∧
    (∀ l μ v, 0 < v → 0 < likelihood y l μ v ∧
      Real.log (likelihood y l μ v) = logLik y l μ v - (n : ℝ)/2 * Real.log (2 * Real.pi)) ∧
    (∀ l, 0 < s l ∧ logLik y l (m l) (s l) = p l - n/2 ∧
      ∀ μ v, 0 < v → logLik y l μ v ≤ logLik y l (m l) (s l)) ∧
    (∀ l, (∀ t, p t ≤ p l) ↔
      ∀ t μ v, 0 < v → likelihood y t μ v ≤ likelihood y l (m l) (s l)) := by sorry

end OMA.S_mo_441649
