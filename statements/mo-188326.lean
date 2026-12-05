import Mathlib

namespace OMA.S_mo_188326

open scoped BigOperators ContDiff

noncomputable section

abbrev Point (n : ℕ) := Fin n → ℝ

def axis {n : ℕ} (i : Fin n) : Point n := Pi.single i 1

def partialDeriv {n : ℕ} (f : Point n → ℝ) (x : Point n) (i : Fin n) : ℝ :=
  fderiv ℝ f x (axis i)

def normalDerivative {n : ℕ} (f ρ : Point n → ℝ) (x : Point n) : ℝ :=
  ∑ i, partialDeriv f x i * partialDeriv ρ x i

/-- A bounded regular domain, with outward conormal given by the differential of `ρ`. -/
def RegularDomain {n : ℕ} (ρ : Point n → ℝ) : Prop :=
  ContDiff ℝ ∞ ρ ∧
    {x | ρ x < 0}.Nonempty ∧ IsCompact (closure {x | ρ x < 0}) ∧
    ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0

/-- In coordinates the positive definite matrix field is the inverse metric density
`sqrt (det g) • g⁻¹`. In dimension two its determinant is one. -/
def HarmonicMetric {n : ℕ} (f : Point n → ℝ) : Prop :=
  ∃ A : Point n → Matrix (Fin n) (Fin n) ℝ,
    (∀ i j, ContDiff ℝ ∞ (fun x => A x i j)) ∧
    (∀ x, (A x).PosDef) ∧
    (n = 2 → ∀ x, (A x).det = 1) ∧
    ∀ x, (∑ i, partialDeriv (fun y => ∑ j, A y i j * partialDeriv f y j) x i) = 0

theorem main :
    ∀ (n : ℕ), 1 < n → ∀ f : Point n → ℝ, ContDiff ℝ ∞ f →
      (∀ ρ : Point n → ℝ, RegularDomain ρ →
        (∃ x, ρ x = 0 ∧ 0 < normalDerivative f ρ x) ∧
        (∃ x, ρ x = 0 ∧ normalDerivative f ρ x < 0)) →
      HarmonicMetric f := by sorry

end

end OMA.S_mo_188326
