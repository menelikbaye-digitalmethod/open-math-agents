import Mathlib

namespace OMA.S_mo_294378

def shiftCoeff (k : ℕ) (c : ℕ → ℂ) (j : ℕ) : ℂ :=
  if k ≤ j then c (j - k) else 0

/-- At x = x₀ + z the Laurent series is z⁻ᵐ times the power series with coefficients c. -/
def PoleSolution (a b x₀ : ℂ) (m : ℕ) (c : ℕ → ℂ) : Prop :=
  0 < m ∧ c 0 ≠ 0 ∧
  (∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, ‖z‖ < R → Summable (fun k => c k * z^k)) ∧
  ∀ j : ℕ,
    shiftCoeff m (fun k => ((k : ℂ) - m) * ((k : ℂ) - m - 1) * c k) j =
    a * shiftCoeff 2 (fun k => ∑ i ∈ Finset.range (k+1), c i * c (k-i)) j +
    (if j = 2*m + 2 then b*x₀ else 0) + (if j = 2*m + 3 then b else 0)

/-- The change of variables is Y(z) = s y(t z). -/
theorem main : ∀ a b : ℂ,
    ((∃ s t : ℂ, s ≠ 0 ∧ t ≠ 0 ∧ 6*t^2/s = a ∧ s*t^3 = b) ↔ a ≠ 0 ∧ b ≠ 0) ∧
    ∀ (x₀ : ℂ) (m : ℕ) (c : ℕ → ℂ), PoleSolution a b x₀ m c →
      m = 2 ∧ a * c 0 = 6 ∧ c 1 = 0 ∧ (c 0 = 1 ↔ a = 6) := by sorry

end OMA.S_mo_294378
