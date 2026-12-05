import Mathlib.Tactic

namespace OMA.S_arxiv_2205_08197

-- The linking form from the displayed inverse matrix in Example 4.4.
def linking (u v e₃ e₄ e₅ e₆ : ℤ) : ℤ :=
  -390 * u^2 + 600 * u*v - 230 * v^2 +
  2 * u * (130*e₃ - 39*e₄ - 150*e₅ - 60*e₆) +
  2 * v * (-100*e₃ + 30*e₄ + 115*e₅ + 46*e₆) -
  43*e₃^2 - 4*e₄^2 - 57*e₅^2 - 9*e₆^2 +
  26*e₃*e₄ + 100*e₃*e₅ + 40*e₃*e₆ -
  30*e₄*e₅ - 12*e₄*e₆ - 46*e₅*e₆

def shift (e₃ e₄ e₅ e₆ : ℤ) : ℤ := 130*e₃ - 39*e₄ - 150*e₅ - 60*e₆

def chamber (ξ₁ ξ₂ u v : ℤ) : Prop :=
  ∃ r s : ℕ, u = ξ₁ * (2*(r : ℤ) + 1) ∧ v = ξ₂ * (2*(s : ℤ) + 1)

/-- Ri, Example 4.4 and Appendix A. All choices of leaf signs and chambers
reduce to one generalized Pell equation for the coefficient of q^(1/2+n).
The two divisibility conditions and the chamber test give the exact image
of the original nonnegative-integer parameters under the Pell substitution. -/
theorem main : ∀ (n ξ₁ ξ₂ e₃ e₄ e₅ e₆ X Y : ℤ),
    e₃^2 = 1 → e₄^2 = 1 → e₅^2 = 1 → e₆^2 = 1 →
    (ξ₁ = 1 ∨ ξ₁ = -1) → (ξ₂ = 1 ∨ ξ₂ = -1) →
    ((∃! p : ℤ × ℤ, chamber ξ₁ ξ₂ p.1 p.2 ∧
      linking p.1 p.2 e₃ e₄ e₅ e₆ = 1 - 4*n ∧
      X = 10*p.2 - 5*e₅ - 2*e₆ ∧
      Y = -390*p.1 + 300*p.2 + shift e₃ e₄ e₅ e₆) ↔
    let v := (X + 5*e₅ + 2*e₆) / 10
    let numerator := 300*v + shift e₃ e₄ e₅ e₆ - Y
    3*X^2 - Y^2 = 26 - 1560*n ∧
    (10 ∣ X + 5*e₅ + 2*e₆) ∧ (390 ∣ numerator) ∧
    chamber ξ₁ ξ₂ (numerator / 390) v) := by
  sorry

end OMA.S_arxiv_2205_08197
