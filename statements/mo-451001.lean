import Mathlib

/-! Source: https://mathoverflow.net/questions/451001 -/

namespace OMA.S_mo_451001

open MvPolynomial

/-- The coordinate form of the polynomial differential equation along a trajectory. -/
def solves {ι : Type*} (F : ι → MvPolynomial ι ℝ) (J : Set ℝ) (γ : ℝ → ι → ℝ) : Prop :=
  ∀ t ∈ J, ∀ i, HasDerivWithinAt (fun s => γ s i) (eval (γ t) (F i)) J t

/-- A polynomial differential equation admits a polynomial extension in which its original dynamics are conjugate to the dynamics on an invariant algebraic hyperplane. -/
theorem main : ∀ (n : ℕ) (F : Fin n → MvPolynomial (Fin n) ℝ),
  ∃ (G : Option (Fin n) → MvPolynomial (Option (Fin n)) ℝ)
    (P : MvPolynomial (Option (Fin n)) ℝ) (e : (Fin n → ℝ) ≃ₜ {x // eval x P = 0}),
    P ≠ 0 ∧ ∀ (J : Set ℝ) (γ : ℝ → Fin n → ℝ),
      (solves F J γ ↔ solves G J (fun t => (e (γ t)).val)) ∧
      e '' closure (γ '' J) = closure ((fun t => e (γ t)) '' J) := by sorry

end OMA.S_mo_451001
