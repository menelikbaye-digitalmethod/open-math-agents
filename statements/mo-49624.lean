import Mathlib

/-!
# Unitary elements of Hermitian cones and signed sums of squares

Source: https://mathoverflow.net/questions/49624

A Hermitian cone contains a unitary precisely when a combination with
positive coefficients has square a positive scalar matrix. This gives
a homogeneous quadratic feasibility test on the coefficients. For the
signed sum of squares in the question's edit, positive definiteness is
equivalent to injectivity of the positive collection of linear forms
and uniform domination of the negative energy by a factor below one.
-/

namespace OMA.S_mo_49624

open scoped Matrix

def combination {n k : ℕ} (A : Fin k → Matrix (Fin n) (Fin n) ℂ) (w : Fin k → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ∑ i, ((w i : ℝ) : ℂ) • A i

noncomputable def energy {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (x : Fin n → ℂ) : ℝ :=
  ∑ i, ‖(A *ᵥ x) i‖^2

theorem main :
    (∀ (n k : ℕ) (A : Fin k → Matrix (Fin n) (Fin n) ℂ), (∀ i, (A i).IsHermitian) →
      ((∃ w : Fin k → ℝ, (∀ i, 0 < w i) ∧ combination A w ∈ Matrix.unitaryGroup (Fin n) ℂ) ↔
        ∃ (w : Fin k → ℝ) (t : ℝ), (∀ i, 0 < w i) ∧ 0 < t ∧
          combination A w * combination A w = (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))) ∧
    (∀ (n p q : ℕ) (P : Matrix (Fin p) (Fin n) ℂ) (N : Matrix (Fin q) (Fin n) ℂ),
      (∀ x : Fin n → ℂ, x ≠ 0 → 0 < energy P x - energy N x) ↔
      (∀ x : Fin n → ℂ, P *ᵥ x = 0 → x = 0) ∧
      ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ x, energy N x ≤ ρ * energy P x) := by
  sorry

end OMA.S_mo_49624
