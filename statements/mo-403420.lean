import Mathlib
/-!
# Almost every m × n real matrix is Dirichlet approximable
Source: https://mathoverflow.net/questions/403420
Does $D_{m,n}$ necessarily have full measure?
I omit the closing question about proof methods.
No answer had been accepted on 2026-11-29 UTC. The answer and proof here are my own.
Credit: @Aryan-Poonacha
Matrices carry product Lebesgue measure and finite coordinate vectors carry the maximum norm.
The two strict inequalities must hold at every sufficiently large real threshold.
-/
namespace OMA.S_mo_403420

open MeasureTheory

theorem main : ∀ (m n : ℕ), 0 < m → 0 < n → (m, n) ≠ (1, 1) →
    ∀ᵐ A ∂(volume : Measure (Fin m → Fin n → ℝ)),
      ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
        ∃ (p : Fin m → ℤ) (q : Fin n → ℤ),
          (p, q) ≠ (0, 0) ∧
          ‖Matrix.mulVec A (fun j => (q j : ℝ)) - (fun i => (p i : ℝ))‖ ^ m < 1 / T ∧
          ‖(fun j : Fin n => (q j : ℝ))‖ ^ n < T := by
  sorry

end OMA.S_mo_403420
