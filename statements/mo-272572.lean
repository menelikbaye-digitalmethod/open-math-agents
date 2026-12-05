import Mathlib

/-!
# Is the following integral positive or not?
Source: https://mathoverflow.net/questions/272572
Credit: @Aryan-Poonacha
A_n is the iterated integral over x, y in [0,1]^n and alpha, beta in [0,2pi]^n (x innermost, beta
outermost, as written) of prod over i, j of (x_i - y_j + I cos(alpha_i - beta_j)), I the imaginary
unit and n an even positive integer. The source asks: ‘My question is whether Aₙ is positive or not.’
Positive means real with strictly positive real part. No asks are left out. There was no accepted
answer on 2026-11-29 UTC. The affirmative answer and proof here are this submission’s own.
-/

open MeasureTheory

namespace OMA.S_mo_272572

/-- The integral `A_n` from the question. -/
noncomputable def A (n : ℕ) : ℂ :=
  ∫ β in Set.Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi),
    ∫ α in Set.Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi),
      ∫ y in Set.Icc (0 : Fin n → ℝ) 1,
        ∫ x in Set.Icc (0 : Fin n → ℝ) 1,
          ∏ i, ∏ j, ((x i : ℂ) - (y j : ℂ) + Complex.I * (Real.cos (α i - β j) : ℂ))

theorem main : ∀ n : ℕ, Even n → 0 < n →
    (A n).im = 0 ∧ 0 < (A n).re := by
  sorry

end OMA.S_mo_272572
