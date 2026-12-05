import Mathlib
/-!
# An upper bound for a average of a function in Lp([0,1))
Source: https://mathoverflow.net/questions/185925
Credit: @Aryan-Poonacha
Ask: Is it true that ‖f - Fₙ‖ₚ ≤ sup over |t| ≤ λⁿ of ‖f(·+t) - f(·)‖ₚ?
The follow-up asking for other estimates is left out. The source had no accepted
answer on 2026-11-29 UTC. The answer and proof here are this submission’s own.
Each interval partition is listed by increasing endpoints. The finite-p norms are written
using their integral formula on [0,1), with translations evaluated on the periodic function.
-/
namespace OMA.S_mo_185925

open MeasureTheory

theorem main :
    ¬ (∀ (p : ℝ) (f : ℝ → ℂ) (q : ℝ) (b : ℕ → ℕ → ℝ),
      1 < p → Function.Periodic f 1 →
      MemLp f (ENNReal.ofReal p) (volume.restrict (Set.Ico (0 : ℝ) 1)) →
      0 < q → q < 1 →
      (∀ n : ℕ, b n 0 = 0 ∧ b n (2 ^ n) = 1 ∧
        ∀ j : ℕ, j < 2 ^ n →
          b n j < b n (j + 1) ∧ b n (j + 1) - b n j ≤ q ^ n) →
      ∀ (n : ℕ) (F : ℝ → ℂ),
        (∀ j : ℕ, j < 2 ^ n → ∀ x ∈ Set.Ico (b n j) (b n (j + 1)),
          F x = (b n (j + 1) - b n j)⁻¹ •
            (∫ y in Set.Ico (b n j) (b n (j + 1)), f y)) →
        (∫ x in Set.Ico (0 : ℝ) 1, ‖f x - F x‖ ^ p) ^ (p⁻¹) ≤
          ⨆ t : {s : ℝ // |s| ≤ q ^ n},
            (∫ x in Set.Ico (0 : ℝ) 1, ‖f (x + (t : ℝ)) - f x‖ ^ p) ^ (p⁻¹)) := by
  sorry

end OMA.S_mo_185925
