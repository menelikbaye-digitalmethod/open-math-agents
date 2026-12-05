import Mathlib

/-!
# Unique solution of a nonlinear system from the Showcase Showdown game

Source: https://mathoverflow.net/questions/396478
Credit: Sudharsan Rajendiran

The asker states the following result (needed to compute a Nash equilibrium) and asks for a proof.
For every integer n > 1 the system

  (1 + e^x (x - 1))^(n-2) = (e^y ((1 + e^x (y - 1))^n - 1) + e^x n)
                             / (e^x (1 + e^y (y - 1)) n (1 + e^x (n - 2 + x))),
  (1 + e^x (x - 1))^(n-1) = ((1 + e^x (y - 1))^n - 1 + e^x (1 + e^x (y - 1))^(n-1) n)
                             / (e^x (1 + e^y (y - 1)) n)

has a unique solution (x, y) = (ε_n, δ_n) ∈ [0,1] × [0,1] with δ_n > ε_n.

Formalization conventions: unknowns x, y are real; uniqueness is `∃!` over pairs in [0,1]²
with y > x. Under these constraints y > 0, so every denominator is positive (1 + e^y (y - 1) > 0
for y ≠ 0), and Lean's convention for division by zero plays no role.
-/

namespace OMA.S_mo_396478

open Real

/-- The system of the question, for the pair p = (x, y). -/
def IsSol (n : ℕ) (p : ℝ × ℝ) : Prop :=
  (1 + exp p.1 * (p.1 - 1)) ^ (n - 2) =
      (exp p.2 * ((1 + exp p.1 * (p.2 - 1)) ^ n - 1) + exp p.1 * n) /
        (exp p.1 * (1 + exp p.2 * (p.2 - 1)) * n * (1 + exp p.1 * ((n : ℝ) - 2 + p.1))) ∧
    (1 + exp p.1 * (p.1 - 1)) ^ (n - 1) =
      ((1 + exp p.1 * (p.2 - 1)) ^ n - 1 + exp p.1 * (1 + exp p.1 * (p.2 - 1)) ^ (n - 1) * n) /
        (exp p.1 * (1 + exp p.2 * (p.2 - 1)) * n)

theorem main :
    ∀ n : ℕ, 1 < n →
      ∃! p : ℝ × ℝ, p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ p.1 < p.2 ∧
        IsSol n p := by
  sorry

end OMA.S_mo_396478
