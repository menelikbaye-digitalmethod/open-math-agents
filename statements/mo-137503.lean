import Mathlib

/-!
# Uniqueness of the positive solution of two likelihood equations

Source: https://mathoverflow.net/questions/137503
Credit: @t1c1

For a time series X_0, ..., X_(N+1) of positive reals with N at least 1, the asker solves the two
equations below for rho and D and writes that the positive solution should be unique. main states
the uniqueness part: for every such series there is at most one pair (rho, D) with rho > 0 and
D > 0 solving both equations. The series is X : ℕ → ℝ, positive everywhere; only X_0, ..., X_(N+1)
enter the equations.
-/

namespace OMA.S_mo_137503

/-- First equation: the sum over n from 0 to N of 1 / (rho + D X_n ^ 2) equals the sum of
(X_(n+1) - X_n) ^ 2 / (rho + D X_n ^ 2) ^ 2. -/
def Eq1 (N : ℕ) (X : ℕ → ℝ) (ρ D : ℝ) : Prop :=
  ∑ n ∈ Finset.range (N + 1), 1 / (ρ + D * X n ^ 2) =
    ∑ n ∈ Finset.range (N + 1), (X (n + 1) - X n) ^ 2 / (ρ + D * X n ^ 2) ^ 2

/-- Second equation: the same two sums with each term multiplied by X_n ^ 2. -/
def Eq2 (N : ℕ) (X : ℕ → ℝ) (ρ D : ℝ) : Prop :=
  ∑ n ∈ Finset.range (N + 1), X n ^ 2 / (ρ + D * X n ^ 2) =
    ∑ n ∈ Finset.range (N + 1), X n ^ 2 * (X (n + 1) - X n) ^ 2 / (ρ + D * X n ^ 2) ^ 2

theorem main : ∀ N : ℕ, 1 ≤ N → ∀ X : ℕ → ℝ, (∀ n, 0 < X n) →
    {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ Eq1 N X p.1 p.2 ∧ Eq2 N X p.1 p.2}.Subsingleton := by
  sorry

end OMA.S_mo_137503
