import Mathlib

namespace OMA.S_mo_127976

open Set

def openCube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.univ.pi (fun _ => Ioo 0 1)

def closedCube (n : ℕ) : Set (Fin n → ℝ) :=
  Icc 0 1

/-- The Laplacian is the sum of the second derivatives along the coordinate lines. -/
noncomputable def cubeLaplacian {n : ℕ} (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, deriv (deriv (fun t => u (Function.update x i t))) (x i)

/-- MathOverflow 127976 asks how the maximum of the Dirichlet solution scales on unit
cubes. The value at the center has order 1 / log (2n), and the upper bound holds on the
whole cube. Douglas Zare's answer suggests a Brownian exit-time approach. -/
theorem main : ∀ (n : ℕ), 0 < n → ∀ u : (Fin n → ℝ) → ℝ,
    ContinuousOn u (closedCube n) → ContDiffOn ℝ 2 u (openCube n) →
    (∀ x ∈ closedCube n \ openCube n, u x = 0) →
    (∀ x ∈ openCube n, -cubeLaplacian u x = 1) →
    1 / (32 * Real.log (2 * n)) ≤ u (fun _ => 1 / 2) ∧
    ∀ x ∈ closedCube n, u x ≤ 3 / (2 * Real.log (2 * n)) := by
  sorry

end OMA.S_mo_127976
