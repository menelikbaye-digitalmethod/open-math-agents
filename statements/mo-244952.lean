import Mathlib
/-! # A priori estimates for elliptic operators
https://mathoverflow.net/questions/244952

Fourier realization on the fixed standard circle, with complex scalars, p=2 and m=2.
The multiplier of -d²/dx²+t is n²+t. The H² norm is the Bessel potential norm.
The Rellich inclusion is the same map for the entire family. -/
namespace OMA.S_mo_244952
noncomputable section
def wt (n : ℤ) : ℝ := (n : ℝ)^2
def energy (s : ℝ) (u : ℤ → ℂ) (n : ℤ) : ℝ := ((wt n + s) * ‖u n‖)^2
def H2 (u : ℤ → ℂ) := Summable (energy 1 u)
def N (s : ℝ) (u : ℤ → ℂ) := Real.sqrt (∑' n, energy s u n)
def weakNorm (u : ℤ → ℂ) := Real.sqrt (∑' n, ‖u n‖^2)
/-- Uniform first estimate, trivial kernel, and exact best reduced estimate 1/t. -/
theorem main : ∀ t : ℝ, 0 < t → t ≤ 1 →
 (∀ u, H2 u → N 1 u ≤ 2 * (weakNorm u + N t u)) ∧
 (∀ u, H2 u → N t u = 0 → u = 0) ∧
 (∀ K : ℝ, (∀ u, H2 u → N 1 u ≤ K * N t u) ↔ 1/t ≤ K) := by sorry
end
end OMA.S_mo_244952
