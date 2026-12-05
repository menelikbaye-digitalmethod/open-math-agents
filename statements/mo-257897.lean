import Mathlib

/-! # Spectrum of perturbed differential operators
Source: https://mathoverflow.net/questions/257897

Without specifying the operator domains the coefficient cannot determine the
eigenpairs, nor force convergence to the spectrum of the specified limit
realization. We use the interval (0,π), with the Neumann realization along
the sequence and the Dirichlet realization at the limit. `Mode` is the
classical eigenfunction equation in flux form; `bc` imposes the domain's
boundary condition. For the constant coefficient on this interval the
usual L² eigenfunctions have classical representatives.
-/
namespace OMA.S_mo_257897
open Set Filter Topology

def Mode (k : ℝ → ℝ) (bc : (ℝ → ℝ) → Prop) (a : ℝ) (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Icc 0 Real.pi) ∧ (∃ x ∈ Ioo 0 Real.pi, u x ≠ 0) ∧ bc u ∧
  ∀ x ∈ Ioo 0 Real.pi, DifferentiableAt ℝ u x ∧
    HasDerivAt (fun y => k y * deriv u y) (-(a * u x)) x

def D (u : ℝ → ℝ) : Prop := u 0 = 0 ∧ u Real.pi = 0

def N (u : ℝ → ℝ) : Prop := HasDerivAt u 0 0 ∧ HasDerivAt u 0 Real.pi

theorem main : ∃ (k : ℝ → ℝ) (kn : ℕ → ℝ → ℝ),
    (∀ x, k x = 1) ∧ (∀ n, kn n = k) ∧
    (∀ n, Mode (kn n) N 0 (fun _ => 1)) ∧ Mode k D 1 Real.sin ∧
    (¬ ∃ u, Mode k D 0 u) ∧ (¬ ∃ a, Mode k D a (fun _ => 1)) ∧
    ¬ ∃ a u, Mode k D a u ∧ Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 a) := by sorry
end OMA.S_mo_257897
