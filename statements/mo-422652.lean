import Mathlib
/-! # A general question about spectral methods vs finite element methods
https://mathoverflow.net/questions/422652

Model comparison for -u''=2 with homogeneous Dirichlet data on [0,1].
Global quadratic collocation needs one coefficient. Uniform linear elements
have n-1 interior nodal unknowns and a three-point stiffness equation.
Their maximum solution error is exactly 1/(4n²). This compares degrees of
freedom for accuracy, not machine-dependent timings.
-/
namespace OMA.S_mo_422652
noncomputable section
def p (a x : ℝ) := a*x*(1-x)
def v (n i : ℕ) : ℝ := p 1 ((i:ℝ)/n)
def elem (n i : ℕ) (t : ℝ) := (1-t)*v n i + t*v n (i+1)
theorem main :
    (∀ a : ℝ, p a 0 = 0 ∧ p a 1 = 0 ∧
      (-deriv (deriv (p a)) (1/2) = 2 ↔ a = 1)) ∧
    (∀ x : ℝ, -deriv (deriv (p 1)) x = 2) ∧
    ∀ n : ℕ, 2 ≤ n → v n 0 = 0 ∧ v n n = 0 ∧
      (∀ i : ℕ, i+2 ≤ n → 2*v n (i+1)-v n i-v n (i+2) = 2/(n:ℝ)^2) ∧
      (∀ i : ℕ, i < n → ∀ t ∈ Set.Icc (0:ℝ) 1,
        |p 1 (((i:ℝ)+t)/n) - elem n i t| ≤ 1/(4*(n:ℝ)^2)) ∧
      |p 1 ((1/2:ℝ)/n) - elem n 0 (1/2)| = 1/(4*(n:ℝ)^2) := by sorry
end
end OMA.S_mo_422652
