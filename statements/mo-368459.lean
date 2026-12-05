import Mathlib

/-! # Approximation of vector field by vector fields with all trajectories closed
https://mathoverflow.net/questions/368459

A sufficient condition among the given fields is an axisymmetric pure swirl. -/
namespace OMA.S_mo_368459
abbrev V := ℝ × ℝ × ℝ

def Solenoidal (j : V → V) : Prop := ∀ p, ((fderiv ℝ j p) (1,0,0)).1 + ((fderiv ℝ j p) (0,1,0)).2.1 + ((fderiv ℝ j p) (0,0,1)).2.2 = 0

/-- For smooth fields, uniqueness of integral curves makes a global periodic solution through each point equivalent to periodicity of all maximal trajectories. -/
def ClosedOrbits (j : V → V) : Prop := ∀ p, ∃ c : ℝ → V, c 0 = p ∧ (∀ t, HasDerivAt c (j (c t)) t) ∧ ∃ T : ℝ, 0 < T ∧ Function.Periodic c T

theorem main : ∀ j : V → V, ContDiff ℝ (⊤ : ℕ∞) j → HasCompactSupport j → Solenoidal j →
  (∃ a : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) a ∧ HasCompactSupport a ∧ ∀ x y z, j (x,y,z) = (-(a (x^2+y^2,z))*y, a (x^2+y^2,z)*x, 0)) →
  ∃ s : ℕ → V → V, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (s n) ∧ HasCompactSupport (s n) ∧ Solenoidal (s n) ∧ ClosedOrbits (s n)) ∧
    ∀ k ≤ 2, TendstoUniformly (fun n => iteratedFDeriv ℝ k (s n)) (iteratedFDeriv ℝ k j) Filter.atTop := by sorry
end OMA.S_mo_368459
