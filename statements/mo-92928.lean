import Mathlib

/-!
# Obstructions and constructions for averaging orientation-preserving affine maps
Source: https://mathoverflow.net/questions/92928
Credit: @RGerhardt-Pressmind
-/
namespace OMA.S_mo_92928
/-- A concrete orientation-preserving planar matrix diag(-1,-2) has no real
square root, despite having positive determinant. -/

theorem main :
(¬ ∃ a b c d : ℝ, a*a+b*c= -1 ∧ a*b+b*d=0 ∧ c*a+d*c=0 ∧ c*b+d*d= -2) ∧
(∀ (G : Type) [Group G] (t : G), t≠1 → t*t=1 →
 ¬ ∃ m : G → G → G, (∀ a b, m a b=m b a) ∧
   (∀ g a b, m (g*a) (g*b)=g*m a b)) ∧
(∀ (p q : ℝ), 0<p → 0<q → ∃! m : ℝ, 0 < m ∧ m*m=p*q) ∧
(∀ (X : Type) [MetricSpace X] [ProperSpace X] (n : ℕ) [NeZero n] (p : Fin n → X),
  ∃ m : X, ∀ z, (∑ i, dist m (p i)^2) ≤ ∑ i, dist z (p i)^2) := by
  sorry
end OMA.S_mo_92928
