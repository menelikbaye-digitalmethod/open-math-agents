import Mathlib
/-! # Smoothness of a global section over G(2,6): maximal rank test (Q2)
https://mathoverflow.net/questions/237681
-/
namespace OMA.S_mo_237681
abbrev V := Fin 6 → ℂ
abbrev Tensor := Fin 6 → Fin 6 → V
def e (i : Fin 6) : V := fun k => if k = i then 1 else 0
noncomputable def bracket (a : Tensor) (x y : V) : V := fun k => ∑ i, ∑ j, x i * y j * a i j k
/-- Coefficients of the graph-chart equations modulo t³. The plane is spanned by e₀+x(t), e₁+y(t), with tails supported in the last four coordinates. -/
def tail (x : V) : Prop := x 0 = 0 ∧ x 1 = 0
noncomputable def lin (a : Tensor) (x y : V) := bracket a x (e 1) + bracket a (e 0) y
noncomputable def residual (z : V) (x y : V) : V := z - z 0 • x - z 1 • y
/-- A full-rank trace-free alternating tensor whose zero scheme fails the smooth infinitesimal lifting test at the coordinate plane. -/
theorem main : ∃ a : Tensor, (∀ i j, a i j = -a j i) ∧ (∀ j, ∑ i, a i j i = 0) ∧
    Submodule.span ℂ (Set.range (fun p : Fin 6 × Fin 6 => a p.1 p.2)) = ⊤ ∧
    a 0 1 = 0 ∧ ∃ x y : V, tail x ∧ tail y ∧ residual (lin a x y) (e 0) (e 1) = 0 ∧
    ¬ ∃ u v : V, tail u ∧ tail v ∧ residual (lin a u v + bracket a x y) (e 0) (e 1) - (lin a x y) 0 • x - (lin a x y) 1 • y = 0 := by sorry
end OMA.S_mo_237681
