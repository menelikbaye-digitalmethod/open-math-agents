import Mathlib

/-! # Inequality between Dirichlet and Neumann eigenvalue for Sturm Liouville problem
https://mathoverflow.net/questions/353604

A sufficient coefficient condition is that `p*w` and `q/w` are positive constants. The eigenvalue equation is expressed with flux `v = p*y'`; zero flux is equivalent to Neumann boundary conditions since `p > 0`.
-/
namespace OMA.S_mo_353604

def Eigen (p q w : ℝ → ℝ) (a b L : ℝ) (dirichlet : Bool) : Prop :=
  ∃ y v : ℝ → ℝ, (∃ x ∈ Set.Icc a b, y x ≠ 0) ∧
    (∀ x ∈ Set.Icc a b, HasDerivWithinAt y (v x / p x) (Set.Icc a b) x ∧
      HasDerivWithinAt v (-(q x + L*w x)*y x) (Set.Icc a b) x) ∧
    (if dirichlet then y a = 0 ∧ y b = 0 else v a = 0 ∧ v b = 0)

theorem main : ∀ (a b A c : ℝ) (p q w : ℝ → ℝ), a < b → 0 < A → 0 < c →
    (∀ x ∈ Set.Icc a b, 0 < w x ∧ p x*w x = A ∧ q x = c*w x) →
    ∀ D N : ℕ → ℝ, StrictMono D → StrictMono N → 0 < D 0 →
    (∀ L, Eigen p q w a b L true ↔ L ∈ Set.range D) →
    (∀ L, Eigen p q w a b L false ↔ L ∈ Set.range N) →
    ∀ i, N (i+1) ≤ D i := by sorry
end OMA.S_mo_353604
