import Mathlib

/-! # Green's function for elliptic PDE with potential
Source: https://mathoverflow.net/questions/416483

The proposed general conclusion fails on the Dirichlet interval (0,π) for A=1.
We exhibit a bounded potential, shiftable to a nonnegative one, for which not
even the left-inverse property of an inverse Green operator can hold. Here G
acts on the interior forcing and must recover each classical Dirichlet solution.
-/
namespace OMA.S_mo_416483

def Interval := Set.Ioo (0 : ℝ) Real.pi

noncomputable def dirichletOperator (v u : ℝ → ℝ) (x : Interval) : ℝ :=
  -deriv (deriv u) x + v x * u x

theorem main :
    ∃ v : ℝ → ℝ, (∃ C : ℝ, ∀ x ∈ Interval, |v x| ≤ C) ∧
      (∃ E : ℝ, 0 < E ∧ ∀ x ∈ Interval, 0 ≤ v x + E) ∧
      ¬ ∃ G : (Interval → ℝ) → (Interval → ℝ),
        ∀ u : ℝ → ℝ, ContDiff ℝ 2 u → u 0 = 0 → u Real.pi = 0 →
          G (dirichletOperator v u) = fun x : Interval => u (x : ℝ) := by sorry

end OMA.S_mo_416483
