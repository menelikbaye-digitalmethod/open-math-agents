import Mathlib

/-! Least possible area of congruent convex sheets folded over a unit cube.
Source: Nandakumar, MathOverflow 494950. The sharp infimum for arbitrarily
thin rectangular wrappings was identified by ihor-sokoliuk using Demaine et al.
The sufficient attainment clause includes the square-factor constructions. -/

namespace OMA.S_mo_494950

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 3)

def surface : Set Space := {y | (∀ j, 0 ≤ y j ∧ y j ≤ 1) ∧ ∃ j, y j=0 ∨ y j=1}

def Fold (S : Set Plane) (g : Plane → Space) : Prop :=
  ContinuousOn g S ∧ ∃ panels : Finset (Set Plane),
    S = ⋃ C ∈ panels, C ∧ ∀ C ∈ panels, IsClosed C ∧ Convex ℝ C ∧
      ∀ x ∈ C, ∀ y ∈ C, dist (g x) (g y) = dist x y

def feasible (n : ℕ) : Set ℝ := {a | ∃ S : Set Plane,
  IsCompact S ∧ Convex ℝ S ∧ (interior S).Nonempty ∧
  (MeasureTheory.volume S).toReal=a ∧ ∃ g : Fin n → Plane → Space,
  (∀ j, Fold S (g j)) ∧ ∀ y ∈ surface, ∃ j, ∃ x ∈ S, g j x=y}

theorem main : ∀ n : ℕ, 0 < n →
    IsGLB (feasible n) (6/(n:ℝ)) ∧
    (∀ a : ℝ, IsLeast (feasible n) a ↔ a=6/(n:ℝ) ∧ a ∈ feasible n) ∧
    ((2 ∣ n ∨ 3 ∣ n ∨ ¬ Squarefree n) → IsLeast (feasible n) (6/(n:ℝ))) := by
  sorry

end OMA.S_mo_494950
