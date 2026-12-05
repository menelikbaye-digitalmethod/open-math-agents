import Mathlib

/-!
# Nonnegativity for the three-dimensional quintic wave equation

Source: https://mathoverflow.net/questions/490408
Credit: @romechenko

The solution is classical on its forward time interval. The initial
velocity is taken from the right. The question asks for nonnegativity
throughout that interval starting from zero displacement.
-/

namespace OMA.S_mo_490408

open MeasureTheory

abbrev Space := EuclideanSpace ℝ (Fin 3)

noncomputable def laplacian (f : Space → ℝ) (x : Space) : ℝ :=
  ∑ i : Fin 3, deriv (deriv fun s : ℝ =>
    f (x + s • EuclideanSpace.single i (1 : ℝ))) 0

noncomputable def acceleration (u : ℝ → Space → ℝ) (t : ℝ) (x : Space) : ℝ :=
  deriv (deriv fun s : ℝ => u s x) t

def IsClassicalSolution (T : ℝ) (u : ℝ → Space → ℝ) : Prop :=
  ContDiffOn ℝ 2 (fun z : ℝ × Space => u z.1 z.2)
    (Set.Ico (0 : ℝ) T ×ˢ (Set.univ : Set Space)) ∧
  ∀ t : ℝ, 0 < t → t < T → ∀ x : Space,
    acceleration u t x - laplacian (u t) x = (u t x) ^ 5

theorem main :
    ∀ (T : ℝ) (u : ℝ → Space → ℝ) (v : Space → ℝ),
      0 < T → IsClassicalSolution T u → ContDiff ℝ 2 v →
      MemLp v 2 volume → (∀ x : Space, 0 ≤ v x) →
      (∀ x : Space, u 0 x = 0 ∧ derivWithin (fun t => u t x) (Set.Ici 0) 0 = v x) →
      ∀ t : ℝ, 0 ≤ t → t < T → ∀ x : Space, 0 ≤ u t x := by
  sorry

end OMA.S_mo_490408
