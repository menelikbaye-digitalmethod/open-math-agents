import Mathlib

-- Source: Duc Trung, https://mathoverflow.net/questions/105910 (CC BY-SA 3.0).
-- Credit: @thomasharvey94

/-!
# Global threshold test for unlabeled rigid-triangle-to-lines registration

An observation is the infinite 3D line through its two distinct measured endpoints;
`anchor` is one endpoint and `direction` is their difference. Minimize the sum
of Euclidean distances from assigned vertices to lines, allowing the assignment
to vary and requiring all three groups to be represented. A noncollinear model
triangle with its three prescribed side lengths admits precisely its rigid
placements as congruent triples in three dimensions.

Instead of prescribing an optimization heuristic, the theorem gives an exact
global feasibility test at any cost budget. The left side measures actual distances
to freely chosen points on the lines. The right side is a finite disjunction of
polynomial constraints in the unknown pose and nonnegative residuals. For rational
input this is a decision problem over real closed fields. Bisection between any
lower bound and a feasible cost returns a pose within a requested absolute gap.
-/

namespace OMA.S_mo_105910

abbrev Point3 := Fin 3 → ℝ
def normSq (u : Point3) : ℝ := ∑ k, (u k)^2
def cross (u v : Point3) : Point3 :=
  ![u 1*v 2-u 2*v 1, u 2*v 0-u 0*v 2, u 0*v 1-u 1*v 0]

def congruent (model pose : Fin 3 → Point3) : Prop :=
  ∀ j k, normSq (pose j-pose k) = normSq (model j-model k)

def perpSq (p a v : Point3) : ℝ := normSq (cross (p-a) v)

def dot3 (u v : Point3) : ℝ := ∑ k, u k*v k

def originalResidualSq (p a v : Point3) (t : ℝ) : ℝ := normSq ((p-a)-t • v)

theorem main : ∀ {n : ℕ} (model : Fin 3 → Point3)
    (anchor direction : Fin n → Point3) (budget : ℝ)
    (_ : ∀ i, 0 < normSq (direction i)),
    (∃ (pose : Fin 3 → Point3) (g : Fin n → Fin 3) (t : Fin n → ℝ),
      congruent model pose ∧ Function.Surjective g ∧
      ∑ i, Real.sqrt (originalResidualSq (pose (g i)) (anchor i) (direction i) (t i))
        ≤ budget) ↔
    (∃ (pose : Fin 3 → Point3) (g : Fin n → Fin 3) (s : Fin n → ℝ),
      congruent model pose ∧ Function.Surjective g ∧
      (∀ i, 0 ≤ s i ∧ perpSq (pose (g i)) (anchor i) (direction i) ≤
        normSq (direction i) * s i ^ 2) ∧ (∑ i, s i) ≤ budget) := by
  sorry

end OMA.S_mo_105910
