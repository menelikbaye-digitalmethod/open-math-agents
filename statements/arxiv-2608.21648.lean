import Mathlib

namespace OMA.S_arxiv_2608_21648

def IsContraction {X : Type*} [MetricSpace X] (f : X → X) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ K < 1 ∧
    ∀ x y : X, dist (f x) (f y) ≤ K * dist x y

theorem main :
    ∀ {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] (f : X → X),
      IsContraction f → ∃! x : X, f x = x := by sorry

end OMA.S_arxiv_2608_21648
