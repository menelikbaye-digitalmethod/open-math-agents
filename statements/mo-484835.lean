import Mathlib

/-! Topologically dense transversals for equivalence relations.
Source: https://mathoverflow.net/questions/484835 -/
namespace OMA.S_mo_484835

def IsTransversal {X : Type*} (r : Setoid X) (T : Set X) : Prop :=
  ∀ x : X, ∃! y : X, y ∈ T ∧ r.r x y

def WeaklyDense {X : Type*} [TopologicalSpace X] (r : Setoid X) : Prop :=
  ∃ T, IsTransversal r T ∧ Dense T

def StronglyDense {X : Type*} [TopologicalSpace X] (r : Setoid X) : Prop :=
  ∀ T, IsTransversal r T → Dense T

/-- Strong density has an intrinsic open-set characterization, implies weak density,
and the converse fails even for a universal relation on two points. -/
theorem main :
    (∀ (X : Type*) [TopologicalSpace X] (r : Setoid X),
      (StronglyDense r ↔ ∀ U : Set X, IsOpen U → U.Nonempty →
        ∃ x : X, {y | r.r x y} ⊆ U) ∧ (StronglyDense r → WeaklyDense r)) ∧
    (∃ τ : TopologicalSpace Bool,
      @WeaklyDense Bool τ ⊤ ∧ ¬ @StronglyDense Bool τ ⊤) := by sorry

end OMA.S_mo_484835
