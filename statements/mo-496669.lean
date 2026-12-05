import Mathlib

open Set Topology

namespace OMA.S_mo_496669

abbrev ClosedTime := Icc (0 : ℝ) 1
abbrev HalfTime := Ico (0 : ℝ) 1

/-- Representatives for the quotient identifying the top of the cylinder with the target. -/
def Cylinder {A B : Type*} (_ : A → B) := (A × HalfTime) ⊕ B

noncomputable def cylinderQ {A B : Type*} (f : A → B) : (A × ClosedTime) ⊕ B → Cylinder f
  | .inr y => .inr y
  | .inl (a, t) => if h : t.val < 1 then
      .inl (a, ⟨t.val, t.property.1, h⟩) else .inr (f a)

noncomputable instance {A B : Type*} {f : A → B} [TopologicalSpace A] [TopologicalSpace B] :
    TopologicalSpace (Cylinder f) := TopologicalSpace.coinduced (cylinderQ f) inferInstance

def cylinderTarget {A B : Type*} (f : A → B) : B → Cylinder f := Sum.inr

def cylinderInterior {A B : Type*} (f : A → B) : Set (Cylinder f) :=
  {z | match z with | .inl (_, t) => 0 < t.val | .inr _ => True}

def HasMappingCylinderNeighborhood {X : Type} [TopologicalSpace X] (Y : Set X) : Prop :=
  ∃ N : Set X, IsClosed N ∧ Y ⊆ N ∧
    ∃ (A : Type) (_ : TopologicalSpace A) (f : A → Y), Continuous f ∧
      ∃ e : Cylinder f ≃ₜ N,
        (∀ y : Y, (e (cylinderTarget f y)).val = y.val) ∧
        IsOpen ((Subtype.val ∘ e) '' cylinderInterior f)

/-- The mapping-cylinder neighborhood assertion for arbitrary CW subcomplexes is false.
See https://mathoverflow.net/questions/496669. -/
theorem main :
    ∃ (X : Type) (t : TopologicalSpace X),
      letI := t
      T2Space X ∧ ∃ c : CWComplex (univ : Set X),
        letI := c
        ∃ Y : CWComplex.Subcomplex (univ : Set X),
          ¬ HasMappingCylinderNeighborhood (Y : Set X) := by
  sorry

end OMA.S_mo_496669
