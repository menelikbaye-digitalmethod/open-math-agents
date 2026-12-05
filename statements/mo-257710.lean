import Mathlib

/-! Source: https://mathoverflow.net/questions/257710 -/

namespace OMA.S_mo_257710

open MeasureTheory

/-- The equivalence relation given by having the same image. -/
def fiberRelation {X Y : Type*} (f : X → Y) : Setoid X where
  r x x' := f x = f x'
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- The map induced on the quotient by the fibers of a function. -/
def fiberMap {X Y : Type*} (f : X → Y) : Quotient (fiberRelation f) → Y :=
  Quotient.lift f (fun _ _ h => h)

/-- A surjection with the pullback sigma algebra identifies its fiber quotient with the target and gives inverse transport of measures. -/
theorem main : ∀ {X Y : Type*} (m : MeasurableSpace Y) (f : X → Y),
    Function.Surjective f →
    letI : MeasurableSpace Y := m
    letI : MeasurableSpace X := m.comap f
    let q : X → Quotient (fiberRelation f) := Quotient.mk _
    letI : MeasurableSpace (Quotient (fiberRelation f)) :=
      (m.comap f).map q
    (∃ e : Quotient (fiberRelation f) ≃ᵐ Y,
      (⇑e : Quotient (fiberRelation f) → Y) = fiberMap f) ∧
    (∀ μ : Measure X, ∀ ν : Measure Y,
      Measure.map f μ = ν ↔ ∀ s : Set Y, MeasurableSet s → μ (f ⁻¹' s) = ν s) ∧
    ∀ ν : Measure Y, ∃! μ : Measure X, Measure.map f μ = ν := by sorry

end OMA.S_mo_257710
