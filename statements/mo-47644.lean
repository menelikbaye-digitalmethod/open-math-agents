import Mathlib

/-!
# Is there some way to see a Hilbert space as a C-enriched category?

Source: https://mathoverflow.net/questions/47644
Credit: @marcusbuffett
-/

namespace OMA.S_mo_47644

open scoped BigOperators

open scoped InnerProductSpace

/-- A monoidal poset with the complex numbers as its objects. -/
structure ComplexBase where
  order : PartialOrder ℂ
  tensor : ℂ → ℂ → ℂ
  unit : ℂ
  assoc : ∀ a b c, tensor (tensor a b) c = tensor a (tensor b c)
  unit_left : ∀ a, tensor unit a = a
  unit_right : ∀ a, tensor a unit = a
  mono : ∀ a b c d, order.le a b → order.le c d → order.le (tensor a c) (tensor b d)

/-- The identity and composition arrows of an enrichment in a monoidal poset. -/
def Enriches {X : Type*} (C : ComplexBase) (hom : X → X → ℂ) : Prop :=
  (∀ x, C.order.le C.unit (hom x x)) ∧
  (∀ x y z, C.order.le (C.tensor (hom x y) (hom y z)) (hom x z))

/-- Normalized absolute inner product of two rays. -/
noncomputable def rayHom {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : Projectivization ℂ H) : ℂ :=
  (‖⟪x.rep, y.rep⟫_ℂ‖ / (‖x.rep‖ * ‖y.rep‖) : ℝ)

/-- Raw inner products cannot be the hom objects of a complex monoidal poset
even for the complex line. Absolute normalized inner products can serve as
the hom objects for projectivized complex Hilbert spaces. -/
theorem main :
    (¬ ∃ C : ComplexBase, Enriches C (fun x y : ℂ => ⟪x, y⟫_ℂ)) ∧
    (∃ C : ComplexBase, ∀ (H : Type*) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H], Enriches C (@rayHom H _ _)) := by sorry

end OMA.S_mo_47644
