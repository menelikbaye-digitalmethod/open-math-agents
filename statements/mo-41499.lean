import Mathlib

/-! # The first cohomotopy group of a P-adic solenoid
https://mathoverflow.net/questions/41499
-/

namespace OMA.S_mo_41499

universe u

def circleHomotopySetoid (X : Type u) [TopologicalSpace X] : Setoid C(X, Circle) where
  r := ContinuousMap.Homotopic
  iseqv := ⟨ContinuousMap.Homotopic.refl, fun h => h.symm, fun h k => h.trans k⟩

abbrev CircleClasses (X : Type u) [TopologicalSpace X] := Quotient (circleHomotopySetoid X)

def classOf {X : Type u} [TopologicalSpace X] : C(X, Circle) → CircleClasses X :=
  Quotient.mk (circleHomotopySetoid X)

def CircleWedge := {z : Circle × Circle // z.1 = 1 ∨ z.2 = 1}

instance : TopologicalSpace CircleWedge := inferInstanceAs
  (TopologicalSpace {z : Circle × Circle // z.1 = 1 ∨ z.2 = 1})

def wedgeLeft : C(CircleWedge, Circle) :=
  ⟨fun z => z.val.1, continuous_fst.comp continuous_subtype_val⟩

def wedgeRight : C(CircleWedge, Circle) :=
  ⟨fun z => z.val.2, continuous_snd.comp continuous_subtype_val⟩

noncomputable def wedgeFold : C(CircleWedge, Circle) := by
  classical
  refine ⟨fun z => if z.val.1 = 1 then z.val.2 else z.val.1, ?_⟩
  have h : (fun z : CircleWedge => if z.val.1 = 1 then z.val.2 else z.val.1) =
      (fun z : CircleWedge => z.val.1 * z.val.2) := by
    funext z
    rcases z.property with h | h
    · simp [h]
    · by_cases h' : z.val.1 = 1 <;> simp [h, h']
  rw [h]
  exact wedgeLeft.continuous.mul wedgeRight.continuous

/-- The circle is a topological abelian group. Consequently the usual
Bruschlinsky product is defined on homotopy classes for every source space,
including a P-adic solenoid; Spanier's dimension restriction for spheres is
not needed in degree one. Compatibility with the wedge/fold recipe is
asserted whenever a wedge lift exists, and precomposition is a homomorphism. -/
theorem main :
    ∃ G : ∀ (X : Type u) (t : TopologicalSpace X), CommGroup (@CircleClasses X t),
      (∀ (X : Type u) [t : TopologicalSpace X],
        letI := G X t
        (∀ f g : C(X, Circle), classOf (f * g) = classOf f * classOf g) ∧
        classOf (1 : C(X, Circle)) = 1 ∧
        (∀ f : C(X, Circle), classOf f⁻¹ = (classOf f)⁻¹) ∧
        (∀ (f g : C(X, Circle)) (w : C(X, CircleWedge)),
          (wedgeLeft.comp w).Homotopic f → (wedgeRight.comp w).Homotopic g →
          classOf (wedgeFold.comp w) = classOf f * classOf g)) ∧
      (∀ (X Y : Type u) [tX : TopologicalSpace X] [tY : TopologicalSpace Y]
        (k : C(X, Y)),
        letI := G X tX
        letI := G Y tY
        ∃ pullback : CircleClasses Y →* CircleClasses X,
          ∀ f : C(Y, Circle), pullback (classOf f) = classOf (f.comp k)) := by sorry

end OMA.S_mo_41499
