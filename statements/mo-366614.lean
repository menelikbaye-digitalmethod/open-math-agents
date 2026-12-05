import Mathlib

/-! # Holomorphic maps on moduli space and Deformation theory
https://mathoverflow.net/questions/366614

We test the pointwise deformation criterion on the smooth complex affine line.
Even isomorphisms of all the pointed deformation functors, induced at each
point by a biholomorphic translation and acting identically on tangent
coordinates, need not come from a holomorphic map on the underlying points.
This does not assert that the translations agree on overlapping neighborhoods.
-/
namespace OMA.S_mo_366614

private def dualLinearEquiv : DualNumber ℂ ≃ₗ[ℂ] ℂ × ℂ where
  toFun a := (a.fst, a.snd)
  invFun a := ⟨a.1, a.2⟩
  left_inv := by intro a; cases a; rfl
  right_inv := by intro a; cases a; rfl
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

local instance : FiniteDimensional ℂ (DualNumber ℂ) := Module.Finite.equiv dualLinearEquiv.symm

/-- Artin-valued lifts of a point of the complex line. -/
def Lift {A : Type} [CommRing A] [Algebra ℂ A] (ε : A →ₐ[ℂ] ℂ) (z : ℂ) := {a : A // ε a = z}

theorem main : ∃ f : ℂ → ℂ, Continuous f ∧ ¬ Differentiable ℂ f ∧
    ∃ T : ∀ (A : Type) [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
          (ε : A →ₐ[ℂ] ℂ), IsNilpotent (RingHom.ker ε.toRingHom) →
          ∀ z : ℂ, Lift ε z ≃ Lift ε (f z),
      (∀ (A B : Type) [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
          [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
          (ε : A →ₐ[ℂ] ℂ) (δ : B →ₐ[ℂ] ℂ)
          (hε : IsNilpotent (RingHom.ker ε.toRingHom))
          (hδ : IsNilpotent (RingHom.ker δ.toRingHom))
          (g : A →ₐ[ℂ] B) (hg : δ.comp g = ε) (z : ℂ) (a : Lift ε z),
        (T B δ hδ z ⟨g a.val, by
          change (δ.comp g) a.val = z
          rw [hg]; exact a.property⟩).val = g (T A ε hε z a).val) ∧
      (∀ (ε : DualNumber ℂ →ₐ[ℂ] ℂ)
          (hε : IsNilpotent (RingHom.ker ε.toRingHom)) (z : ℂ) (a : Lift ε z),
          (T (DualNumber ℂ) ε hε z a).val.snd = a.val.snd) := by sorry

end OMA.S_mo_366614
