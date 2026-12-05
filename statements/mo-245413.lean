import Mathlib

/-! # How to descend a line bundle from the normalization of a surface?
https://mathoverflow.net/questions/245413

Local-ring form at a point of the identified curve. B is the semilocal ring
upstairs, D the local ring of the curve, and f,g the two restrictions. The
joint quotient is onto (the branches are disjoint) with kernel in the Jacobson
radical (both closed points lie over the curve). Choose a frame of the given
line upstairs over this semilocal ring. In this frame the identification is a
unit u. The local ring downstairs is the equalizer of f and g. The asserted
frame of the difference kernel is also a frame upstairs, with exactly the
prescribed identification. Off the curve the normalization is unchanged.
-/
namespace OMA.S_mo_245413

def kernelLine {B D : Type*} [CommRing B] [CommRing D] (f g : B →+* D) (u : Dˣ) :
    Submodule (f.eqLocus g) B where
  carrier := {b | g b = (u : D) * f b}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb; change g a = _ at ha; change g b = _ at hb; change g (a+b) = _; simp [ha, hb, mul_add]
  smul_mem' := by
    intro a b hb
    change g b = _ at hb
    change g ((a : B) * b) = (u : D) * f ((a : B) * b)
    have h : f a = g a := a.property
    rw [map_mul, map_mul, hb, h]; ring

theorem main : ∀ {B D : Type*} [CommRing B] [CommRing D] [Nontrivial D]
    (f g : B →+* D), (∀ x y : D, ∃ b : B, f b = x ∧ g b = y) →
    (∀ b : B, f b = 0 → g b = 0 → b ∈ (⊥ : Ideal B).jacobson) →
    ∀ u : Dˣ, ∃ e : (f.eqLocus g) ≃ₗ[f.eqLocus g] kernelLine f g u,
      IsUnit ((e 1 : kernelLine f g u) : B) ∧
      f ((e 1 : kernelLine f g u) : B) = 1 ∧ g ((e 1 : kernelLine f g u) : B) = u := by sorry

end OMA.S_mo_245413
