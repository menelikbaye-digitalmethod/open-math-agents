import Mathlib.LinearAlgebra.Projectivization.Action

/-!
# Cross-ratio for projective lines over division rings

Source: https://mathoverflow.net/questions/431691

Use the projectivization of the left vector space `D × D`. Normalize the first
three points of an ordered quadruple to ∞, 0, 1. The cross-ratio is the
conjugacy class of the resulting fourth coordinate, with a separate value for
∞. The fourth point may coincide with any of the first three.

The theorem identifies the full projective orbits, gives the adjacent swaps
that generate the usual permutation rules, and recovers the homogeneous
determinant formula over a field. The convention is (∞, 0; 1, r) = r.
-/

namespace OMA.S_mo_431691

universe u

abbrev Line (D : Type u) [DivisionRing D] := Projectivization D (D × D)
abbrev LinearGroup (D : Type u) [DivisionRing D] := (D × D) ≃ₗ[D] (D × D)

def infinity (D : Type u) [DivisionRing D] : Line D :=
  Projectivization.mk D (1, 0) (by simp)

def affine {D : Type u} [DivisionRing D] (r : D) : Line D :=
  Projectivization.mk D (r, 1) (by simp)

structure Frame (D : Type u) [DivisionRing D] where
  w : Line D
  x : Line D
  y : Line D
  wx : w ≠ x
  wy : w ≠ y
  xy : x ≠ y

def Normalizes {D : Type u} [DivisionRing D] (g : LinearGroup D) (f : Frame D) : Prop :=
  g • f.w = infinity D ∧ g • f.x = affine (0 : D) ∧ g • f.y = affine (1 : D)

def frameStabilizer (D : Type u) [DivisionRing D] : Subgroup (LinearGroup D) where
  carrier := {g | g • infinity D = infinity D ∧ g • affine (0 : D) = affine (0 : D) ∧
    g • affine (1 : D) = affine (1 : D)}
  one_mem' := by simp
  mul_mem' := by
    rintro g h ⟨gw, gx, gy⟩ ⟨hw, hx, hy⟩
    exact ⟨by rw [mul_smul, hw, gw], by rw [mul_smul, hx, gx], by rw [mul_smul, hy, gy]⟩
  inv_mem' := by
    rintro g ⟨gw, gx, gy⟩
    exact ⟨by simpa only [gw] using inv_smul_smul g (infinity D),
      by simpa only [gx] using inv_smul_smul g (affine (0 : D)),
      by simpa only [gy] using inv_smul_smul g (affine (1 : D))⟩

abbrev Value (D : Type u) [DivisionRing D] :=
  Quotient (MulAction.orbitRel (frameStabilizer D) (Line D))

def value {D : Type u} [DivisionRing D] (p : Line D) : Value D := Quotient.mk'' p

def IsCrossRatio {D : Type u} [DivisionRing D] (cr : Frame D → Line D → Value D) : Prop :=
  ∀ (f : Frame D) (z : Line D) (g : LinearGroup D),
    Normalizes g f → cr f z = value (g • z)

def SameOrbit {D : Type u} [DivisionRing D]
    (f f' : Frame D) (z z' : Line D) : Prop :=
  ∃ g : LinearGroup D, g • f.w = f'.w ∧ g • f.x = f'.x ∧ g • f.y = f'.y ∧ g • z = z'

def bracket {F : Type u} [Field F] (a b : F × F) : F := a.1 * b.2 - a.2 * b.1

theorem main :
    (∀ (D : Type u) [DivisionRing D],
      (∀ r s : D, value (affine r) = value (affine s) ↔
        ∃ c : Dˣ, s = (↑c⁻¹ : D) * r * ↑c) ∧
      (∀ r : D, value (infinity D) ≠ value (affine r)) ∧
      (∀ f : Frame D, ∃ g : LinearGroup D, Normalizes g f) ∧
      ∃ cr : Frame D → Line D → Value D,
        IsCrossRatio cr ∧
        (∀ cr' : Frame D → Line D → Value D, IsCrossRatio cr' → cr' = cr) ∧
        (∀ (f f' : Frame D) (z z' : Line D), cr f z = cr f' z' ↔ SameOrbit f f' z z') ∧
        (∀ f : Frame D, cr f f.w = value (infinity D) ∧
          cr f f.x = value (affine (0 : D)) ∧ cr f f.y = value (affine (1 : D))) ∧
        (∀ (f : Frame D) (z : Line D) (g : LinearGroup D) (r : D),
          Normalizes g f → g • z = affine r → ∀ (hw : z ≠ f.w) (hx : z ≠ f.x), z ≠ f.y →
          cr ⟨f.x, f.w, f.y, f.wx.symm, f.xy, f.wy⟩ z = value (affine r⁻¹) ∧
          cr ⟨f.w, f.y, f.x, f.wy, f.wx, f.xy.symm⟩ z = value (affine (1 - r)) ∧
          cr ⟨f.w, f.x, z, f.wx, hw.symm, hx.symm⟩ f.y =
            value (affine r⁻¹))) ∧
    (∀ (F : Type u) [Field F] (cr : Frame F → Line F → Value F), IsCrossRatio cr →
      ∀ (f : Frame F) (z : Line F), z ≠ f.w →
        bracket f.x.rep f.y.rep * bracket f.w.rep z.rep ≠ 0 ∧
        cr f z = value (affine
          ((bracket f.w.rep f.y.rep * bracket f.x.rep z.rep) /
            (bracket f.x.rep f.y.rep * bracket f.w.rep z.rep)))) := by sorry

end OMA.S_mo_431691
