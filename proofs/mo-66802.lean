import OMAStatements.S_mo_66802
import Mathlib

-- Disproof: over F4 (built here as ZMod 2 adjoin w, w^2 = w + 1) with trace t = 0, all 48 elliptic
-- curves with 5 points are isomorphic to y^2 + y = x^3 + x (exhaustive check), so R = 1, while the
-- integer matrices !![0, -4; 1, 0] and !![0, -2; 2, 0] (trace 0, det 4) are not SL_2(Z)-conjugate
-- (only the second is scalar mod 2), so S is not 1.
-- Credit: @t1c1
-- Author: Thomas Ciszek


namespace OMA.P_mo_66802
open OMA.S_mo_66802 Polynomial

/-- The field with four elements, as `a + b w` with `w ^ 2 = w + 1` and `a, b` in `ZMod 2`. -/
structure F4 where
  a : ZMod 2
  b : ZMod 2
deriving DecidableEq, Fintype

namespace F4

instance : Zero F4 := ⟨⟨0, 0⟩⟩
instance : One F4 := ⟨⟨1, 0⟩⟩
instance : Add F4 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg F4 := ⟨fun x => x⟩
instance : Sub F4 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Mul F4 := ⟨fun x y => ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩⟩
instance : Inv F4 := ⟨fun x => ⟨x.a + x.b, x.b⟩⟩

lemma inv_check : ∀ x : F4, x ≠ 0 → x * x⁻¹ = 1 := by decide

instance : CommRing F4 where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide
  mul_comm := by decide
  neg_add_cancel := by decide
  sub_eq_add_neg := by decide
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Field F4 where
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel := inv_check
  inv_zero := by decide
  nnqsmul := _
  qsmul := _

end F4

lemma card_F4 : Nat.card F4 = 4 := by
  rw [Nat.card_eq_fintype_card]; decide

/-- Affine point count, computably. -/
def cntA (W : WeierstrassCurve F4) : ℕ :=
  (Finset.univ.filter (fun p : F4 × F4 => p.2 ^ 2 + W.a₁ * p.1 * p.2 + W.a₃ * p.2 =
    p.1 ^ 3 + W.a₂ * p.1 ^ 2 + W.a₄ * p.1 + W.a₆)).card

lemma card_eq (W : WeierstrassCurve F4) :
    Nat.card {p : F4 × F4 // W.toAffine.Equation p.1 p.2} = cntA W := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold cntA
  congr 1
  ext p
  simp [WeierstrassCurve.Affine.equation_iff]

/-- Curve from a coefficient tuple. -/
def toW (c : F4 × F4 × F4 × F4 × F4) : WeierstrassCurve F4 := ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2⟩

/-- A unit from a field element (`1` for `0`, never used there). -/
def unitOf (x : F4) : F4ˣ := if h : x = 0 then 1 else Units.mk0 x h

/-- Change of variables from `(u, r, s, t)`. -/
def toC (d : F4 × F4 × F4 × F4) : WeierstrassCurve.VariableChange F4 := ⟨unitOf d.1, d.2.1, d.2.2.1, d.2.2.2⟩

/-- The base curve `y ^ 2 + y = x ^ 3 + x` over `F4`, with five points. -/
def W0 : WeierstrassCurve F4 := ⟨0, 0, 1, 1, 0⟩

/-- The 48 trace-zero curves over `F4`, as coefficient tuples. -/
def Lc : List (F4 × F4 × F4 × F4 × F4) := [
  (⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩),
  (⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩),
  (⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩),
  (⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩),
  (⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩),
  (⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩),
  (⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩),
  (⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩),
  (⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩),
  (⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩),
  (⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩),
  (⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩),
  (⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩),
  (⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩),
  (⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩),
  (⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩),
  (⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩),
  (⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩),
  (⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩),
  (⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩),
  (⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩),
  (⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩),
  (⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩),
  (⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩),
  (⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩),
  (⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩),
  (⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩),
  (⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩),
  (⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩),
  (⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩),
  (⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩),
  (⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩),
  (⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩),
  (⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩),
  (⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩),
  (⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩),
  (⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩),
  (⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩),
  (⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩),
  (⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩),
  (⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩),
  (⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩),
  (⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩),
  (⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩),
  (⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩),
  (⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩),
  (⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩),
  (⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩)]

lemma w0 : toC (⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩) • toW (⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w1 : toC (⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩) • toW (⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w2 : toC (⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨0, 1⟩) • toW (⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w3 : toC (⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩) • toW (⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w4 : toC (⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩) • toW (⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w5 : toC (⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩) • toW (⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w6 : toC (⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩) • toW (⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w7 : toC (⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩) • toW (⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w8 : toC (⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩) • toW (⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w9 : toC (⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩) • toW (⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w10 : toC (⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩) • toW (⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w11 : toC (⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩) • toW (⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w12 : toC (⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩) • toW (⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w13 : toC (⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩) • toW (⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w14 : toC (⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩) • toW (⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w15 : toC (⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩) • toW (⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w16 : toC (⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩) • toW (⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w17 : toC (⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩) • toW (⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w18 : toC (⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩) • toW (⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w19 : toC (⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩) • toW (⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w20 : toC (⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩) • toW (⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w21 : toC (⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩) • toW (⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w22 : toC (⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩) • toW (⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w23 : toC (⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩) • toW (⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w24 : toC (⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩) • toW (⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w25 : toC (⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩) • toW (⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w26 : toC (⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩) • toW (⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w27 : toC (⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩) • toW (⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w28 : toC (⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩) • toW (⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w29 : toC (⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩) • toW (⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w30 : toC (⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩) • toW (⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w31 : toC (⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩) • toW (⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w32 : toC (⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩) • toW (⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w33 : toC (⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩) • toW (⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w34 : toC (⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩) • toW (⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w35 : toC (⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩) • toW (⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w36 : toC (⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩) • toW (⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w37 : toC (⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩) • toW (⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w38 : toC (⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩) • toW (⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w39 : toC (⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩) • toW (⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w40 : toC (⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩) • toW (⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w41 : toC (⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩) • toW (⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w42 : toC (⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩) • toW (⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w43 : toC (⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩) • toW (⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w44 : toC (⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩) • toW (⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w45 : toC (⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩) • toW (⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w46 : toC (⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩) • toW (⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma w47 : toC (⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩) • toW (⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩) = W0 :=
  WeierstrassCurve.ext (by decide) (by decide) (by decide) (by decide) (by decide)

lemma iso_of_mem (c : F4 × F4 × F4 × F4 × F4) (h : c ∈ Lc) : ∃ C : WeierstrassCurve.VariableChange F4, C • toW c = W0 := by
  simp only [Lc, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, w0⟩
  · exact ⟨_, w1⟩
  · exact ⟨_, w2⟩
  · exact ⟨_, w3⟩
  · exact ⟨_, w4⟩
  · exact ⟨_, w5⟩
  · exact ⟨_, w6⟩
  · exact ⟨_, w7⟩
  · exact ⟨_, w8⟩
  · exact ⟨_, w9⟩
  · exact ⟨_, w10⟩
  · exact ⟨_, w11⟩
  · exact ⟨_, w12⟩
  · exact ⟨_, w13⟩
  · exact ⟨_, w14⟩
  · exact ⟨_, w15⟩
  · exact ⟨_, w16⟩
  · exact ⟨_, w17⟩
  · exact ⟨_, w18⟩
  · exact ⟨_, w19⟩
  · exact ⟨_, w20⟩
  · exact ⟨_, w21⟩
  · exact ⟨_, w22⟩
  · exact ⟨_, w23⟩
  · exact ⟨_, w24⟩
  · exact ⟨_, w25⟩
  · exact ⟨_, w26⟩
  · exact ⟨_, w27⟩
  · exact ⟨_, w28⟩
  · exact ⟨_, w29⟩
  · exact ⟨_, w30⟩
  · exact ⟨_, w31⟩
  · exact ⟨_, w32⟩
  · exact ⟨_, w33⟩
  · exact ⟨_, w34⟩
  · exact ⟨_, w35⟩
  · exact ⟨_, w36⟩
  · exact ⟨_, w37⟩
  · exact ⟨_, w38⟩
  · exact ⟨_, w39⟩
  · exact ⟨_, w40⟩
  · exact ⟨_, w41⟩
  · exact ⟨_, w42⟩
  · exact ⟨_, w43⟩
  · exact ⟨_, w44⟩
  · exact ⟨_, w45⟩
  · exact ⟨_, w46⟩
  · exact ⟨_, w47⟩

lemma sl00 : ∀ a3 a4 a6 : F4, (⟨⟨0, 0⟩, ⟨0, 0⟩, a3, a4, a6⟩ : WeierstrassCurve F4).Δ ≠ 0 →
    cntA ⟨⟨0, 0⟩, ⟨0, 0⟩, a3, a4, a6⟩ = 4 → (⟨0, 0⟩, ⟨0, 0⟩, a3, a4, a6) ∈ Lc := by
  decide +kernel

lemma sl01 : ∀ a3 a4 a6 : F4, (⟨⟨0, 0⟩, ⟨1, 0⟩, a3, a4, a6⟩ : WeierstrassCurve F4).Δ ≠ 0 →
    cntA ⟨⟨0, 0⟩, ⟨1, 0⟩, a3, a4, a6⟩ = 4 → (⟨0, 0⟩, ⟨1, 0⟩, a3, a4, a6) ∈ Lc := by
  decide +kernel

lemma sl02 : ∀ a3 a4 a6 : F4, (⟨⟨0, 0⟩, ⟨0, 1⟩, a3, a4, a6⟩ : WeierstrassCurve F4).Δ ≠ 0 →
    cntA ⟨⟨0, 0⟩, ⟨0, 1⟩, a3, a4, a6⟩ = 4 → (⟨0, 0⟩, ⟨0, 1⟩, a3, a4, a6) ∈ Lc := by
  decide +kernel

lemma sl03 : ∀ a3 a4 a6 : F4, (⟨⟨0, 0⟩, ⟨1, 1⟩, a3, a4, a6⟩ : WeierstrassCurve F4).Δ ≠ 0 →
    cntA ⟨⟨0, 0⟩, ⟨1, 1⟩, a3, a4, a6⟩ = 4 → (⟨0, 0⟩, ⟨1, 1⟩, a3, a4, a6) ∈ Lc := by
  decide +kernel

lemma sl10 : ∀ a3 a4 a6 : F4, (⟨⟨1, 0⟩, ⟨0, 0⟩, a3, a4, a6⟩ : WeierstrassCurve F4).Δ ≠ 0 →
    cntA ⟨⟨1, 0⟩, ⟨0, 0⟩, a3, a4, a6⟩ = 4 → (⟨1, 0⟩, ⟨0, 0⟩, a3, a4, a6) ∈ Lc := by
  decide +kernel

lemma sl11 : ∀ a3 a4 a6 : F4, (⟨⟨1, 0⟩, ⟨1, 0⟩, a3, a4, a6⟩ : WeierstrassCurve F4).Δ ≠ 0 →
    cntA ⟨⟨1, 0⟩, ⟨1, 0⟩, a3, a4, a6⟩ = 4 → (⟨1, 0⟩, ⟨1, 0⟩, a3, a4, a6) ∈ Lc := by
  decide +kernel

lemma sl12 : ∀ a3 a4 a6 : F4, (⟨⟨1, 0⟩, ⟨0, 1⟩, a3, a4, a6⟩ : WeierstrassCurve F4).Δ ≠ 0 →
    cntA ⟨⟨1, 0⟩, ⟨0, 1⟩, a3, a4, a6⟩ = 4 → (⟨1, 0⟩, ⟨0, 1⟩, a3, a4, a6) ∈ Lc := by
  decide +kernel

lemma sl13 : ∀ a3 a4 a6 : F4, (⟨⟨1, 0⟩, ⟨1, 1⟩, a3, a4, a6⟩ : WeierstrassCurve F4).Δ ≠ 0 →
    cntA ⟨⟨1, 0⟩, ⟨1, 1⟩, a3, a4, a6⟩ = 4 → (⟨1, 0⟩, ⟨1, 1⟩, a3, a4, a6) ∈ Lc := by
  decide +kernel

lemma sl20 : ∀ a3 a4 a6 : F4, (⟨⟨0, 1⟩, ⟨0, 0⟩, a3, a4, a6⟩ : WeierstrassCurve F4).Δ ≠ 0 →
    cntA ⟨⟨0, 1⟩, ⟨0, 0⟩, a3, a4, a6⟩ = 4 → (⟨0, 1⟩, ⟨0, 0⟩, a3, a4, a6) ∈ Lc := by
  decide +kernel

lemma sl21 : ∀ a3 a4 a6 : F4, (⟨⟨0, 1⟩, ⟨1, 0⟩, a3, a4, a6⟩ : WeierstrassCurve F4).Δ ≠ 0 →
    cntA ⟨⟨0, 1⟩, ⟨1, 0⟩, a3, a4, a6⟩ = 4 → (⟨0, 1⟩, ⟨1, 0⟩, a3, a4, a6) ∈ Lc := by
  decide +kernel

lemma sl22 : ∀ a3 a4 a6 : F4, (⟨⟨0, 1⟩, ⟨0, 1⟩, a3, a4, a6⟩ : WeierstrassCurve F4).Δ ≠ 0 →
    cntA ⟨⟨0, 1⟩, ⟨0, 1⟩, a3, a4, a6⟩ = 4 → (⟨0, 1⟩, ⟨0, 1⟩, a3, a4, a6) ∈ Lc := by
  decide +kernel

lemma sl23 : ∀ a3 a4 a6 : F4, (⟨⟨0, 1⟩, ⟨1, 1⟩, a3, a4, a6⟩ : WeierstrassCurve F4).Δ ≠ 0 →
    cntA ⟨⟨0, 1⟩, ⟨1, 1⟩, a3, a4, a6⟩ = 4 → (⟨0, 1⟩, ⟨1, 1⟩, a3, a4, a6) ∈ Lc := by
  decide +kernel

lemma sl30 : ∀ a3 a4 a6 : F4, (⟨⟨1, 1⟩, ⟨0, 0⟩, a3, a4, a6⟩ : WeierstrassCurve F4).Δ ≠ 0 →
    cntA ⟨⟨1, 1⟩, ⟨0, 0⟩, a3, a4, a6⟩ = 4 → (⟨1, 1⟩, ⟨0, 0⟩, a3, a4, a6) ∈ Lc := by
  decide +kernel

lemma sl31 : ∀ a3 a4 a6 : F4, (⟨⟨1, 1⟩, ⟨1, 0⟩, a3, a4, a6⟩ : WeierstrassCurve F4).Δ ≠ 0 →
    cntA ⟨⟨1, 1⟩, ⟨1, 0⟩, a3, a4, a6⟩ = 4 → (⟨1, 1⟩, ⟨1, 0⟩, a3, a4, a6) ∈ Lc := by
  decide +kernel

lemma sl32 : ∀ a3 a4 a6 : F4, (⟨⟨1, 1⟩, ⟨0, 1⟩, a3, a4, a6⟩ : WeierstrassCurve F4).Δ ≠ 0 →
    cntA ⟨⟨1, 1⟩, ⟨0, 1⟩, a3, a4, a6⟩ = 4 → (⟨1, 1⟩, ⟨0, 1⟩, a3, a4, a6) ∈ Lc := by
  decide +kernel

lemma sl33 : ∀ a3 a4 a6 : F4, (⟨⟨1, 1⟩, ⟨1, 1⟩, a3, a4, a6⟩ : WeierstrassCurve F4).Δ ≠ 0 →
    cntA ⟨⟨1, 1⟩, ⟨1, 1⟩, a3, a4, a6⟩ = 4 → (⟨1, 1⟩, ⟨1, 1⟩, a3, a4, a6) ∈ Lc := by
  decide +kernel

lemma F4_cases : ∀ x : F4, x = ⟨0, 0⟩ ∨ x = ⟨1, 0⟩ ∨ x = ⟨0, 1⟩ ∨ x = ⟨1, 1⟩ := by decide

lemma iso_W0 (W : WeierstrassCurve F4) (hΔ : W.Δ ≠ 0) (hc : cntA W = 4) :
    ∃ C : WeierstrassCurve.VariableChange F4, C • W = W0 := by
  obtain ⟨a1, a2, a3, a4, a6⟩ := W
  have hmem : (a1, a2, a3, a4, a6) ∈ Lc := by
    rcases F4_cases a1 with rfl | rfl | rfl | rfl <;> rcases F4_cases a2 with rfl | rfl | rfl | rfl
    · exact sl00 a3 a4 a6 hΔ hc
    · exact sl01 a3 a4 a6 hΔ hc
    · exact sl02 a3 a4 a6 hΔ hc
    · exact sl03 a3 a4 a6 hΔ hc
    · exact sl10 a3 a4 a6 hΔ hc
    · exact sl11 a3 a4 a6 hΔ hc
    · exact sl12 a3 a4 a6 hΔ hc
    · exact sl13 a3 a4 a6 hΔ hc
    · exact sl20 a3 a4 a6 hΔ hc
    · exact sl21 a3 a4 a6 hΔ hc
    · exact sl22 a3 a4 a6 hΔ hc
    · exact sl23 a3 a4 a6 hΔ hc
    · exact sl30 a3 a4 a6 hΔ hc
    · exact sl31 a3 a4 a6 hΔ hc
    · exact sl32 a3 a4 a6 hΔ hc
    · exact sl33 a3 a4 a6 hΔ hc
  exact iso_of_mem _ hmem

lemma inClass_iff (W : WeierstrassCurve F4) : InClass F4 0 W ↔ W.Δ ≠ 0 ∧ cntA W = 4 := by
  unfold InClass numPoints
  rw [card_eq, card_F4, isUnit_iff_ne_zero]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by push_cast at h2; omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h2]; norm_num⟩

lemma W0_mem : InClass F4 0 W0 := (inClass_iff W0).2 ⟨by decide, by decide⟩

lemma R_eq_one : R F4 0 = 1 := by
  let w0 : {W : WeierstrassCurve F4 // InClass F4 0 W} := ⟨W0, W0_mem⟩
  have hall : ∀ x : Quot (fun W W' : {W : WeierstrassCurve F4 // InClass F4 0 W} =>
      KIso W.1 W'.1), x = Quot.mk _ w0 := by
    intro x
    induction x using Quot.ind with
    | mk W =>
      obtain ⟨hΔ, hc⟩ := (inClass_iff W.1).1 W.2
      exact Quot.sound (iso_W0 W.1 hΔ hc)
  unfold R
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun x y => (hall x).trans (hall y).symm⟩, ⟨Quot.mk _ w0⟩⟩

/-- Scalar modulo 2: off-diagonal entries and the difference of diagonal entries are even. -/
def Ev (m : Matrix (Fin 2) (Fin 2) ℤ) : Prop := 2 ∣ m 0 1 ∧ 2 ∣ m 1 0 ∧ 2 ∣ (m 0 0 - m 1 1)

lemma coe_mul_inv (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (g : Matrix (Fin 2) (Fin 2) ℤ) * ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]

lemma coe_inv_mul (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
      (g : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]

lemma ev_conj (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (m : Matrix (Fin 2) (Fin 2) ℤ)
    (hm : Ev m) : Ev ((g : Matrix (Fin 2) (Fin 2) ℤ) * m *
      ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)) := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ := hm
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  set p := (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  set q := (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  set r := (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  set s := (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  refine ⟨⟨-(p * q) * z - q ^ 2 * y + p ^ 2 * x, ?_⟩, ⟨r * s * z + s ^ 2 * y - r ^ 2 * x, ?_⟩,
    ⟨(p * s + q * r) * z + 2 * q * s * y - 2 * p * r * x, ?_⟩⟩
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    linear_combination (-(p * q)) * hz - q ^ 2 * hy + p ^ 2 * hx
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    linear_combination r * s * hz + s ^ 2 * hy - r ^ 2 * hx
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    linear_combination (p * s + q * r) * hz + 2 * q * s * hy - 2 * p * r * hx

lemma ev_iff (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (a b : Matrix (Fin 2) (Fin 2) ℤ)
    (h : (g : Matrix (Fin 2) (Fin 2) ℤ) * a *
      ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = b) :
    Ev a ↔ Ev b := by
  constructor
  · intro ha
    rw [← h]
    exact ev_conj g a ha
  · intro hb
    have ha : a = ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) * b *
        (((g⁻¹)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) := by
      rw [inv_inv, ← h]
      calc a = (((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
            (g : Matrix (Fin 2) (Fin 2) ℤ)) * a *
            (((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
            (g : Matrix (Fin 2) (Fin 2) ℤ)) := by rw [coe_inv_mul]; simp
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [ha]
    exact ev_conj g⁻¹ b hb

/-- First matrix: trace 0, determinant 4, bottom-left 1 (not scalar mod 2). -/
def m1 : Matrix (Fin 2) (Fin 2) ℤ := !![0, -4; 1, 0]
/-- Second matrix: trace 0, determinant 4, bottom-left 2 (scalar mod 2). -/
def m2 : Matrix (Fin 2) (Fin 2) ℤ := !![0, -2; 2, 0]

lemma hm1 : m1.charpoly = X ^ 2 - C (0 : ℤ) * X + C (((4 : ℕ) : ℤ)) ∧ 0 < m1 1 0 := by
  refine ⟨?_, by simp [m1]⟩
  rw [Matrix.charpoly_fin_two]
  simp [m1, Matrix.trace_fin_two, Matrix.det_fin_two]

lemma hm2 : m2.charpoly = X ^ 2 - C (0 : ℤ) * X + C (((4 : ℕ) : ℤ)) ∧ 0 < m2 1 0 := by
  refine ⟨?_, by simp [m2]⟩
  rw [Matrix.charpoly_fin_two]
  simp [m2, Matrix.trace_fin_two, Matrix.det_fin_two]

lemma S_ne_one : S ((4 : ℕ) : ℤ) 0 ≠ 1 := by
  intro hS
  unfold S at hS
  rw [Nat.card_eq_one_iff_unique] at hS
  obtain ⟨hsub, -⟩ := hS
  have e := hsub.elim (Quot.mk _ ⟨m1, hm1⟩) (Quot.mk _ ⟨m2, hm2⟩)
  have e2 := congrArg (Quot.lift (fun m : {m : Matrix (Fin 2) (Fin 2) ℤ //
      m.charpoly = X ^ 2 - C (0 : ℤ) * X + C (((4 : ℕ) : ℤ)) ∧ 0 < m 1 0} => Ev m.1)
    (fun a b hab => by
      obtain ⟨g, hg⟩ := hab
      exact propext (ev_iff g a.1 b.1 hg))) e
  simp only at e2
  have h2 : Ev m2 := ⟨⟨-1, by simp [m2]⟩, ⟨1, by simp [m2]⟩, ⟨0, by simp [m2]⟩⟩
  have h1 : ¬ Ev m1 := by
    rintro ⟨-, h, -⟩
    simp [m1] at h
  exact h1 (e2 ▸ h2)

theorem solution : ¬ (∀ (k : Type) [Field k] [Finite k] (t : ℤ), t ^ 2 ≠ 4 * (Nat.card k : ℤ) →
    (∃ W : WeierstrassCurve k, InClass k t W) → R k t = S (Nat.card k) t) := by
  intro h
  have hne : (0 : ℤ) ^ 2 ≠ 4 * (Nat.card F4 : ℤ) := by rw [card_F4]; norm_num
  have e := h F4 0 hne ⟨W0, W0_mem⟩
  rw [R_eq_one, card_F4] at e
  exact S_ne_one e.symm

end OMA.P_mo_66802

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_66802.main) := OMA.P_mo_66802.solution
