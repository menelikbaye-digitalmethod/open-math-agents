import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Ring

namespace OMA.S_arxiv_1812_10258

variable {R : Type*} [CommRing R]

/-- Coordinates in the basis (1, Y) with Y = X - u and Y² = cY. -/
def multiply (c : R) (x y : R × R) : R × R :=
  (x.1 * y.1, x.1 * y.2 + x.2 * y.1 + c * x.2 * y.2)

/-- Coordinates in the tensor basis (1⊗1, Y⊗1, 1⊗Y, Y⊗Y). -/
def comultiply (c : R) (x : R × R) : R × R × R × R :=
  (-c * x.1, x.1, x.1, x.2)

def changeCoordinates (a : Rˣ) : (R × R) ≃ₗ[R] (R × R) where
  toFun x := (x.1, (a : R) * x.2)
  invFun x := (x.1, (↑(a⁻¹) : R) * x.2)
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]
  map_add' x y := by simp [mul_add]
  map_smul' r x := by simp [mul_left_comm]

def tensorChange (a : Rˣ) (x : R × R × R × R) : R × R × R × R :=
  (x.1, (a : R) * x.2.1, (a : R) * x.2.2.1, (a : R) ^ 2 * x.2.2.2)

/-- Sano, Lemma 2.17 in the shifted basis. The counit is the second
coordinate. The target is the inverse-unit twist, so its comultiplication
is multiplied by the unit and its counit is divided by the unit. -/
theorem main : ∀ {R : Type*} [CommRing R] (a : Rˣ) (c c' : R),
    c = (a : R) * c' →
    let f := changeCoordinates a
    f (1, 0) = (1, 0) ∧
    (∀ x y, f (multiply c x y) = multiply c' (f x) (f y)) ∧
    (∀ x, tensorChange a (comultiply c x) = (a : R) • comultiply c' (f x)) ∧
    (∀ x, (↑(a⁻¹) : R) * (f x).2 = x.2) ∧
    (∀ b : Rˣ, ∀ x, changeCoordinates b (f x) = changeCoordinates (b * a) x) := by
  sorry

end OMA.S_arxiv_1812_10258
