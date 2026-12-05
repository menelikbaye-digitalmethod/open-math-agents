import Mathlib

/-! Source: https://mathoverflow.net/questions/57697 -/

namespace OMA.S_mo_57697

open PowerSeries

noncomputable def rhs {R : Type*} [Semiring R] (P : PowerSeries R)
    (Q S : Polynomial (PowerSeries R)) (Y : PowerSeries R) : PowerSeries R :=
  P + X * Q.eval Y + Y ^ 2 * S.eval Y

/-- The formal implicit equation has a unique zero-constant solution over a semiring if its right hand side has no constant or linear-in-Y term at X = 0. -/
theorem main : ∀ (R : Type) [Semiring R] (P : PowerSeries R) (Q S : Polynomial (PowerSeries R)),
    constantCoeff P = 0 →
    ∃! Y : PowerSeries R, constantCoeff Y = 0 ∧ Y = rhs P Q S Y := by sorry

end OMA.S_mo_57697
