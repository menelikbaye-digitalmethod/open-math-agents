import Mathlib

namespace OMA.S_mo_381784

abbrev Bary := ℝ × ℝ × ℝ

def fermatCoord (a b c t : ℝ) : ℝ :=
  a^4 - 2 * (b^2 - c^2)^2 + a^2 * (b^2 + c^2 + t)

def fermat (a b c t : ℝ) : Bary :=
  (fermatCoord a b c t, fermatCoord b c a t, fermatCoord c a b t)

def sideExpr (a b c : ℝ) : ℝ := b^2 + c^2 - a^2 + b*c

def x79 (a b c : ℝ) : Bary :=
  let A := sideExpr a b c
  let B := sideExpr b c a
  let C := sideExpr c a b
  (B*C, C*A, A*B)

def reflectedConcurrent (a b c : ℝ) (P : Bary) : Prop :=
  P.2.1 * sideExpr b c a = P.2.2 * sideExpr c a b ∧
  P.2.2 * sideExpr c a b = P.1 * sideExpr a b c

def onCircle (a b c d u v w : ℝ) (P : Bary) : Prop :=
  let (x,y,z) := P
  d * (a^2*y*z + b^2*z*x + c^2*x*y) = (x+y+z) * (u*x+v*y+w*z)

theorem main : ∀ a b : ℝ, 0 < a → 0 < b → 1 < a+b → a < b+1 → b < 1+a →
    a ≠ b → b ≠ 1 → a ≠ 1 →
    let t := Real.sqrt (3*(a+b+1)*(-a+b+1)*(a-b+1)*(a+b-1))
    reflectedConcurrent a b 1 (x79 a b 1) ∧
      ∃ d u v w : ℝ, d ≠ 0 ∧ onCircle a b 1 d u v w (a,b,1) ∧
        onCircle a b 1 d u v w (x79 a b 1) ∧
        onCircle a b 1 d u v w (fermat a b 1 t) ∧
        onCircle a b 1 d u v w (fermat a b 1 (-t)) := by
  sorry

end OMA.S_mo_381784
