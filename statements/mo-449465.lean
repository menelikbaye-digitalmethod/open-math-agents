import Mathlib

/-! Source: https://mathoverflow.net/questions/449465 -/

namespace OMA.S_mo_449465

open Matrix
open scoped Matrix

abbrev Mat := Matrix (Fin 2) (Fin 2) ℚ

/-- In the ordered basis (t,t²) of the maximal ideal of ℚ[t]/(t³),
multiplication by t sends t to t² and t² to zero. -/
def mulT : Mat := !![0, 0; 1, 0]

/-- A degreewise gauge exponential on the ideal. Multiplication by
a*t+b*t² acts by a*mulT, whose square is zero. -/
def gauge (a : ℚ) : Mat := 1 + a • mulT

/-- Use the zero differential on two one-dimensional degrees over ℚ
and deform it by t and 2t. On the maximal ideal the two complexes are
cochain isomorphic, but there is no degreewise gauge conjugation. -/
theorem main :
    let d := mulT
    let e := (2 : ℚ) • mulT
    (∃ u v : Mat, IsUnit u ∧ IsUnit v ∧
      u * mulT = mulT * u ∧ v * mulT = mulT * v ∧ v * d = e * u) ∧
    ¬ ∃ a b : ℚ, gauge b * d = e * gauge a := by sorry

end OMA.S_mo_449465
