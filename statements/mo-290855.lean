import Mathlib
/-! # Symmetric space, octonionic structure and Lie triple system
https://mathoverflow.net/questions/290855 -/
namespace OMA.S_mo_290855
noncomputable section
abbrev Oct := Quaternion ℝ × Quaternion ℝ
def octMul (x y : Oct) : Oct := (x.1 * y.1 - star y.2 * x.2, y.2 * x.1 + x.2 * star y.1)
def octStar (x : Oct) : Oct := (star x.1, -x.2)
def coeff (q : Quaternion ℝ) (i : Fin 4) : ℝ := ![q.re,q.imI,q.imJ,q.imK] i
def columns (x : Oct) : Matrix (Fin 4) (Fin 2) ℝ := fun i j => (![coeff x.1 i, coeff x.2 i] : Fin 2 → ℝ) j
def tangent (x : Oct) : Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℝ := Matrix.fromBlocks 0 (- (columns x).transpose) (columns x) 0
def comm {n : Type} [Fintype n] (a b : Matrix n n ℝ) := a * b - b * a
def polar (x y : Oct) : ℝ := (octMul (octStar x) y).1.re
def octJ (x : Oct) : Oct := octMul x (0, 1)
def P (x : Oct) : Oct := (x.1, 0)
def octGram (x y : Oct) : Matrix (Fin 2) (Fin 2) ℝ := !![polar (P x) (P y), -polar (P x) (P (octJ y)); -polar (P (octJ x)) (P y), polar (P (octJ x)) (P (octJ y))]
theorem main : ∀ x y z : Oct, comm (comm (tangent x) (tangent y)) (tangent z) = Matrix.fromBlocks 0 (-(columns y * octGram x z - columns x * octGram y z + columns z * (octGram x y - octGram y x)).transpose) (columns y * octGram x z - columns x * octGram y z + columns z * (octGram x y - octGram y x)) 0 := by sorry
end
end OMA.S_mo_290855
