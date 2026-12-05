import Mathlib
/-! # Invariance of SO(3) dynamics when expressed via Euler angles
https://mathoverflow.net/questions/374994 -/
namespace OMA.S_mo_374994
noncomputable section
open Real
abbrev M := Matrix (Fin 3) (Fin 3) ℝ
abbrev V := Fin 3 → ℝ
def X (a : ℝ) : M := !![1,0,0;0,cos a,-sin a;0,sin a,cos a]
def Y (a : ℝ) : M := !![cos a,0,sin a;0,1,0;-sin a,0,cos a]
def Z (a : ℝ) : M := !![cos a,-sin a,0;sin a,cos a,0;0,0,1]
def rot (q : V) := Z (q 2) * Y (q 1) * X (q 0)
def hat (v : V) : M := !![0,-v 2,v 1;v 2,0,-v 0;-v 1,v 0,0]
/-- Differential of the ZYX rotation product, by the three-factor product rule. -/
def tangent (q u : V) : M := (Z (q 2) * hat ![0,0,u 2]) * Y (q 1) * X (q 0) + Z (q 2) * (Y (q 1) * hat ![0,u 1,0]) * X (q 0) + rot q * hat ![u 0,0,0]
def rates (q w : V) : V := ![w 0 + tan (q 1) * (sin (q 0)*w 1 + cos (q 0)*w 2), cos (q 0)*w 1 - sin (q 0)*w 2, (sin (q 0)*w 1 + cos (q 0)*w 2)/cos (q 1)]
/-- At regular representatives of R and Q R, the RPY vector fields are related by left translation (expressed in the common matrix tangent space). -/
theorem main : ∀ (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (q p w : V), cos (q 1) ≠ 0 → cos (p 1) ≠ 0 → rot p = (Q : M) * rot q → tangent p (rates p w) = (Q : M) * tangent q (rates q w) := by sorry
end
end OMA.S_mo_374994
