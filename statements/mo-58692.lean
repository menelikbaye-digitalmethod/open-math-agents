import Mathlib
/-! # Intersection theory
https://mathoverflow.net/questions/58692

Local affine graph test for the proposed inequality as written (no c ≤ b
hypothesis). Use coordinates x,y,z on complex affine space and V=(z=0).
Both divisors are prime smooth graphs z=Gᵢ(x,y), hence of generic order one
along C. C is the smooth graph x=y^m, z=G₁(y^m,y). The functions below
work over the parameter ring ℂ[t] so we can restrict to any polynomial arc.
The common divisor on V is 2(x=0); the free equations are y and y+x-y^m.
Their intersection is isolated since on y=0 the latter restricts to x.
All lengths used here are quotient dimensions on smooth parameter lines;
all relevant quotients are supported at the origin. In particular one can
make a unbounded with b,c and the residual intersection held fixed.
-/
namespace OMA.S_mo_58692
open Polynomial
abbrev P := Polynomial ℂ
noncomputable def len (f : P) := Module.finrank ℂ (AdjoinRoot f)
noncomputable def commonEq (x : P) := x ^ 2
noncomputable def free₂ (m : ℕ) (x y : P) := y + x - y ^ m
noncomputable def G₁ (x y : P) := commonEq x * y
noncomputable def G₂ (m : ℕ) (x y : P) := commonEq x * free₂ m x y
noncomputable def a (m : ℕ) := len (G₁ (X ^ m) X)
/-- Vertical transverse parameter added to either graph equation. -/
noncomputable def b := len X
/-- Order along a transverse line to x=0. -/
noncomputable def c := len (commonEq X)
noncomputable def ip (m : ℕ) := len (free₂ m X 0)

theorem main : ∀ m : ℕ, 0 < m → G₁ (X ^ m) X = G₂ m (X ^ m) X →
    (ip m : ℤ) ≥ (a m : ℤ) * ((b : ℤ) - (c : ℤ)) ^ 2 := by sorry
end OMA.S_mo_58692
