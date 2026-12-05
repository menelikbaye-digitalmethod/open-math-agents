import Mathlib

/-!
# Optimal Poincaré constants under combined boundary and average conditions (case ii)

Source: https://mathoverflow.net/questions/357028
Credit: @xor2k

The question (plain text rendering of the formulas):

'Let Omega=[0,1]^2 be the unit square, Gamma_1=[0,1] x {0;1} its horizontal boundary and
Gamma_2={0;1} x [0,1] its vertical boundary. I would like to know the optimal Poincaré
constants C, defined by: for all u in W^{1,2}(Omega), int_Omega u^2 <= C int_Omega |grad u|^2,
under these conditions (separately): i) u|_{Gamma_1}=0; ii) u|_{Gamma_1}=0 and u has zero
average: int_Omega u=0.'

'Updated part: I presume that in the first case the optimal constant is 1/pi^2 [...] In the
second case I think it could be 1/2pi^2, realized by u(x,y)=cos(pi x)sin(pi y).'

Stated here: the guess of the post for case ii), namely that the optimal (least) constant is
`1 / (2 * π ^ 2)` and that it is realized by `cos (π x) * sin (π y)`.
Cases i) and iii) of the post are not stated in this file.

Reading choices.
* Function class: instead of the Sobolev space `W^{1,2}` of the square, the functions are the
  `C^1` functions `u : ℝ × ℝ → ℝ` on the whole plane (only their values on the closed unit
  square enter). Every function that is `C^1` on the closed square is the restriction of such
  a function, and the extremal function is of this kind, so the least constant for this class
  is the one the post asks for, up to the usual density argument, which is not formalized.
  With this class the trace condition `u|_{Gamma_1}=0` is the pointwise condition
  `u (x, 0) = u (x, 1) = 0` for `0 ≤ x ≤ 1`.
* Integrals over the square are written as iterated interval integrals (the integrands are
  continuous). `|grad u|^2` is the sum of the squares of the two directional derivatives
  `fderiv ℝ u (x, y) (1, 0)` and `fderiv ℝ u (x, y) (0, 1)`.
* '1/2pi^2' is read as `1 / (2 * π ^ 2)`.
* 'Optimal constant' is read as: least element of the set of all real `C` for which the
  inequality holds for every admissible function. 'Realized by' is read as: the function
  is admissible and gives equality.

The dump of the page used (ending April 2024) shows no answer; later answers were not
available. The post itself only presumes the value, it does not prove it.
-/

open MeasureTheory

namespace OMA.S_mo_357028

/-- Condition ii) of the post for a `C^1` function: zero on the two horizontal sides of the
unit square and zero average over the square. -/
def Admissible (u : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 u ∧ (∀ x ∈ Set.Icc (0 : ℝ) 1, u (x, 0) = 0 ∧ u (x, 1) = 0) ∧
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, u (x, y) = 0

/-- The integral of `u ^ 2` over the unit square. -/
noncomputable def sqNorm (u : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, u (x, y) ^ 2

/-- The integral of `|grad u| ^ 2` over the unit square. -/
noncomputable def energy (u : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
    ((fderiv ℝ u (x, y) (1, 0)) ^ 2 + (fderiv ℝ u (x, y) (0, 1)) ^ 2)

/-- The function `cos (π x) * sin (π y)` proposed in the post. -/
noncomputable def extremal : ℝ × ℝ → ℝ :=
  fun p => Real.cos (Real.pi * p.1) * Real.sin (Real.pi * p.2)

/-- The optimal constant in case ii) is `1 / (2 * π ^ 2)`, and it is realized by
`cos (π x) * sin (π y)`. -/
theorem main :
    IsLeast {C : ℝ | ∀ u : ℝ × ℝ → ℝ, Admissible u → sqNorm u ≤ C * energy u}
        (1 / (2 * Real.pi ^ 2)) ∧
      Admissible extremal ∧
      sqNorm extremal = 1 / (2 * Real.pi ^ 2) * energy extremal := by
  sorry

end OMA.S_mo_357028
