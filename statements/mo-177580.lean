import Mathlib
/-! # Normal crossings divisors vs relative normal crossings divisor
https://mathoverflow.net/questions/177580

Affine equations for the two sections and their crossing. At the crossing their equations generate the arithmetic parameter ideal (2,X), whereas their intersection is not flat over the base although the full divisor is flat.
-/
namespace OMA.S_mo_177580
open Polynomial
abbrev R := ℤ[X]
noncomputable abbrev t : R := X
noncomputable abbrev J := Ideal.span ({t, t - 2} : Set R)
theorem main : J = Ideal.span ({2, t} : Set R) ∧ Module.Flat ℤ (AdjoinRoot (t * (t - 2))) ∧ ¬ Module.Flat ℤ (R ⧸ J) := by sorry
end OMA.S_mo_177580
