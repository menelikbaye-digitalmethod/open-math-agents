import Mathlib
/-! # Hochschild cohomology of SU(2)
https://mathoverflow.net/questions/224928

On SU(2) the inverse is the conjugate transpose. The displayed denominator
is not contained in the numerator, even for a smooth generator with a
traceless anti-Hermitian parameter. Thus the displayed quotient is not defined. -/
namespace OMA.S_mo_224928
abbrev M := Matrix (Fin 2) (Fin 2) ℂ
abbrev G := Matrix.specialUnitaryGroup (Fin 2) ℂ
def generator (A : M) (U : G) : M := (U : M) * A * (U : M).conjTranspose - A
def Cocycle (f : G → M) : Prop := ∀ U V : G,
  f (U * V) = (V : M).conjTranspose * f U * (V : M) + f V
theorem main : ∃ A : M, A.conjTranspose = -A ∧ A.trace = 0 ∧ ¬ Cocycle (generator A) := by sorry
end OMA.S_mo_224928
