import Mathlib

/-! # Semicontinuity of length for coherent sheaves
https://mathoverflow.net/questions/373076

Counterexample: the structure sheaf on Spec ℤ, whose stalk at p is ℤ localized at p.
-/
namespace OMA.S_mo_373076

noncomputable def stalkLength (p : PrimeSpectrum ℤ) : ℕ∞ :=
  Module.length (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal)

theorem main : ¬ UpperSemicontinuous stalkLength := by sorry

end OMA.S_mo_373076
