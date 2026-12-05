import Mathlib

/-!
# Relating the cardinalities of rings and their spectra

Source: https://mathoverflow.net/questions/130313
Credit: @marcusbuffett

Question (MathOverflow 130313). "Does there exist an uncountable (possibly commutative, unital)
ring with a countably infinite spectrum?" The asker then asks, more generally, which pairs of
cardinalities `|R|`, `|Spec R|` occur.

`main` states the positive answer to the first question: there is an uncountable commutative
unital ring whose prime spectrum is countably infinite.

Conventions:
* Rings are Mathlib's `CommRing` (commutative and unital), and the spectrum is `PrimeSpectrum R`,
  the set of prime ideals of `R`.
* "Countably infinite" is `Countable ∧ Infinite`; "uncountable" is `Uncountable`.
* Only the first, explicitly posed existence question is formalized here.
-/

namespace OMA.S_mo_130313

/-- There is an uncountable commutative ring whose prime spectrum is countably infinite. -/
theorem main :
    ∃ (R : Type) (_ : CommRing R),
      Uncountable R ∧ Countable (PrimeSpectrum R) ∧ Infinite (PrimeSpectrum R) := by
  sorry

end OMA.S_mo_130313
