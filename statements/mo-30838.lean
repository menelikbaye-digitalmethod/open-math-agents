import Mathlib

/-!
# Primary decomposition for non-affine schemes

Source: https://mathoverflow.net/questions/30838
Credit: @bry789123-star

The post calls a nonzero (commutative) ring primary if every zero divisor is nilpotent, and
remarks: this implies that the prime spectrum is irreducible, although the converse does not
hold. Both halves of that remark are stated here (a zero divisor is an `a` with `a * b = 0` for
some `b ≠ 0`). The post's actual question, about primary decompositions of non-affine
Noetherian schemes, is not what is stated.
-/

namespace OMA.S_mo_30838

theorem main :
    (∀ (R : Type) [CommRing R], Nontrivial R →
      (∀ a : R, (∃ b : R, b ≠ 0 ∧ a * b = 0) → IsNilpotent a) →
      IrreducibleSpace (PrimeSpectrum R)) ∧
    ¬ (∀ (R : Type) [CommRing R], Nontrivial R → IrreducibleSpace (PrimeSpectrum R) →
      ∀ a : R, (∃ b : R, b ≠ 0 ∧ a * b = 0) → IsNilpotent a) := by
  sorry

end OMA.S_mo_30838
