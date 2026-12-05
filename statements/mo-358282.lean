import Mathlib

/-!
# MO 358282: intersection of principal ideals

Source: https://mathoverflow.net/questions/358282
Credit: @antonumias24-tech

The question. Let `x, y` be nonzero elements of a commutative ring `R`. Is the ideal `(x) ∩ (y)`
always finitely generated? (The question then asks what happens for integral domains; that follow-up
is not formalized here.)

Translation choices.
* `R` is any commutative ring (in `Type`), `(x)` is `Ideal.span {x}`, the intersection of two ideals
  is their infimum `⊓`, and "finitely generated" is `Submodule.FG`.
* `main` states the positive answer to the question as asked; it transcribes the question and is not
  a claim that the answer is yes.
-/

namespace OMA.S_mo_358282

/-- In a commutative ring, the intersection of two nonzero principal ideals is finitely generated. -/
theorem main : ∀ (R : Type) [CommRing R] (x y : R), x ≠ 0 → y ≠ 0 →
    (Ideal.span {x} ⊓ Ideal.span {y} : Ideal R).FG := by
  sorry

end OMA.S_mo_358282
