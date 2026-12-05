import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Even
import Mathlib.Data.Fintype.Card

/-!
# How many elliptic curves over a finite field have a square discriminant?

Source: https://mathoverflow.net/questions/450223
Credit: @yhay81

The question counts isomorphism classes of elliptic curves `y^2 = x^3 + a x + b` over `𝔽_q`
(with `q ≡ 1 mod 3` and characteristic `> 3`) whose discriminant `Δ = -16 (4a^3 + 27 b^2)` is a
square. For the curves with `a = 0`, `b ≠ 0` it says that all of them have a square
discriminant, since `Δ = -432 b^2` with `-432` being a square since `q ≡ 1 mod 3`.

That side fact is stated here: in every finite field with `q ≡ 1 mod 3` elements, `-432` is a
square. (No hypothesis on the characteristic is needed for it.)

Not stated here: the count of isomorphism classes that the question asks for, and the other
claims of the question (the orbit sizes `(q - 1)/6` and the other "superclasses").
-/

namespace OMA.S_mo_450223

/-- If `q ≡ 1 mod 3`, then `-432` is a square in `𝔽_q`. -/
theorem main :
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F % 3 = 1 → IsSquare (-432 : F) := by
  sorry

end OMA.S_mo_450223
