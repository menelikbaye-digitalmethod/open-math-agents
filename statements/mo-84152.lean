import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Prime.Defs

/-!
# Elliptic curve with no points in a number field

Source: https://mathoverflow.net/questions/84152 (Albertas, 2011).
Credit: @yhay81

The question asks, for a number field `K`, for a Weierstrass equation over `ℚ` with no affine
points over `K`. A comment says: for a prime `q` that splits completely in `K` and an integer `a`
that is not a square modulo `q`, the curve `y² = q x² + a` has no points over `K`, and one then
obtains the genus one curve `y² = q x⁴ + a` with no points over `K`.

Stated here: that claim for `K = ℚ` (where every prime splits completely). For a prime `q` and
an integer `a` that is not a square in `ZMod q`, neither `y² = q x² + a` nor `y² = q x⁴ + a` has
a rational solution.

Not stated here: other number fields `K`, the projective curve and its point at infinity, and
the question's request for an equation in Weierstrass form.
-/

namespace OMA.S_mo_84152

/-- If `a` is not a square mod the prime `q`, then `y² = q x² + a` and `y² = q x⁴ + a` have no
rational points. -/
theorem main :
    ∀ (q : ℕ) (a : ℤ), q.Prime → (¬ ∃ t : ZMod q, t ^ 2 = (a : ZMod q)) →
      (¬ ∃ x y : ℚ, y ^ 2 = q * x ^ 2 + a) ∧ (¬ ∃ x y : ℚ, y ^ 2 = q * x ^ 4 + a) := by
  sorry

end OMA.S_mo_84152
