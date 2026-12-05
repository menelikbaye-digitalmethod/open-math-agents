import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Data.ENat.Basic

/-!
# A natural metric on commutative rings

Source: https://mathoverflow.net/questions/499443 (asked in August 2025).
Credit: @yhay81

For an element `r` of a commutative ring `R` let `|r|` be its nilpotency degree, the least
`k` with `r ^ k = 0`, and `|r| = ∞` if `r` is not nilpotent. The question defines
`d_e(x, y) = |x - y| - 1` and states (without proof):

* `d_e(x, y) = 0` if and only if `x = y`;
* `d_e(x, y) = d_e(y, x)`;
* `d_e(x, z) ≤ d_e(x, y) + d_e(y, z)`.

Stated here: these three properties, with values in `ℕ∞` (so `∞ - 1 = ∞`). The nilpotency
degree is Mathlib's `nilpotencyClass` for nilpotent elements and `⊤` otherwise.

Not stated here: the continuity of addition and multiplication, the metric `d_i` on ideals and
its properties, and the motivation from finite-dimensional algebras.
-/

namespace OMA.S_mo_499443

open Classical in
/-- The nilpotency degree `|r|` (`∞` if `r` is not nilpotent). -/
noncomputable def deg {R : Type} [CommRing R] (r : R) : ℕ∞ :=
  if IsNilpotent r then (nilpotencyClass r : ℕ∞) else ⊤

/-- `d_e(x, y) = |x - y| - 1`. -/
noncomputable def de {R : Type} [CommRing R] (x y : R) : ℕ∞ := deg (x - y) - 1

/-- `d_e` is a metric (with values in `ℕ∞`). -/
theorem main :
    ∀ (R : Type) [CommRing R],
      (∀ x y : R, de x y = 0 ↔ x = y) ∧ (∀ x y : R, de x y = de y x) ∧
        ∀ x y z : R, de x z ≤ de x y + de y z := by
  sorry

end OMA.S_mo_499443
