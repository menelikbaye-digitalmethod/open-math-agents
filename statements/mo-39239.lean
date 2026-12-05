import Mathlib

/-!
# Fermat's Last Theorem for exponent 4 in the standard naturals

The question asks whether Peano arithmetic proves `∀ x y z ≥ 1, x^n + y^n ≠ z^n` for each `n ≥ 3`, that is,
whether Fermat's Last Theorem also holds in non-standard models. Formalized here: the standard model
and the exponent `n = 4`: for all `x, y, z ≥ 1`, `x⁴ + y⁴ ≠ z⁴`.

Source: https://mathoverflow.net/questions/39239
-/

namespace OMA.S_mo_39239

theorem main : ∀ x y z : ℕ, 1 ≤ x → 1 ≤ y → 1 ≤ z → x ^ 4 + y ^ 4 ≠ z ^ 4 := by
  sorry

end OMA.S_mo_39239
