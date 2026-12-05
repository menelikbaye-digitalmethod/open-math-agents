import Mathlib

/-!
# Unit in cyclotomic field

Source: https://mathoverflow.net/questions/224329
Credit: @yhay81

The question asks for which `n` the element `1 + 2 (ζ + ζ⁻¹)` is a unit in the ring of
integers of `ℚ(ζ)`, where `ζ` is a primitive `n`-th root of unity. In a comment Peter Mueller
lists `n = 3, 4, 7, 10, 24` as the values where it is a unit (and conjectures these are the
only ones; that converse direction is not stated here).

This file states the positive part of that comment. The ring of integers of `ℚ(ζ)` is
`ℤ[ζ]`, and `ζ⁻¹ = ζ ^ (n - 1)` lies in `ℤ[ζ]`, so `1 + 2 (ζ + ζ⁻¹)` is a unit there exactly
when it has an inverse of the form `p(ζ)` with `p` an integer polynomial. We work inside `ℂ`.
-/

namespace OMA.S_mo_224329

theorem main :
    ∀ n : ℕ, (n = 3 ∨ n = 4 ∨ n = 7 ∨ n = 10 ∨ n = 24) →
      ∀ ζ : ℂ, IsPrimitiveRoot ζ n →
        ∃ p : Polynomial ℤ, (1 + 2 * (ζ + ζ⁻¹)) * Polynomial.aeval ζ p = 1 := by
  sorry

end OMA.S_mo_224329
