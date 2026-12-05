import Mathlib.Data.Complex.Basic
import Mathlib.Data.Set.Card

/-!
# Is specializing to a birational morphism a generic property?

Source: https://mathoverflow.net/questions/313576
Credit: @yhay81

The question asks whether, for a family of morphisms `x ↦ f(z, x)` from `X` to `Y`
(`dim X = dim Y`), birationality at one parameter `z₀` implies birationality for generic `z`.
The first comment says no: take `X = Y = Z = 𝔸¹` and `f(z, x) = z x^d + x` with `d > 1`; for
`z = 0` the map is an isomorphism, while for `z ≠ 0` it is a finite `d`-to-`1` morphism.

Stated here: that example over `ℂ`, for every `d ≥ 2`. For `z = 0` the map `x ↦ z x^d + x` is a
bijection of `ℂ`. For `z ≠ 0`, every fibre `{x | z x^d + x = y}` has at most `d` points, and the
fibre over `0` has exactly `d` points; in particular the map is not injective, so it is not
birational.

Not stated here: the question's general statements, the remark that dominance is a generic
property, and the later comment about degrees.
-/

namespace OMA.S_mo_313576

/-- In the family `x ↦ z x^d + x`, `z = 0` gives a bijection, while every `z ≠ 0` gives a map
whose fibres have at most `d` points and whose fibre over `0` has exactly `d` points. -/
theorem main :
    ∀ d : ℕ, 2 ≤ d →
      Function.Bijective (fun x : ℂ => 0 * x ^ d + x) ∧
        ∀ z : ℂ, z ≠ 0 →
          (∀ y : ℂ, {x : ℂ | z * x ^ d + x = y}.ncard ≤ d) ∧
            {x : ℂ | z * x ^ d + x = 0}.ncard = d := by
  sorry

end OMA.S_mo_313576
