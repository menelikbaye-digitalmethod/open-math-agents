import Mathlib

/-!
# Simplicity of all Riemann zeros

Source: https://mathoverflow.net/questions/158039
-- Credit: @max-otc

The question asks about objections to and arguments for the claim that every nontrivial zero
of the Riemann zeta function is simple.

Conventions: the nontrivial zeros are the zeros `s` of `riemannZeta` with `0 < Re s < 1`
(all zeros other than the trivial ones at negative even integers lie in this strip).
A zero `s` is simple exactly when `ζ'(s) ≠ 0`, where `ζ'` is `deriv riemannZeta`.
-/

namespace OMA.S_mo_158039

theorem main : ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 →
    deriv riemannZeta s ≠ 0 := by
  sorry

end OMA.S_mo_158039
