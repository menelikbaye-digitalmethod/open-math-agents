import Mathlib

/-!
# Error bound in the PNT from a zero-free half-plane

Source: https://mathoverflow.net/questions/401407
-- Credit: @max-otc

Claim: if `ζ(z) ≠ 0` for all `z` with `Re z > a`, then for every `ε > 0` the prime number
theorem holds with error `O(x^(a+ε))`, i.e. `ψ(x) - x = O(x^(a+ε))` as `x → ∞`.

Conventions:
* `ψ` is the Chebyshev function `Chebyshev.psi`, the function in the Mellin formula of the post.
* `a` is an arbitrary real number; no range is imposed.
* `z = 1` is excluded from the hypothesis because it is the pole of `ζ`, where Mathlib's
  `riemannZeta` takes a junk value.
-/

namespace OMA.S_mo_401407

/-- If `ζ` has no zeros in `Re z > a`, then `ψ(x) = x + O(x^(a+ε))` for every `ε > 0`. -/
theorem main : ∀ a : ℝ,
    (∀ z : ℂ, z ≠ 1 → a < z.re → riemannZeta z ≠ 0) →
    ∀ ε : ℝ, 0 < ε →
      Asymptotics.IsBigO Filter.atTop
        (fun x : ℝ => Chebyshev.psi x - x) (fun x : ℝ => x ^ (a + ε)) := by
  sorry

end OMA.S_mo_401407
