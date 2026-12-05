import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Definitions
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.Basic

/-!
# Efficient algorithms to determine the roots of `p(x) = r^x` in the finite field `GF(q)`, where `r` a primitive root of the field

Source: https://mathoverflow.net/questions/154721 (2014).
Credit: @yhay81

The question identifies `GF(q)` (`q` prime) with `{0, …, q-1}` and rewrites `r^x` by Lagrange
interpolation as a polynomial `f` of degree `< q` with `f(x) = r^x` for `x = 0, …, q-1`. In a
comment on an answer, Noam Elkies notes that the degree of this interpolating polynomial
"can't even be smaller than `q-1`: the polynomial `f(x+1) - r f(x)` has degree `deg f` and
`q-1` roots (all `x ≠ -1`)".

Stated here: that degree claim, for a prime `p` and any `r ∈ ZMod p` with `r ≠ 1` (this covers
every primitive root, for `p > 2`): a polynomial `f` over `ZMod p` with `deg f < p` and
`f(x) = r^x` for all `x` (exponent the representative `x.val ∈ {0, …, p-1}`) has degree exactly
`p - 1`.

Not stated here: the question on the complexity of solving `p(x) = r^x`.
-/

namespace OMA.S_mo_154721

/-- The interpolating polynomial of `x ↦ r^x` has degree exactly `p - 1`. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (r : ZMod p), r ≠ 1 → ∀ f : Polynomial (ZMod p),
      f.natDegree < p → (∀ x : ZMod p, f.eval x = r ^ x.val) → f.natDegree = p - 1 := by
  sorry

end OMA.S_mo_154721
