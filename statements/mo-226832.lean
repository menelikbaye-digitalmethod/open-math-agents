import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Ring.Parity

/-!
# algebraic structure of Integral Steenrod squares

Source: https://mathoverflow.net/questions/226832
Credit: @yhay81

The question asks whether the integral refinements `Sq_ℤ^a` (`a` odd) of the Steenrod squares
satisfy the Adem relations
`Sq^a Sq^b = ∑_c binom(b - c - 1, a - 2c) Sq^(a+b-c) Sq^c` (for `a < 2b`), with the sum over odd
`c` only. As evidence it remarks that for odd `a` and `b` the binomial coefficient
`binom(b - c - 1, a - 2c)` is `0 mod 2` for even values of `c`, so that reducing mod 2 recovers
the classical relation.

That remark is stated here, in the range of the Adem relation: for odd `a`, `b` and even `c`
with `a < 2b` and `0 ≤ 2c ≤ a`, the number `binom(b - c - 1, a - 2c)` is even. (In this range
`c < b`, so the natural-number subtractions are the integer ones.)

Not stated here: the question itself (whether the integral squares satisfy the Adem
relations), and anything about cohomology operations.
-/

namespace OMA.S_mo_226832

/-- For odd `a`, `b`, even `c`, `a < 2b`, `2c ≤ a`: `binom(b - c - 1, a - 2c)` is even. -/
theorem main :
    ∀ a b c : ℕ, Odd a → Odd b → Even c → a < 2 * b → 2 * c ≤ a →
      2 ∣ (b - c - 1).choose (a - 2 * c) := by
  sorry

end OMA.S_mo_226832
