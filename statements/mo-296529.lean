import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Nat.Digits.Defs

/-!
# Deciding when certain elements of `L[[x]]`, coming from recursions, are algebraic over `L(x)`

Source: https://mathoverflow.net/questions/296529
Credit: @yhay81

The question asks for a decision procedure for algebraicity of the power series `J = ∑ x^n`
over the jump numbers `n` of a linear recursion over `L[t]`, `L` a finite field of
characteristic `2`. In its example it quotes a corollary of the work of Nicolas and Serre on
the Hecke operator `T_3`: the set of jump numbers consists of `0` together with the numbers
`2^a (1 + 4b)`, where `b` runs over the sums of distinct powers of `4`. It then says: it follows
from this that the cube of `J + J^2` is `x^3 / (1 + x^4)`.

That last step is stated here, over `L = 𝔽_2 = ZMod 2`: with `S` the set just described,
`J = ∑_{n ∈ S} x^n` satisfies `(J + J^2)^3 (1 + x^4) = x^3`. The sums of distinct powers of
`4` are written as the natural numbers whose base-`4` digits are all `0` or `1`.

Not stated here: the corollary of Nicolas and Serre (that the jump numbers of the recursion
`A(n+4) = t^4 A(n) + t A(n+1)` form this set `S`), and the question itself (a decision
procedure for algebraicity).
-/

namespace OMA.S_mo_296529

/-- The sums of distinct powers of `4`: all base-`4` digits are `0` or `1`. -/
def B : Set ℕ := {b | ∀ d ∈ Nat.digits 4 b, d ≤ 1}

/-- The jump numbers of the example: `0` and the numbers `2^a (1 + 4b)` with `b ∈ B`. -/
def S : Set ℕ := {n | n = 0 ∨ ∃ a b : ℕ, b ∈ B ∧ n = 2 ^ a * (1 + 4 * b)}

open Classical in
/-- `J = ∑_{n ∈ S} x^n` over `𝔽_2`. -/
noncomputable def J : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun n => if n ∈ S then 1 else 0

/-- `(J + J^2)^3 = x^3 / (1 + x^4)`. -/
theorem main : (J + J ^ 2) ^ 3 * (1 + PowerSeries.X ^ 4) = PowerSeries.X ^ 3 := by
  sorry

end OMA.S_mo_296529
