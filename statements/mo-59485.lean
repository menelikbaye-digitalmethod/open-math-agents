import Mathlib

/-!
# Lang's conjecture on rational approximation of algebraic numbers

Source: https://mathoverflow.net/questions/59485
Credit: @LordMike

"Lang conjectured that for an irrational algebraic number $\alpha$ and $\epsilon > 0$, there exist
only finitely may rationals $p/q$ such that
$$ \left| \alpha - \frac{p}{q} \right| <\frac{1}{q^2(\ln q)^{1+\epsilon}} \ ."$$

Reading used here: this is the conjecture quoted in the first sentence of the question (not the
strengthenings with iterated logarithms, nor the `ε = 0` question). Rationals are taken in lowest
terms `p/q = r` with `q = r.den`, and `q ≥ 2` is required: for `q = 1` we have `ln q = 0`, the bound
is meaningless, and without the guard it would be read as every integer qualifying.
Algebraic over `ℤ` is the same as algebraic over `ℚ`.
-/

namespace OMA.S_mo_59485

theorem main : ∀ α : ℝ, IsAlgebraic ℤ α → Irrational α → ∀ ε : ℝ, 0 < ε →
    {r : ℚ | 2 ≤ r.den ∧
      |α - r| < 1 / ((r.den : ℝ) ^ 2 * Real.log r.den ^ (1 + ε))}.Finite := by
  sorry

end OMA.S_mo_59485
