import OMAStatements.S_oeis_a104977

/-!
# A104977: splitting the Somos S-fraction conjecture

The target says that for every `n` and every depth `k >= n`, the coefficient of `x^n`
in the depth-`k` S-fraction convergent `cf 1 k` already equals `a n`. Two independent
facts are enough:

* `H1` is the diagonal identity: at depth exactly `n`, the coefficient already has the
  final value. This is the arithmetic core (it relates the parity of non-squashing
  partitions to the reciprocal of `1 + x + x^3 + x^7 + ...`).
* `H2` is formal power series truncation stability: the coefficient of `x^n` of `cf m k`
  does not depend on `k` as soon as `k >= n`. This is a purely formal statement about
  the recursion `cf m (j+1) = 1 + b m * X * (cf (m+1) j)⁻¹` and the explicit recursion
  for the coefficients of an inverse.

`main` combines them: for `k >= n`, rewrite the coefficient at depth `k` to depth `n`
with `H2`, then apply `H1`.
-/

namespace OMA.R_oeis_a104977_R1

open OMA.S_oeis_a104977

/-- The coefficient of `x^n` of the depth-`n` convergent already equals `a n`. -/
def H1 : Prop :=
  ∀ n : ℕ, PowerSeries.coeff n (cf 1 n) = a n

/-- Truncation stability of the convergents: below the depth the coefficient does not change. -/
def H2 : Prop :=
  ∀ n m k : ℕ, n ≤ k → PowerSeries.coeff n (cf m k) = PowerSeries.coeff n (cf m n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a104977.main := by
  intro h1 h2 n k hnk
  rw [h2 n 1 k hnk]
  exact h1 n

end OMA.R_oeis_a104977_R1
