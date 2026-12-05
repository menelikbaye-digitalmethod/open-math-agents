import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic

/-!
# Integer compositions with quadratic sum constraint

Source: https://mathoverflow.net/questions/262500
Credit: @yhay81

With `λ_j = binom(j, 2)`, the source counts `X[n,q,b]`, the number of compositions
`(i_1, ..., i_q)` of `n` (all `i_j ≥ 1`, `∑ i_j = n`) with `∑ λ_{i_j} = b`, and asserts the
base cases of its recursion without proof, among them `X[n,q,b] = 0` when `b > λ_{n-q+1}`.
That base case is stated here, in the equivalent form: for `1 ≤ q ≤ n`, every composition
`(i_1, ..., i_q)` of `n` into `q` positive parts satisfies `∑_j binom(i_j, 2) ≤ binom(n-q+1, 2)`
(so no composition has `∑ λ_{i_j} = b` for any `b > λ_{n-q+1}`). The condition `q ≤ n` is
not written as a hypothesis: it follows from the parts being positive with sum `n`.

Not stated here: the source's recursion `X[n,q,b] = ∑_r binom(q,r) X[n-q,r,b+q-n]`, its other
base cases, and its actual question (a faster computation or an asymptotic approximation of
`X[n,q,b]`).
-/

namespace OMA.S_mo_262500

/-- For a composition `(i_1, ..., i_q)` of `n` into `q ≥ 1` positive parts,
`∑_j binom(i_j, 2) ≤ binom(n - q + 1, 2)`; hence `X[n,q,b] = 0` for `b > λ_{n-q+1}`. -/
theorem main :
    ∀ (n q : ℕ) (i : Fin q → ℕ), 1 ≤ q → (∀ j, 1 ≤ i j) → ∑ j, i j = n →
      ∑ j, (i j).choose 2 ≤ (n - q + 1).choose 2 := by
  sorry

end OMA.S_mo_262500
