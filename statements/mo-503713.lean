import Mathlib

/-!
# Odd integer solutions of a system of elementary symmetric equations

Source: https://mathoverflow.net/questions/503713

Consider the system `σ_{2k}(x_1, ..., x_{2n+1}) = (-1)^k * C(n, k)` for `1 ≤ k ≤ n`, where
`σ_j` is the `j`-th elementary symmetric polynomial. Question 1 asks how to find integer
solutions with all `x_i` odd and all `x_i ≠ 1`. Question 2 (MathOverflow 503713, 2025) asks:
how can one at least prove that such solutions exist for `n > 2`? (The asker believes there
are infinitely many.) Such solutions correspond to pretzel knots with trivial Alexander
polynomial.

Known: for `n = 1`, `(p, -2p+1, -2p-1)` with odd `p > 1` is a solution; for `n = 2` the asker
found 35 solutions in a box and the only answer gives an infinite family from the negative Pell
equation. For `n = 3` a search with `|x_i| ≤ 6013` found none, and the answer notes that no
solution is known for any `n > 2`.

Modelling choices:
* We formalize Question 2 (the precise open part; Question 1 is a request for a method), stating
  the asker's expected answer: for every `n > 2` a solution exists. No `answer(...)` is used.
* The variables form `x : Fin (2n+1) → ℤ`; `esymm x j` is the sum over all `j`-element subsets
  of indices of the product of the corresponding `x_i` (so repeated values are allowed).
* The condition `x_i ≠ 1` is imposed exactly as in the source (the asker remarks it also
  forces `x_i ≠ -1`, which is therefore not added).
-/

namespace OMA.S_mo_503713

/-- The `j`-th elementary symmetric polynomial evaluated at `x_0, ..., x_{m-1}`. -/
def esymm {m : ℕ} (x : Fin m → ℤ) (j : ℕ) : ℤ :=
  ∑ t ∈ (Finset.univ : Finset (Fin m)).powersetCard j, ∏ i ∈ t, x i

theorem main : ∀ n : ℕ, 2 < n → ∃ x : Fin (2 * n + 1) → ℤ, (∀ i, Odd (x i)) ∧ (∀ i, x i ≠ 1) ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ n → esymm x (2 * k) = (-1) ^ k * (n.choose k : ℤ) := by
  sorry

end OMA.S_mo_503713
