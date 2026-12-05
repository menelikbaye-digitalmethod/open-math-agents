import OMAStatements.S_oeis_a233386

-- Reduction oeis-a233386.R1 of A233386: Number of ways to write n = i + j + k with 0 < i <= j <= k and i, j, k not all equal such that phi(i)*phi(j)*phi(k) is a cube.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a233386: the range 3k ≤ n ≤ 6k for every k, and the open rest

The target asks, for every `k ≥ 3` and `n ≥ 3 k`, for `k` positive parts of `n`, not all equal, whose totients
multiply to a `k`-th power. This splits it at `n = 6 k`, for every `k` at once.

* `H1` (provable, an infinite family): `3 k ≤ n ≤ 6 k`. Parts in `{3, 4, 6}` all have totient `2`, so their
  product is `2 ^ k`, and they reach every sum in `[3 k, 6 k]` except `6 k - 1`. The all-equal and missing cases
  use `(k - 2) × 3 + 5 + 1`, `(k - 2) × 6 + 10 + 1` and `(k - 3) × 6 + 2 + 4 + 12`, whose totient products are
  still `2 ^ k`.
* `H2` (open): every `n > 6 k`. Already for `k = 3` parts with power-of-two totients cannot reach all large `n`, so
  genuinely different cube products are needed.

`main` combines them.
-/

namespace OMA.R_oeis_a233386_R1

/-- The range `3 k ≤ n ≤ 6 k`. -/
def H1 : Prop :=
  ∀ k n : ℕ, 3 ≤ k → 3 * k ≤ n → n ≤ 6 * k → ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = n ∧
    (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, Nat.totient (x i) = t ^ k

/-- The range `n > 6 k`. -/
def H2 : Prop :=
  ∀ k n : ℕ, 3 ≤ k → 6 * k < n → ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = n ∧
    (∃ i j, x i ≠ x j) ∧ ∃ t : ℕ, ∏ i, Nat.totient (x i) = t ^ k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a233386.main := by
  intro h1 h2 k n hk hn
  by_cases hle : n ≤ 6 * k
  · exact h1 k n hk hn hle
  · exact h2 k n hk (by omega)

end OMA.R_oeis_a233386_R1
