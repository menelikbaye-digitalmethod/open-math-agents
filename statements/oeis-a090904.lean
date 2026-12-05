import Mathlib

/-!
# OEIS A090904: row products of the irregular triangle of A090905

Source: https://oeis.org/A090904
Credit: Sudharsan Rajendiran

The natural numbers are split into consecutive blocks (rows): row 1 is `(1)`, and each further row
starts right after the previous one and is extended until its product is a multiple of the product
of the previous row (this is the triangle of A090905). The rows begin `(1), (2), (3,4), (5,6,7,8), (9,...,14), (15,...,26), ...`, and
A090904(n) is the product of the terms of row `n` (`1, 2, 12, 1680, 2162160, ...`). The OEIS entry conjectures: for `n > 4` the last term of
the `n`-th row is `2p`, where `p` is the largest prime in the `(n-1)`-th row (adding that these
largest primes are the Bertrand primes, which then follows by Bertrand's postulate).

Conventions: `row k = (s, e)` encodes row `k + 1` as the block `s, s+1, ..., e`. The next row starts
at `e + 1` and ends at the least `m ≥ e + 1` with `∏ (s..e) ∣ ∏ (e+1..m)`; such `m` exists because
the product of `e` consecutive integers is divisible by `e!`, which is a multiple of `∏ (s..e)`.
This reproduces the data of A090904 and A090905 (checked numerically for 24 rows).
-/

namespace OMA.S_oeis_a090904

/-- `row k = (s, e)`: the `(k+1)`-th row of the triangle is the block `s, ..., e`. -/
noncomputable def row : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 =>
    let s := (row k).1
    let e := (row k).2
    (e + 1, sInf {m : ℕ | e + 1 ≤ m ∧ (∏ i ∈ Finset.Icc s e, i) ∣ ∏ i ∈ Finset.Icc (e + 1) m, i})

/-- The first term of the `n`-th row (offset 1); this is A090905(n). -/
noncomputable def firstTerm (n : ℕ) : ℕ := (row (n - 1)).1

/-- The last term of the `n`-th row (offset 1). -/
noncomputable def lastTerm (n : ℕ) : ℕ := (row (n - 1)).2

/-- A090904(n): the product of the terms of the `n`-th row (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := ∏ i ∈ Finset.Icc (firstTerm n) (lastTerm n), i

theorem main : ∀ n : ℕ, 4 < n →
    ∃ p : ℕ, p.Prime ∧ p ∈ Finset.Icc (firstTerm (n - 1)) (lastTerm (n - 1)) ∧
      (∀ q ∈ Finset.Icc (firstTerm (n - 1)) (lastTerm (n - 1)), q.Prime → q ≤ p) ∧
      lastTerm n = 2 * p := by
  sorry

end OMA.S_oeis_a090904
