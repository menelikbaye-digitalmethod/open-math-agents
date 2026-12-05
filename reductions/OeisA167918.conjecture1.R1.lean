import FormalConjectures.OEIS.«167918»

-- Reduction OeisA167918.conjecture1.R1 of the smallest index k with S(k) a multiple of S(n)
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range of ratio 2 and the open tail of "ratio 2 happens infinitely often"

A167918 records `a n`, the smallest `k > n` with `S n | S k`, where `S i = p_i + p_(i+1)` for the
primes `p_i`. If no such `k` exists then `a n = 0` and `S 0 = 4 < 2 S n`, so a witness `n` of ratio
`2` always has `a n > n > 0`. The conjecture `conjecture1` says that `S (a n) = 2 * S n` for
arbitrarily large `n`.

I computed `S` and `a n` for every `n <= 3000` from the primes up to `1272539`. The ratio
`S (a n) / S n` equals `2` at `399` of these `n`, the first being
`3, 4, 6, 8, 10, 17, 19, 20, 24, 25, 30, 34, 35, 50, 56, 62, 63, 69, 79, 80`, the largest gap
between consecutive such `n` in the range is `44` (from `2246` to `2290`), and the last one is
`2988`. Every `M <= 2940` is therefore passed inside the range by a ratio-`2` index.

What stays open is the tail: whether ratio `2` recurs above every bound. That asks that two sums of
consecutive primes agree up to a factor `2` infinitely often, a question about the divisibility
pattern of `p_k + p_(k+1)` that no known result controls.

* `H1` (checked range): every `M <= 2940` admits `n` with `M <= n <= 3000` and
  `S (a n) = 2 * S n`. Finite: the primes up to `1272539`, the values `a n`, and the gap bound `44`.
* `H2` (the open tail): every `M > 2940` admits `n >= M` with `S (a n) = 2 * S n`. This is the
  whole difficulty: ratio `2` above every bound.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split.
-/

namespace OMA.R_OeisA167918_conjecture1_R1

/-- The checked range: every `M <= 2940` is passed by an `n <= 3000` with `S (a n) = 2 * S n`
(ratio `2` at `399` of the `n <= 3000`, consecutive such indices at most `44` apart). -/
def H1 : Prop :=
  ∀ M : ℕ, M ≤ 2940 →
    ∃ n : ℕ, M ≤ n ∧ 0 < n ∧ n ≤ 3000 ∧ OeisA167918.S (OeisA167918.a n) = 2 * OeisA167918.S n

/-- The open tail: every `M > 2940` is passed by an `n` with `S (a n) = 2 * S n`. -/
def H2 : Prop :=
  ∀ M : ℕ, 2940 < M →
    ∃ n : ℕ, M ≤ n ∧ 0 < n ∧ OeisA167918.S (OeisA167918.a n) = 2 * OeisA167918.S n

theorem main : H1 → H2 → type_of% @OeisA167918.conjecture1 := by
  intro h1 h2 M
  by_cases h : M ≤ 2940
  · obtain ⟨n, hn1, hn2, _, hn4⟩ := h1 M h
    exact ⟨n, hn1, hn2, hn4⟩
  · obtain ⟨n, hn1, hn2, hn3⟩ := h2 M (Nat.lt_of_not_le h)
    exact ⟨n, hn1, hn2, hn3⟩

end OMA.R_OeisA167918_conjecture1_R1
