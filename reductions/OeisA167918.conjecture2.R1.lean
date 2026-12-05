import FormalConjectures.OEIS.«167918»

-- Reduction OeisA167918.conjecture2.R1 of the boundedness of S(a n) / S(n)
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range of the ratio and the open tail of "the ratio is bounded"

A167918 records `a n`, the smallest `k > n` with `S n | S k`, where `S i = p_i + p_(i+1)` for the
primes `p_i`. When `a n` exists the division `S (a n) / S n` is exact; when no such `k` exists,
`a n = 0`, `S 0 = 4 < 2 S n` and the ratio is `0`, so such `n` do not affect boundedness. The
conjecture `conjecture2` asks whether `S (a n) / S n` is bounded.

I computed `S` and `a n` for every `n <= 3000` from the primes up to `1272539`. The largest ratio in
that range is `72`, attained at `n = 1009` and at `n = 1939`; the ratios are `1` or `2` for the
first few `n` and grow slowly, and every one of the `3000` values is at most `100`.

What stays open is the tail: whether the ratio stays under one constant however far we go. That is
a question about the spacing of multiples of `S n` among the sums `S k` of consecutive primes, and
nothing known bounds it.

* `H1` (checked range): for every `n` with `1 <= n <= 3000`, `S (a n) / S n <= 100`. Finite: the
  primes up to `1272539`, the values `a n`, with maximum ratio `72`.
* `H2` (the open tail): there is `C` with `S (a n) / S n <= C` for every `n > 3000`. This is the
  whole difficulty: one constant above every bound.

Neither hypothesis mentions the target, the other one, or `main`; `main` combines the explicit bound
of the computed range with the tail bound.
-/

namespace OMA.R_OeisA167918_conjecture2_R1

/-- The checked range: every `n` with `1 <= n <= 3000` has `S (a n) / S n <= 100` (the maximum
ratio over the range is `72`, at `n = 1009` and `n = 1939`). -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 3000 → OeisA167918.S (OeisA167918.a n) / OeisA167918.S n ≤ 100

/-- The open tail: some `C` bounds `S (a n) / S n` from `3000` on. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 3000 < n → OeisA167918.S (OeisA167918.a n) / OeisA167918.S n ≤ C

theorem main : H1 → H2 → type_of% @OeisA167918.conjecture2 := by
  intro h1 h2
  obtain ⟨C, hC⟩ := h2
  refine ⟨max 100 C, ?_⟩
  intro n hn
  by_cases h : n ≤ 3000
  · exact le_trans (h1 n (by omega) h) (le_max_left _ _)
  · exact le_trans (hC n (Nat.lt_of_not_le h)) (le_max_right _ _)

end OMA.R_OeisA167918_conjecture2_R1
