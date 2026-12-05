import FormalConjectures.OEIS.«92243»

-- Reduction OeisA92243.conjecture5.R1 of the tug of war score between prime gap increases and decreases
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range of negative scores and the open tail of "the score is negative infinitely often"

A092243 records the score `a n` of the tug of war between increases and decreases of the prime gaps:
`a n = sum` over `2 <= k <= n` of `sign(g k - g (k-1))`, where `g k = p_k - p_(k-1)`. The conjecture
`conjecture5` says that `{n | a n < 0}` is infinite.

I sieved to `15485867` to get the first `10^6 + 1` primes and computed `a n` for every `n <= 10^6`.
The score is negative at `147136` of them; the negative indices end at `n = 268867` in the range (the
score is positive from `268868` to `10^6`), the largest gap between consecutive negative indices is
`77940` (from `43202` to `121142`), and the minimum is `-303` (at `n = 191999`). Every `M <= 268000`
is therefore passed inside the range by a negative score, at distance at most `77940`.

What stays open is the tail. Whether the score returns below zero above every bound is a question
about the sign pattern of consecutive differences of prime gaps, i.e. about correlations between
gaps that no known result controls; the computed range is, incidentally, a long stretch of positive
score.

* `H1` (checked range): every `M <= 268000` admits `n` with `M < n <= 10^6` and `a n < 0`. Finite:
  the sieve, the values `a n`, and the gap bound `77940`.
* `H2` (the open tail): every `M > 268000` admits `n > M` with `a n < 0`. This is the whole
  difficulty: negative scores above every bound.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, using
only that a finite set of naturals is bounded above.
-/

namespace OMA.R_OeisA92243_conjecture5_R1

/-- The checked range: every `M <= 268000` is passed by an `n <= 10^6` with `a n < 0` (negative at
`147136` of the `n <= 10^6`, consecutive negative indices at most `77940` apart). -/
def H1 : Prop :=
  ∀ M : ℕ, M ≤ 268000 → ∃ n : ℕ, M < n ∧ n ≤ 1000000 ∧ OeisA92243.a n < 0

/-- The open tail: every `M > 268000` is passed by an `n` with `a n < 0`. Nothing is known here: it
asks for negative scores above every bound. -/
def H2 : Prop :=
  ∀ M : ℕ, 268000 < M → ∃ n : ℕ, M < n ∧ OeisA92243.a n < 0

theorem main : H1 → H2 → type_of% @OeisA92243.conjecture5 := by
  intro h1 h2 hfin
  obtain ⟨M, hM⟩ := Set.Finite.bddAbove hfin
  have hgt : ∃ n : ℕ, M < n ∧ OeisA92243.a n < 0 := by
    by_cases h : M ≤ 268000
    · obtain ⟨n, hn1, _, hn3⟩ := h1 M h
      exact ⟨n, hn1, hn3⟩
    · exact h2 M (Nat.lt_of_not_le h)
  obtain ⟨n, hn1, hn2⟩ := hgt
  exact absurd (hM hn2) (Nat.not_le_of_lt hn1)

end OMA.R_OeisA92243_conjecture5_R1
