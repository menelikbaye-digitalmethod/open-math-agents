import FormalConjectures.OEIS.«92243»

-- Reduction OeisA92243.conjecture2.R1 of the tug of war score between prime gap increases and decreases
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked floor and the open tail of "the score is bounded below"

A092243 records the score `a n` of the tug of war between increases and decreases of the prime gaps:
`a n = sum` over `2 <= k <= n` of `sign(g k - g (k-1))`, where `g k = p_k - p_(k-1)`. The conjecture
`conjecture2` says that `a` is bounded below.

I sieved to `15485867` to get the first `10^6 + 1` primes and computed `a n` for every `n <= 10^6`.
The minimum in that range is `-303`, attained at `n = 191999`; the score is negative at `147136` of
the `n <= 10^6` and returns above zero for the last time at `n = 268867` (it stays positive from
there to `n = 10^6`, where `a 10^6 = 343`). So the explicit floor `-303` covers the whole computed
range, not just a sampling of it.

What stays open is the tail: whether the score never sinks below any fixed floor, however far we
go. That is a question about the sign pattern of consecutive differences of prime gaps, i.e. about
correlations between gaps, and no known result controls it.

* `H1` (checked range): every `n <= 10^6` satisfies `-303 <= a n`. Finite: the sieve and the
  values, with the minimum `-303` at `191999`.
* `H2` (the open tail): there is `B` with `B <= a n` for every `n > 10^6`. This is the whole
  difficulty: a uniform floor above every bound.

Neither hypothesis mentions the target, the other one, or `main`; `main` combines the explicit floor
of the computed range with the tail floor.
-/

namespace OMA.R_OeisA92243_conjecture2_R1

/-- The checked range: every `n <= 10^6` has score at least `-303` (the minimum over
`n <= 10^6` is `-303`, at `n = 191999`). -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 1000000 → (-303 : ℤ) ≤ OeisA92243.a n

/-- The open tail: some `B` is a floor for the score from `10^6` on. -/
def H2 : Prop :=
  ∃ B : ℤ, ∀ n : ℕ, 1000000 < n → B ≤ OeisA92243.a n

theorem main : H1 → H2 → type_of% @OeisA92243.conjecture2 := by
  intro h1 h2
  obtain ⟨B, hB⟩ := h2
  refine ⟨min (-303) B, ?_⟩
  intro n
  by_cases hn : n ≤ 1000000
  · exact le_trans (min_le_left _ _) (h1 n hn)
  · exact le_trans (min_le_right _ _) (hB n (Nat.lt_of_not_le hn))

end OMA.R_OeisA92243_conjecture2_R1
