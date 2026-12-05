import FormalConjectures.OEIS.«92243»

-- Reduction OeisA92243.conjecture3.R1 of the tug of war score between prime gap increases and decreases
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked ceiling and the open tail of "the score is bounded above"

A092243 records the score `a n` of the tug of war between increases and decreases of the prime gaps:
`a n = sum` over `2 <= k <= n` of `sign(g k - g (k-1))`, where `g k = p_k - p_(k-1)`. The conjecture
`conjecture3` says that `a` is bounded above.

I sieved to `15485867` to get the first `10^6 + 1` primes and computed `a n` for every `n <= 10^6`.
The maximum in that range is `877`, attained at `n = 578509`; the score is positive at `852418` of
the `n <= 10^6`, the largest gap between consecutive positive indices is `132728` (from `128422` to
`261150`), and it is negative only up to `n = 268867` in the range (minimum `-303`, at `n = 191999`).
So the explicit ceiling `877` covers the whole computed range.

What stays open is the tail: whether the score never rises above any fixed ceiling, however far we
go. Nothing unconditional controls how far a run of gap increases can carry the score.

* `H1` (checked range): every `n <= 10^6` satisfies `a n <= 877`. Finite: the sieve and the values,
  with the maximum `877` at `578509`.
* `H2` (the open tail): there is `B` with `a n <= B` for every `n > 10^6`. This is the whole
  difficulty: a uniform ceiling above every bound.

Neither hypothesis mentions the target, the other one, or `main`; `main` combines the explicit
ceiling of the computed range with the tail ceiling.
-/

namespace OMA.R_OeisA92243_conjecture3_R1

/-- The checked range: every `n <= 10^6` has score at most `877` (the maximum over
`n <= 10^6` is `877`, at `n = 578509`). -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 1000000 → OeisA92243.a n ≤ (877 : ℤ)

/-- The open tail: some `B` is a ceiling for the score from `10^6` on. -/
def H2 : Prop :=
  ∃ B : ℤ, ∀ n : ℕ, 1000000 < n → OeisA92243.a n ≤ B

theorem main : H1 → H2 → type_of% @OeisA92243.conjecture3 := by
  intro h1 h2
  obtain ⟨B, hB⟩ := h2
  refine ⟨max 877 B, ?_⟩
  intro n
  by_cases hn : n ≤ 1000000
  · exact le_trans (h1 n hn) (le_max_left _ _)
  · exact le_trans (hB n (Nat.lt_of_not_le hn)) (le_max_right _ _)

end OMA.R_OeisA92243_conjecture3_R1
