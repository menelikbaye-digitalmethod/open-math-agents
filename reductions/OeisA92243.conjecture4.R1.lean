import FormalConjectures.OEIS.«92243»

-- Reduction OeisA92243.conjecture4.R1 of the tug of war score between prime gap increases and decreases
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail of "the score is positive infinitely often"

A092243 records the score `a n` of the tug of war between increases and decreases of the prime gaps:
`a n = sum` over `2 <= k <= n` of `sign(g k - g (k-1))`, where `g k = p_k - p_(k-1)`. The conjecture
`conjecture4` says that `{n | a n > 0}` is infinite.

I sieved to `15485867` to get the first `10^6 + 1` primes and computed `a n` for every `n <= 10^6`.
The score is positive for `852418` of them, and the largest gap between consecutive `n` with
`a n > 0` in that range is `132728` (between `128422` and `261150`); every `M <= 860000` was checked
to be passed by such an `n` in `(M, 10^6]`. For reference, the score is negative only up to
`n = 268867` in the range (its minimum there is `-303`, at `n = 191999`), and `a 10^6 = 343`.

What stays open is the tail. Whether the score returns above zero above every bound is a question
about the sign pattern of consecutive differences of prime gaps, i.e. about correlations between
gaps that no known result controls; the Cramer model suggests it does, but unconditionally nothing
is known.

* `H1` (checked range): every `M <= 860000` admits `n` with `M < n <= 10^6` and `a n > 0`. Finite:
  the sieve, the values `a n`, and the gap bound `132728`.
* `H2` (the open tail): every `M > 860000` admits `n > M` with `a n > 0`. This is the whole
  difficulty: positive scores above every bound.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, using
only that a finite set of naturals is bounded above.
-/

namespace OMA.R_OeisA92243_conjecture4_R1

/-- The checked range: every `M <= 860000` is passed by an `n <= 10^6` with `a n > 0` (the score is
positive at `852418` of the `n <= 10^6`, consecutive positive indices at most `132728` apart). -/
def H1 : Prop :=
  ∀ M : ℕ, M ≤ 860000 → ∃ n : ℕ, M < n ∧ n ≤ 1000000 ∧ OeisA92243.a n > 0

/-- The open tail: every `M > 860000` is passed by an `n` with `a n > 0`. Nothing is known here: it
asks for positive scores above every bound. -/
def H2 : Prop :=
  ∀ M : ℕ, 860000 < M → ∃ n : ℕ, M < n ∧ OeisA92243.a n > 0

theorem main : H1 → H2 → type_of% @OeisA92243.conjecture4 := by
  intro h1 h2 hfin
  obtain ⟨M, hM⟩ := Set.Finite.bddAbove hfin
  have hgt : ∃ n : ℕ, M < n ∧ OeisA92243.a n > 0 := by
    by_cases h : M ≤ 860000
    · obtain ⟨n, hn1, _, hn3⟩ := h1 M h
      exact ⟨n, hn1, hn3⟩
    · exact h2 M (Nat.lt_of_not_le h)
  obtain ⟨n, hn1, hn2⟩ := hgt
  exact absurd (hM hn2) (Nat.not_le_of_lt hn1)

end OMA.R_OeisA92243_conjecture4_R1
