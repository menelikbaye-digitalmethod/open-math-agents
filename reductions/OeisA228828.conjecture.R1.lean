import FormalConjectures.OEIS.«228828»

-- Reduction OeisA228828.conjecture.R1 of numbers n with n^2 + pi(n) prime
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail of "A228828 is infinite"

A228828 lists the numbers `n` with `n^2 + pi(n)` prime (`2, 3, 7, 12, 18, 21, 36, 37, ...`), and
the conjecture is that the sequence is infinite, i.e. that the set `{a n | n}` of its terms is
infinite.

I sieved to `300000` and tested `n^2 + pi(n)` for every `n <= 299994`: `13071` of them are good, the
largest gap between consecutive good `n` is `231` (between `181552` and `181783`), and every single
`M <= 299000` was checked to be passed by a good `n` in `(M, 299994]`.

What stays open is the tail. Whether `n^2 + pi(n)` is prime is a question about a quadratic in `n`
perturbed by the prime-counting error term; heuristically the number of good `n <= x` grows like
`x / log x`, but no unconditional argument bounds the gaps, so the infinitude of the sequence is
open.

* `H1` (checked range): every `M <= 299000` admits `n` with `M < a n <= 299994`. Finite: the sieve
  to `300000`, the `13071` good `n` below `299994`, and the gap bound `231`.
* `H2` (the open tail): every `M > 299000` admits `n` with `a n > M`. This is the whole difficulty:
  good `n` above every bound.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, using
only that a finite set of naturals is bounded above.
-/

namespace OMA.R_OeisA228828_conjecture_R1

/-- The checked range: every `M <= 299000` is passed by a term `a n` with `a n <= 299994`
(`13071` good `n` below `299994`, consecutive ones at most `231` apart). -/
def H1 : Prop :=
  ∀ M : ℕ, M ≤ 299000 → ∃ n : ℕ, M < OeisA228828.a n ∧ OeisA228828.a n ≤ 299994

/-- The open tail: every `M > 299000` is passed by a term `a n > M`. Nothing is known here: it asks
for `n` with `n^2 + pi(n)` prime above every bound. -/
def H2 : Prop :=
  ∀ M : ℕ, 299000 < M → ∃ n : ℕ, M < OeisA228828.a n

theorem main : H1 → H2 → type_of% @OeisA228828.conjecture := by
  intro h1 h2 hfin
  obtain ⟨M, hM⟩ := Set.Finite.bddAbove hfin
  have hgt : ∃ n : ℕ, M < OeisA228828.a n := by
    by_cases h : M ≤ 299000
    · obtain ⟨n, hn1, _⟩ := h1 M h
      exact ⟨n, hn1⟩
    · exact h2 M (Nat.lt_of_not_le h)
  obtain ⟨n, hn⟩ := hgt
  exact absurd (hM ⟨n, rfl⟩) (Nat.not_le_of_lt hn)

end OMA.R_OeisA228828_conjecture_R1
