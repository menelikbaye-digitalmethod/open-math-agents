import FormalConjectures.OEIS.«114137»

-- Reduction OeisA114137.conjecture1.R1 of the first odd semiprime above a power of two
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range of difference one and the open tail of "difference one infinitely often"

A114137 has `a n` the gap between `2^n` and the first odd semiprime above it. The conjecture
`conjecture1` asks whether `a n = 1` infinitely often, i.e. whether `2^n + 1` is an odd semiprime
for infinitely many `n`.

I computed `a n` for every `n <= 70` exactly, testing odd semiprimality of `2^n + 1, 2^n + 3, ...`
with exact factorizations. The value is `1` at `18` of these `n`:
`3, 5, 6, 7, 11, 12, 13, 17, 19, 20, 23, 28, 31, 32, 40, 43, 61, 64`; the largest gap between
consecutive such `n` in the range is `18` (from `43` to `61`), and the last is `64`. Every
`M <= 43` is therefore passed inside `n <= 64` by a difference of one (`61` for `M <= 60`, `64` for
the rest).

What stays open is the tail: whether `2^n + 1` is a product of two odd primes above every bound.
That is a statement about the factorization of `2^n + 1` (which is `3` times a Fermat-like factor
when `n` is odd, and a product of Fermat numbers when `n` is even), and no known result controls
how often it has exactly two prime factors.

* `H1` (checked range): every `M <= 43` admits `n` with `M < n <= 64` and `a n = 1`. Finite: the
  exact values for `n <= 69`, `18` hits, largest gap `18`.
* `H2` (the open tail): every `M > 43` admits `n > M` with `a n = 1`. This is the whole difficulty.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, using
only that a finite set of naturals is bounded above.
-/

namespace OMA.R_OeisA114137_conjecture1_R1

/-- The checked range: every `M <= 43` is passed by an `n <= 64` with `a n = 1` (difference one at
`18` of the `n <= 70`, consecutive such indices at most `18` apart). -/
def H1 : Prop :=
  ∀ M : ℕ, M ≤ 43 → ∃ n : ℕ, M < n ∧ n ≤ 64 ∧ OeisA114137.a n = 1

/-- The open tail: every `M > 43` is passed by an `n` with `a n = 1`. -/
def H2 : Prop :=
  ∀ M : ℕ, 43 < M → ∃ n : ℕ, M < n ∧ OeisA114137.a n = 1

theorem main : H1 → H2 → type_of% @OeisA114137.conjecture1 := by
  intro h1 h2 hfin
  obtain ⟨M, hM⟩ := Set.Finite.bddAbove hfin
  have hgt : ∃ n : ℕ, M < n ∧ OeisA114137.a n = 1 := by
    by_cases h : M ≤ 43
    · obtain ⟨n, hn1, _, hn3⟩ := h1 M h
      exact ⟨n, hn1, hn3⟩
    · exact h2 M (Nat.lt_of_not_le h)
  obtain ⟨n, hn1, hn2⟩ := hgt
  exact absurd (hM hn2) (Nat.not_le_of_lt hn1)

end OMA.R_OeisA114137_conjecture1_R1
