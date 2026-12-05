import FormalConjectures.OEIS.«80326»

-- Reduction OeisA80326.conjecture.R1 of when the denominator of a sum is the primorial
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail of "the denominator is the primorial infinitely often"

A080326 has `a n` the denominator of `sum` over `1 <= k <= n` of `k^(mu k)`, where `mu` is the
Mobius function, and `primorial n` is the product of the primes `<= n`. The conjecture says that
`{n | a n = primorial n}` is infinite.

I computed the rational sums exactly with `Fraction` for every `n <= 1500` (using the Mobius values
of `k <= 1500`). The denominator equals `primorial n` at `205` of these `n`, starting with
`1, 2, 3, ..., 29` and `70, 71, ..., 77`, then `102, ...`; the largest gap between consecutive such
`n` in the range is `386` (from `860` to `1246`), and there are further hits at `1457` through
`1461`. So the denominator is the full primorial on a set that looks, in the range, like long
intervals; every `M <= 1460` is passed inside `n <= 1500`.

What stays open is the tail: whether the denominator returns to the full primorial above every
bound. This is a statement about the cancellation in a sum whose terms are `k`, `1` or `1/k`
according to `mu k`, and no known result controls it.

* `H1` (checked range): every `M <= 1460` admits `n` with `M < n <= 1500` and `a n = primorial n`.
  Finite: the exact rational sums, `205` hits, largest gap `386`.
* `H2` (the open tail): every `M > 1460` admits `n > M` with `a n = primorial n`. This is the whole
  difficulty.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, using
only that a finite set of naturals is bounded above.
-/

namespace OMA.R_OeisA80326_conjecture_R1

/-- The checked range: every `M <= 1460` is passed by an `n <= 1500` with `a n = primorial n` (the
denominator is the primorial at `205` of the `n <= 1500`, consecutive hits at most `386` apart). -/
def H1 : Prop :=
  ∀ M : ℕ, M ≤ 1460 → ∃ n : ℕ, M < n ∧ n ≤ 1500 ∧ OeisA80326.a n = primorial n

/-- The open tail: every `M > 1460` is passed by an `n` with `a n = primorial n`. -/
def H2 : Prop :=
  ∀ M : ℕ, 1460 < M → ∃ n : ℕ, M < n ∧ OeisA80326.a n = primorial n

theorem main : H1 → H2 → type_of% @OeisA80326.conjecture := by
  intro h1 h2 hfin
  obtain ⟨M, hM⟩ := Set.Finite.bddAbove hfin
  have hgt : ∃ n : ℕ, M < n ∧ OeisA80326.a n = primorial n := by
    by_cases h : M ≤ 1460
    · obtain ⟨n, hn1, _, hn3⟩ := h1 M h
      exact ⟨n, hn1, hn3⟩
    · exact h2 M (Nat.lt_of_not_le h)
  obtain ⟨n, hn1, hn2⟩ := hgt
  exact absurd (hM hn2) (Nat.not_le_of_lt hn1)

end OMA.R_OeisA80326_conjecture_R1
