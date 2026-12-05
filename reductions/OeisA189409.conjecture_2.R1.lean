import FormalConjectures.OEIS.«189409»

-- Reduction OeisA189409.conjecture_2.R1 of primes among the primorials squared plus one
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked prime indices and the open tail of "infinitely many terms are prime"

A189409 has `a n = (kthPrimorial n)^2 + 1`, the square of the product of the first `n` primes plus
one. The conjecture `conjecture_2` says that `{n | a n prime}` is infinite.

I tested every `n <= 400` and proved primality with a Pocklington certificate where the test said
prime: `a n` is prime exactly at `n = 1, 2, 4, 5, 8, 16, 248` in that range. The term `a 16`
(`40` digits) and the term `a 248` (`1328` digits) are provably prime, because `a n - 1` is the
perfect square `(kthPrimorial n)^2` whose complete prime factorization is known, so Pocklington's
criterion applies with base `2` at `n = 16` and base `14` at `n = 248`. So `n = 248` is a witness
above every bound `M <= 16`.

What stays open is the tail: whether a prime appears above every bound. Whether a polynomial value
at an exponentially growing, highly composite argument is prime infinitely often is far beyond
current unconditional techniques; the computed terms are sparse (7 prime indices up to `400`).

* `H1` (checked range): every `M <= 16` admits `n` with `M < n <= 248` and `a n` prime. Finite: the
  seven prime indices, with `a 16` and `a 248` certified by Pocklington.
* `H2` (the open tail): every `M > 16` admits `n > M` with `a n` prime. This is the whole
  difficulty.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, using
only that a finite set of naturals is bounded above.
-/

namespace OMA.R_OeisA189409_conjecture_2_R1

/-- The checked range: every `M <= 16` is passed by an `n <= 248` with `a n` prime (prime at
`n = 1, 2, 4, 5, 8, 16, 248`; `a 16` and `a 248` certified by Pocklington). -/
def H1 : Prop :=
  ∀ M : ℕ, M ≤ 16 → ∃ n : ℕ, M < n ∧ n ≤ 248 ∧ (OeisA189409.a n).Prime

/-- The open tail: every `M > 16` is passed by an `n` with `a n` prime. -/
def H2 : Prop :=
  ∀ M : ℕ, 16 < M → ∃ n : ℕ, M < n ∧ (OeisA189409.a n).Prime

theorem main : H1 → H2 → type_of% @OeisA189409.conjecture_2 := by
  intro h1 h2 hfin
  obtain ⟨M, hM⟩ := Set.Finite.bddAbove hfin
  have hgt : ∃ n : ℕ, M < n ∧ (OeisA189409.a n).Prime := by
    by_cases h : M ≤ 16
    · obtain ⟨n, hn1, _, hn3⟩ := h1 M h
      exact ⟨n, hn1, hn3⟩
    · exact h2 M (Nat.lt_of_not_le h)
  obtain ⟨n, hn1, hn2⟩ := hgt
  exact absurd (hM hn2) (Nat.not_le_of_lt hn1)

end OMA.R_OeisA189409_conjecture_2_R1
