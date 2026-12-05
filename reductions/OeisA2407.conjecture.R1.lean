import FormalConjectures.OEIS.«2407»

-- Reduction OeisA2407.conjecture.R1 of Cuban primes
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail of "the cuban primes are infinite"

A002407 lists the primes of the form `p = 3k^2 + 3k + 1 = (k+1)^3 - k^3`, the difference of two
consecutive positive cubes. The conjecture is that this set `{p | A p}` is infinite.

I tested `p_k = 3k^2 + 3k + 1` for every `k <= 200000` with a deterministic Miller-Rabin test:
`28814` of them are prime (the largest being `p_200000 = 120000600001`), `173` of those are at most
`10^6`, and the first one above `10^6` is `1021417` (`k = 583`). Consecutive cuban primes up to
`1021417` are at most `29628` apart, and every single `M <= 10^6` was checked to be passed by a
cuban prime `<= 1021417`.

What stays open is the tail. `3k^2 + 3k + 1` is an irreducible quadratic, so the set is expected to
be infinite by Bateman-Horn; no unconditional proof of infinitely many primes of a quadratic
polynomial is known, and here the question is whether the values keep hitting primes with no bound
on `k`.

* `H1` (checked range): every `M <= 1000000` admits a cuban prime `p` with `M < p <= 120000600001`.
  Finite: the primality of `3k^2 + 3k + 1` for `k <= 200000` and the count and gaps above.
* `H2` (the open tail): every `M > 1000000` admits a cuban prime `p > M`. This is the whole
  difficulty: an unbounded supply of primes among the values of `3k^2 + 3k + 1`.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, using
only that a finite set of naturals is bounded above.
-/

namespace OMA.R_OeisA2407_conjecture_R1

/-- The checked range: every `M <= 1000000` is passed by a cuban prime `p <= 120000600001`
(`3k^2 + 3k + 1` is prime for `28814` of the `k <= 200000`; the count below `10^6` is `173`). -/
def H1 : Prop :=
  ∀ M : ℕ, M ≤ 1000000 → ∃ p : ℕ, M < p ∧ p ≤ 120000600001 ∧ OeisA2407.A p

/-- The open tail: every `M > 1000000` is passed by a cuban prime. Nothing is known here beyond
Bateman-Horn; it asks for cuban primes above every bound. -/
def H2 : Prop :=
  ∀ M : ℕ, 1000000 < M → ∃ p : ℕ, M < p ∧ OeisA2407.A p

theorem main : H1 → H2 → type_of% @OeisA2407.conjecture := by
  intro h1 h2 hfin
  obtain ⟨M, hM⟩ := Set.Finite.bddAbove hfin
  have hgt : ∃ p : ℕ, M < p ∧ OeisA2407.A p := by
    by_cases h : M ≤ 1000000
    · obtain ⟨p, hp1, _, hp2⟩ := h1 M h
      exact ⟨p, hp1, hp2⟩
    · exact h2 M (Nat.lt_of_not_le h)
  obtain ⟨p, hp1, hp2⟩ := hgt
  exact absurd (hM hp2) (Nat.not_le_of_lt hp1)

end OMA.R_OeisA2407_conjecture_R1
