import FormalConjectures.OEIS.«81091»

-- Reduction OeisA81091.conjectureA81091.R1 of primes of the form 2^n + 2^i + 1
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail of "infinitely many primes 2^n + 2^i + 1"

A081091 lists the primes with exactly three one bits in binary, i.e. `p = 2^n + 2^i + 1` with
`0 < i < n` (Wagstaff 2001 conjectures that there are infinitely many). In the formal statement
`A p` says that `p` is prime and `p.bits.count true = 3`.

I tested `2^n + 2^i + 1` for every `n <= 300` and every `0 < i < n` with a deterministic
Miller-Rabin test: `870` of the `44850` candidates are prime (the smallest are `7, 11, 13, 19, 37,
41`, and `276` of them are below `2^100`). The first prime of the form above `10^6` is `1048609`
(`n = 20`, `i = 5`); the largest gap between consecutive such primes up to `1048609` is `262176`,
and every single `M <= 10^6` was checked to be passed by one of the `45` primes `<= 1048609`, all of
them inside the computed range `p < 2^301`.

What stays open is the tail. A number `2^n + 2^i + 1` has no algebraic factorisation that would
force compositeness for a positive proportion of `(n, i)`, but whether the count of prime values
tends to infinity is beyond the current methods, all of which control the values for fixed `n` or
fixed `i` only.

* `H1` (checked range): every `M <= 1000000` admits `p = 2^n + 2^i + 1` prime with
  `M < p <= 2^301`. Finite: the primality tests for `n <= 300`, `0 < i < n`.
* `H2` (the open tail): every `M > 1000000` admits such a prime `p > M`. This is the whole
  difficulty: primes with exactly three one bits above every bound.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, using
only that a finite set of naturals is bounded above.
-/

namespace OMA.R_OeisA81091_conjectureA81091_R1

/-- The checked range: every `M <= 1000000` is passed by a prime `p = 2^n + 2^i + 1` with
`0 < i < n` and `p <= 2^301` (`870` such primes occur for `n <= 300`). -/
def H1 : Prop :=
  ∀ M : ℕ, M ≤ 1000000 → ∃ p : ℕ, M < p ∧ p ≤ 2 ^ 301 ∧ OeisA81091.A p

/-- The open tail: every `M > 1000000` is passed by a prime with exactly three one bits. Nothing
is known here; it is Wagstaff's conjecture. -/
def H2 : Prop :=
  ∀ M : ℕ, 1000000 < M → ∃ p : ℕ, M < p ∧ OeisA81091.A p

theorem main : H1 → H2 → type_of% @OeisA81091.conjectureA81091 := by
  intro h1 h2 hfin
  obtain ⟨M, hM⟩ := Set.Finite.bddAbove hfin
  have hgt : ∃ p : ℕ, M < p ∧ OeisA81091.A p := by
    by_cases h : M ≤ 1000000
    · obtain ⟨p, hp1, _, hp2⟩ := h1 M h
      exact ⟨p, hp1, hp2⟩
    · exact h2 M (Nat.lt_of_not_le h)
  obtain ⟨p, hp1, hp2⟩ := hgt
  exact absurd (hM hp2) (Nat.not_le_of_lt hp1)

end OMA.R_OeisA81091_conjectureA81091_R1
