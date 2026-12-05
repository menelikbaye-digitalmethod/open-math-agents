import Mathlib

/-!
# OEIS A399375: odd k with A348717(A163511(k)) ≤ A348717(k); equality only at Mersenne primes

Source: https://oeis.org/A399375 (see also https://oeis.org/A364297)
Credit: @lightsmite

A399375 lists the odd numbers `k` for which `A348717(A163511(k)) ≤ A348717(k)`. Antti Karttunen
(Sep 11 2026) writes: "It is conjectured that the equivalence is attained only with Mersenne primes
(A000668). This is equivalent to the conjecture given in A364297." The conjecture of A364297
(Antti Karttunen, Aug 15 2023) reads: "Mersenne primes (A000668) gives all such odd numbers k for
which a(k) = A348717(k)", where `A364297(k) = A348717(A163511(k))`.

Definitions used:
* `A003961(n)`: replace every prime factor `p` of `n` (with multiplicity) by the next larger prime;
  `A003961(1) = 1`.
* `A163511`: `a(0) = 1`, `a(1) = 2`, and for `n ≥ 2`, `a(2n) = 2·a(n)`, `a(2n+1) = A003961(a(n))`
  (the binary tree of A163511: left child doubles the parent, right child applies A003961;
  equivalent to the closed form in the OEIS name).
* `A348717(n)`: the least `k` such that `A003961^i(k) = n` for some `i ≥ 0` (the OEIS name; `k`
  ranges over positive integers, so `k = 0`, which `A003961` would send to `1`, is excluded).

Formalization notes: the conjecture is stated as the set equality of A364297: for every odd `k`,
`A348717(A163511(k)) = A348717(k)` holds iff `k` is a Mersenne prime (a prime of the form `2^p - 1`).
Since equality implies `≤`, restricting `k` to the terms of A399375 does not change the statement.
The definitions reproduce A163511(0..29) and A348717(1..39) (checked by evaluation), and a numeric
check reproduces the listed terms of A399375 and finds equality exactly at 3, 7, 31, 127, 8191,
131071 among odd `k < 2^17`.
-/

namespace OMA.S_oeis_a399375

/-- The least prime strictly greater than `p`. -/
def nextPrime (p : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (p + 1))

/-- A003961: fully multiplicative, each prime factor replaced by the next prime. -/
def A003961 (n : ℕ) : ℕ := (n.primeFactorsList.map nextPrime).prod

/-- A163511 (offset 0): `a(0) = 1`, `a(1) = 2`, `a(2n) = 2 a(n)`, `a(2n+1) = A003961(a(n))`. -/
def A163511 (n : ℕ) : ℕ :=
  if n ≤ 1 then n + 1
  else if n % 2 = 0 then 2 * A163511 (n / 2) else A003961 (A163511 (n / 2))
decreasing_by all_goals omega

/-- A348717(n): the least positive `k` such that some iterate of A003961 sends `k` to `n`. -/
noncomputable def A348717 (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ ∃ i : ℕ, A003961^[i] k = n}

theorem main :
    ∀ k : ℕ, Odd k →
      (A348717 (A163511 k) = A348717 k ↔ (k.Prime ∧ ∃ p : ℕ, mersenne p = k)) := by
  sorry

end OMA.S_oeis_a399375
