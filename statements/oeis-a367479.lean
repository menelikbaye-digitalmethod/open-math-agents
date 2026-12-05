import Mathlib

/-!
# A367479: steps for prime(n) to reach 2 under a hailstone map on the primes

Source: https://oeis.org/A367479
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A367479(n) (offset 1) is the number of steps required for `prime(n)` to reach 2 when iterating
the following hailstone map: if `P == 5 (mod 6)`, then `P -> next_prime(P + ceiling(sqrt(P)))`,
otherwise `P -> previous_prime(ceiling(sqrt(P)))`; or -1 if `prime(n)` never reaches 2. Here
`next_prime(x)` is the next prime `>= x` and `previous_prime(x)` is the next prime `<= x`.
The terms start 0, 1, 8, 2, 7, 2, 6, 9, 5, 4, ...; for instance
5 -> 11 -> 17 -> 23 -> 29 -> 37 -> 7 -> 3 -> 2.

Conjecture (OEIS comment): this hailstone operation on prime numbers will always reach 2.

Formalization notes:
* `nextPrime x` is the least prime `>= x` and `prevPrime x` the greatest prime `<= x`
  (`sInf` and `sSup` of the corresponding sets of naturals; for a prime `P` not congruent to
  5 modulo 6 one has `ceiling(sqrt(P)) >= 2`, so the second set is nonempty and bounded).
* With these definitions the step counts reproduce all listed terms.
-/

namespace OMA.S_oeis_a367479

/-- `⌈√P⌉`. -/
noncomputable def ceilSqrt (P : ℕ) : ℕ :=
  ⌈Real.sqrt (P : ℝ)⌉₊

/-- The least prime `≥ x`. -/
noncomputable def nextPrime (x : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ x ≤ p}

/-- The greatest prime `≤ x`. -/
noncomputable def prevPrime (x : ℕ) : ℕ :=
  sSup {p : ℕ | p.Prime ∧ p ≤ x}

/-- The hailstone map of A367479. -/
noncomputable def step (P : ℕ) : ℕ :=
  if P % 6 = 5 then nextPrime (P + ceilSqrt P) else prevPrime (ceilSqrt P)

/-- Every prime reaches 2 under the map. -/
theorem main : ∀ P : ℕ, P.Prime → ∃ k : ℕ, step^[k] P = 2 := by
  sorry

end OMA.S_oeis_a367479
