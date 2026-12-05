import Mathlib

/-!
# OEIS A348424: prime offsets above the largest prime factor of a primorial

Source: https://oeis.org/A348424
Credit: @lightsmite

The sequence (Bill McEachen, Nov 04 2021) comes from a mechanism: for the primorial
`P = A002110(n) = prime(1)·…·prime(n)`, test `P + q` for the primes `q` in increasing order,
starting with the first prime above the largest prime factor `prime(n)` of `P`, until `P + q` is
prime; `a(n)` is the number of primes tried, i.e. `π(q) - n` for the first successful `q`
(the GAP program in the entry). The author's conjectures:

* Conjecture 1: "The mechanism always returns a prime in a finite number of iterations (term
  always exists). So the sequence would be infinite."
* Conjecture 2: "Terms will always be less than the associated offset. (So for n=33, the base
  primorial is 72047817630210000485677936198920432067383702541010310, with largest pf=137. The
  entry of 84 is less than 137.)"

Formalization notes:
* `n ≥ 1` throughout: the mechanism starts above the largest prime factor of `P`, and
  `A002110(0) = 1` has none (the entry calls `a(0) = 1` "just the trivial case").
* `prime(n)` (1-indexed) is `Nat.nth Nat.Prime (n - 1)`; `π` is `Nat.primeCounting`.
* Conjecture 2 is read as in its worked example: the term is compared with the largest prime
  factor `prime(n)` of the primorial, i.e. `a(n) < prime(n)`.
* `a n` uses `sInf`; Conjecture 1 (stated alongside) says the set is nonempty, so `a n` is the
  iteration count of the mechanism and the ℕ subtraction `π(q) - n` is exact (`π(q) ≥ n + 1`).
* The entry's name defines `a(n)` through the next prime after `P + 1` and sets `a(n) = 0` when
  that prime minus `P` is composite; the conjectures speak of the mechanism above, which is what is
  formalized. Both readings reproduce all 81 listed terms `a(0..80)` (numeric check), and
  `a(n) < prime(n)` holds for `1 ≤ n ≤ 80`.
-/

namespace OMA.S_oeis_a348424

/-- A002110(n): the product of the first `n` primes. -/
noncomputable def primorialFirst (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

/-- The prime offset returned by the mechanism: the least prime `q > prime(n)` such that
`A002110(n) + q` is prime. -/
noncomputable def offset (n : ℕ) : ℕ :=
  sInf {q : ℕ | q.Prime ∧ Nat.nth Nat.Prime (n - 1) < q ∧ (primorialFirst n + q).Prime}

/-- A348424(n) for `n ≥ 1`: the number of iterations of the mechanism, `π(offset) - n`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.primeCounting (offset n) - n

theorem main :
    (∀ n : ℕ, 1 ≤ n →
      ∃ q : ℕ, q.Prime ∧ Nat.nth Nat.Prime (n - 1) < q ∧ (primorialFirst n + q).Prime) ∧
    (∀ n : ℕ, 1 ≤ n → a n < Nat.nth Nat.Prime (n - 1)) := by
  sorry

end OMA.S_oeis_a348424
