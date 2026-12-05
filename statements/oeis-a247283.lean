import Mathlib

/-!
# A247283: Positions of subrecords in A048673.

Source: https://oeis.org/A247283
Credit: @xor2k

Chai Wah Wu (Jul 30 2020), in the formula section of A247283:
  Conjectures: a(n) = 2*a(n-2) for n > 6.
  G.f.: x*(3*x^5 - x^3 + x^2 - 7*x - 5)/(2*x^2 - 1).

Both sentences of the conjecture are stated (one conjunction).

Conventions:
* `nextPrime p` is the least prime greater than p; `shift` is A003961 (completely multiplicative,
  prime(k) -> prime(k+1)), i.e. shift(m) = prod over p^e || m of nextPrime(p)^e, shift(1) = 1.
* `f` is A048673: f(n) = (A003961(n) + 1) / 2 (exact division, A003961(n) is odd), for n >= 1.
* Records of f: positions n >= 1 with f(j) < f(n) for all 1 <= j < n (the PARI program of A247283:
  a record is a strict new maximum). The entry gives no formal definition of subrecord; it is taken
  from the PARI program of the entry: the positions which are not records fall into maximal runs
  (gaps) between consecutive record positions; for each nonempty gap the subrecord position is the
  position of the maximum of f on that gap, the first one in case of ties (the program updates only
  on a strict increase). So n is a subrecord position iff n is not a record and for every other
  j >= 1 such that no record position lies between j and n (inclusive), f(j) < f(n) if j < n and
  f(j) <= f(n) if j > n. (The Scheme program of the entry instead uses the intervals between
  consecutive terms of A029744, which are the record positions of f; our definition does not use
  A029744.)
* The terms are the subrecord positions in increasing order, offset 1: a(n) = `Nat.nth (· ∈ S) (n - 1)`.
* The recurrence is stated for every n >= 7 (n > 6). The g.f. is stated for the series with constant
  term 0 and coefficient a(n) at X^n for n >= 1, as an identity of formal power series over ℚ:
  (∑ a(n) X^n) * (2 X^2 - 1) = X * (3 X^5 - X^3 + X^2 - 7 X - 5).

Numerical check: a Python copy of these definitions (records and gaps of f computed from f itself)
gives 5, 7, 9, 15, 18, 27, 36, 54, 72, 108, 144, 216, 288, 432, 576, 864, 1152, 1728, 2304, 3456, ...;
compared with DATA: identical for all 40 terms of the DATA field.
-/

namespace OMA.S_oeis_a247283

/-- The least prime greater than `p`. -/
def nextPrime (p : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (p + 1))

/-- A003961: replace each prime `p` in the factorization by the next prime. -/
def shift (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, nextPrime p ^ m.factorization p

/-- A048673: (A003961(n) + 1) / 2. -/
def f (n : ℕ) : ℕ := (shift n + 1) / 2

/-- n is the position of a record of A048673. -/
def IsRecord (n : ℕ) : Prop := 1 ≤ n ∧ ∀ j : ℕ, 1 ≤ j → j < n → f j < f n

/-- Positions of subrecords of A048673: the first position of the maximum of f on a maximal run
of non-record positions. -/
def S : Set ℕ :=
  {n | 1 ≤ n ∧ ¬ IsRecord n ∧ ∀ j : ℕ, 1 ≤ j → j ≠ n →
    (∀ i : ℕ, min j n ≤ i → i ≤ max j n → ¬ IsRecord i) →
      (j < n → f j < f n) ∧ (n < j → f j ≤ f n)}

/-- A247283 (offset 1): the n-th subrecord position in increasing order. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (· ∈ S) (n - 1)

/-- Wu's conjectures: the recurrence for n > 6 and the rational g.f. -/
theorem main : (∀ n : ℕ, 7 ≤ n → a n = 2 * a (n - 2)) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (2 * PowerSeries.X ^ 2 - 1) =
      PowerSeries.X * (3 * PowerSeries.X ^ 5 - PowerSeries.X ^ 3 + PowerSeries.X ^ 2
        - 7 * PowerSeries.X - 5) := by
  sorry

end OMA.S_oeis_a247283
