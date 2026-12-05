import Mathlib

/-!
# A213537: record first differences of A213536, a cousin prime recurrence sequence

Source: https://oeis.org/A213537
Credit: @trnorga

A213536 is the Rowland-style prime generating recurrence with cousin primes,

  b 1 = 14,  b n = b (n-1) + gcd (n + 5) (b (n-1)) for n even,
              b n = b (n-1) + gcd (n + 1) (b (n-1)) for n odd,   n > 1,

whose first terms are `14, 21, 22, 23, 24, 25, 26, 39, 40, 45, 48, ...`. A213537 lists its
record first differences, i.e. the successive new maxima of `b n - b (n-1)`:

  7, 13, 37, 79, 163, 499, 1279, 2683, 5503, 11443, 23977, 48193, 96457, 194809, ...

The entry A213537 points to the conjectures of A213536, the first of which reads:

  Conjecture: Record differences a(n) - a(n-1) (A213537) are a strict subset of the smaller of
  cousin primes (A023200).

A023200 is the sequence of primes `p` such that `p + 4` is also prime (the smaller member of a
pair of cousin primes). The statement below is the inclusion claimed there: every record
difference of the first differences of A213536 is such a prime. The word `strict` is the remark
that the inclusion is not an equality - `3` belongs to A023200 but is not a record difference,
the first difference of A213536 being `7` and record differences increasing - so it adds nothing
about the record differences themselves and is not part of the claim stated here.

Conventions: `b k` is `A213536(k+1)`, so `b 0 = 14` (the offset of A213536 is 1); `d k` is the
first difference `b (k+1) - b k`; `IsRecordDiff v` says that `v` occurs among the first
differences and every earlier first difference is smaller, i.e. `v` is a record difference in
the sense of A213537. This file only states the conjecture; nothing is proved here.
-/

namespace OMA.S_oeis_a213537

/-- A213536 shifted by one: `b k = A213536(k+1)`, so `b 0 = 14` and `b (k+1)` is obtained from
`b k` by adding `gcd (n + 5) (b k)` for `n = k + 2` even and `gcd (n + 1) (b k)` for `n` odd. -/
def b : ℕ → ℕ
  | 0 => 14
  | (k + 1) =>
      b k + if (k + 2) % 2 = 0 then Nat.gcd (k + 2 + 5) (b k) else Nat.gcd (k + 2 + 1) (b k)

/-- The first differences of A213536: `d k = A213536(k+2) - A213536(k+1)`. -/
def d (k : ℕ) : ℕ := b (k + 1) - b k

/-- `v` is a record difference of A213536 (a term of A213537): `v` is a first difference and
all earlier first differences are smaller than `v`. -/
def IsRecordDiff (v : ℕ) : Prop := ∃ k : ℕ, d k = v ∧ ∀ j : ℕ, j < k → d j < v

/-- Conjecture (OEIS A213536, stated for A213537): every record difference of A213536 is a prime
`p` with `p + 4` prime, i.e. the smaller member of a pair of cousin primes. -/
theorem main : ∀ v : ℕ, IsRecordDiff v → v.Prime ∧ (v + 4).Prime := by
  sorry

end OMA.S_oeis_a213537
