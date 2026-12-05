import Mathlib

/-!
# A318712: Numbers k for which a riffle shuffle permutation with two or more packets permutes
all except the first and the last of the k cards.

Source: https://oeis.org/A318712
Conjecture (formula section of the entry): "Apparently a(n) = A225184(n+1) + 1."
A225184: "Primes p with a primitive root that divides p+1."

Formalization notes.
* Cards are indexed from 0 (the entry's card r is position r - 1 here). A deck of k = m * s
  cards is cut into m packets of s cards; position x lies in packet x / s at place x % s.
  The shuffle stacks the cards with the lowest place of each packet in packet order, so the
  card at position x moves to position (x % s) * m + x / s, as in the entry's comment
  ((p,q) becomes the card number (q-1)*m + p). `shuffle m s` is this map.
* "Two or more packets" and, as in the entry's MATLAB program, a proper divisor: m is a
  divisor of k with 2 <= m < k. The first and last cards are always fixed; following the
  entry's comment and program, k is a term when the cycle of the second card (position 1)
  has exactly k - 2 elements, i.e. it is the only nontrivial orbit and contains all the
  other k - 2 cards. `isTerm k` says this.
* `isA225184 p`: p is prime and some divisor r of p + 1 has multiplicative order exactly
  p - 1 modulo p (r^(p-1) = 1 mod p and r^t is not 1 mod p for 1 <= t < p - 1), as in the
  PARI program of A225184 (znorder(Mod(r,p)) == eulerphi(p)). This gives 2, 3, 5, 11, ...
* Both entries have offset 1. Since it is not known whether these sequences are infinite,
  "a(n) = A225184(n+1) + 1" is stated as: for every n >= 1 and every k, k is the n-th term
  of A318712 if and only if k = p + 1 where p is the (n+1)-th term of A225184. The n-th term
  (n >= 1) of a set is an element of it with exactly n - 1 smaller elements (`Nat.count`).
-/

namespace OMA.S_oeis_a318712

/-- The shuffle of a deck of m * s cards cut into m packets of s cards, on positions from 0. -/
def shuffle (m s x : ℕ) : ℕ := (x % s) * m + x / s

/-- A318712: some cut into m packets (2 <= m < k, m divides k) puts all cards but the first
and last into one cycle: the cycle of position 1 has exactly k - 2 elements. -/
def isTerm (k : ℕ) : Prop :=
  ∃ m ∈ Nat.divisors k, 2 ≤ m ∧ m < k ∧
    (shuffle m (k / m))^[k - 2] 1 = 1 ∧
    ∀ t ∈ Finset.Ico 1 (k - 2), (shuffle m (k / m))^[t] 1 ≠ 1

instance : DecidablePred isTerm := fun k => by unfold isTerm; infer_instance

/-- A225184: primes p with a primitive root that divides p + 1. -/
def isA225184 (p : ℕ) : Prop :=
  p.Prime ∧ ∃ r ∈ Nat.divisors (p + 1), r ^ (p - 1) % p = 1 ∧
    ∀ t ∈ Finset.Ico 1 (p - 1), r ^ t % p ≠ 1

instance : DecidablePred isA225184 := fun p => by unfold isA225184; infer_instance

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ,
    (isTerm k ∧ Nat.count isTerm k = n - 1) ↔
      ∃ p, k = p + 1 ∧ isA225184 p ∧ Nat.count isA225184 p = n := by
  sorry

end OMA.S_oeis_a318712
