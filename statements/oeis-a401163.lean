import Mathlib

/-!
# A401163: prime reincarnation terminates

Source: https://oeis.org/A401163
Credit: @rantech-za

The OEIS comment describes the process. Given a prime p, split its decimal representation into
consecutive segments such that (i) no segment equals 1, (ii) no segment has a leading zero, and
(iii) at least one segment is composite. Replace every composite segment by its prime factors in
ascending order (with multiplicity), keep prime segments, and concatenate everything in the
original order. If the concatenated number is prime, the process terminates; otherwise the
splitting is repeated on the new number. It is conjectured that every prime eventually
terminates.

Reading chosen here (from the linked preprint, Li Jingtao, Prime reincarnation, Zenodo
10.5281/zenodo.23393923, Section 7, Conjecture 1: every prime eventually reaches a prime):

* A segment is a nonempty block of digits, read big-endian. A segment with a nonzero leading
  digit and value different from 1 has value at least 2, so a non-prime segment is composite.
  This matches the author program (segments 1 and segments starting with 0 are skipped).
* `Step n m` says that one legal split of n (with at least one composite segment) yields m.
  Every composite number has a step (the whole number as one segment), so the process only
  stops at a prime.
* The process branches, and the source counts the shortest number of steps to a prime (the
  author program is a breadth first search), so terminating means that SOME sequence of at
  least one step reaches a prime. The first prime on such a sequence is where the process
  terminates.
* Primes with no legal split at all (immortal primes, Rule 5 of the preprint, such as 2, 11, 23)
  cannot start the process; the preprint lists them separately, so the conjecture is stated for
  primes that have at least one legal split. This is the same as counting an immortal prime as
  terminated after zero steps; the unrestricted reading is false already at p = 2.
  Under this definition there are exactly 65 immortal primes up to 12503, as the preprint states.
-/

namespace OMA.S_oeis_a401163

/-- Decimal digits of `n`, most significant first (empty for `0`). -/
def toDigits (n : ℕ) : List ℕ := (Nat.digits 10 n).reverse

/-- The number written by a big-endian list of decimal digits. -/
def val (s : List ℕ) : ℕ := Nat.ofDigits 10 s.reverse

/-- A legal segment: nonempty, no leading zero, and not equal to 1. -/
def LegalSeg (s : List ℕ) : Prop := s ≠ [] ∧ s.head? ≠ some 0 ∧ val s ≠ 1

/-- What a segment becomes: a prime segment is kept, a composite segment is replaced by the
digits of its prime factors in ascending order, with multiplicity. -/
def image (s : List ℕ) : List ℕ :=
  if (val s).Prime then s else ((val s).primeFactorsList.map toDigits).flatten

/-- One reincarnation step from `n` to `m`. -/
def Step (n m : ℕ) : Prop :=
  ∃ segs : List (List ℕ), segs.flatten = toDigits n ∧ (∀ s ∈ segs, LegalSeg s) ∧
    (∃ s ∈ segs, ¬ (val s).Prime) ∧ m = val (segs.map image).flatten

/-- Every prime that has a legal split eventually reaches a prime. -/
theorem main : ∀ p : ℕ, p.Prime → (∃ m, Step p m) →
    ∃ q : ℕ, q.Prime ∧ Relation.TransGen Step p q := by
  sorry

end OMA.S_oeis_a401163
