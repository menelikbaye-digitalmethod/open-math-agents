import Mathlib

/-!
# OEIS A386671: closed lattice walks by noncongruent primitive hypotenuses of length k

Source: https://oeis.org/A386671
Credit: Sudharsan Rajendiran

A386671 lists the integers `k` that can produce a closed walk in the square lattice via
noncongruent primitive `k`-length hypotenuses. The entry conjectures that all terms are products of
4 or more Pythagorean primes, including at least 4 different ones, and that all such walks have an
even number of hypotenuse segments, at least 6. We state these claims as a conjunction:
every term `k` has all prime factors `≡ 1 (mod 4)` and at least 4 distinct prime factors, and
every such closed walk has an even number of segments, at least 6. (The further remarks that there
are infinitely many series of a certain shape and that walks are bilaterally symmetric are not
precise enough to state.)

Conventions: a segment is a lattice vector `(a, b)` with `a² + b² = k²`, `a ≠ 0`, `b ≠ 0` and
`gcd(a, b) = 1` (the hypotenuse of a primitive Pythagorean triangle with legs `|a|, |b|`). Two
segments are congruent if they have the same unordered pair of leg lengths `{|a|, |b|}`. A closed
walk is a nonempty list of pairwise noncongruent segments whose vector sum is zero (the order of
the segments does not affect closedness). This reading reproduces the listed terms up to 480000.
-/

namespace OMA.S_oeis_a386671

/-- `v` is a primitive diagonal segment of length `k`. -/
def IsSeg (k : ℕ) (v : ℤ × ℤ) : Prop :=
  v.1 ^ 2 + v.2 ^ 2 = (k : ℤ) ^ 2 ∧ v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ Int.gcd v.1 v.2 = 1

/-- Two segments are congruent: same unordered pair of leg lengths. -/
def Congr (v w : ℤ × ℤ) : Prop :=
  (|v.1| = |w.1| ∧ |v.2| = |w.2|) ∨ (|v.1| = |w.2| ∧ |v.2| = |w.1|)

/-- `l` is a closed walk of pairwise noncongruent primitive `k`-length hypotenuses. -/
def IsWalk (k : ℕ) (l : List (ℤ × ℤ)) : Prop :=
  l ≠ [] ∧ (∀ v ∈ l, IsSeg k v) ∧ l.Pairwise (fun v w => ¬ Congr v w) ∧
    (l.map Prod.fst).sum = 0 ∧ (l.map Prod.snd).sum = 0

/-- `k` is a term of A386671. -/
def IsTerm (k : ℕ) : Prop := ∃ l : List (ℤ × ℤ), IsWalk k l

theorem main :
    (∀ k : ℕ, IsTerm k →
        (∀ p : ℕ, p.Prime → p ∣ k → p % 4 = 1) ∧ 4 ≤ k.primeFactors.card) ∧
      ∀ (k : ℕ) (l : List (ℤ × ℤ)), IsWalk k l → Even l.length ∧ 6 ≤ l.length := by
  sorry

end OMA.S_oeis_a386671
