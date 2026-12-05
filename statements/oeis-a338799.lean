import Mathlib

/-!
# A338799: Smallest number that is the sum of two n-th powers of primes in two different ways.

Source: https://oeis.org/A338799
Credit: @sobrien032

Definition (Ilya Gutkovskiy, 2020; OEIS revision #21, offset `1,1`): the first index is 1,
and the first listed term, `a(1) = 10`, already exceeds 1. For each `n ≥ 1`, `a n` is
the least natural number with two different unordered representations as a sum of two
`n`-th powers of primes. Each unordered pair is recorded in nondecreasing order.
Repetitions within a pair are allowed, as in `10 = 3 + 7 = 5 + 5`.
The sequence takes values in `Option ℕ`, with `none` for a missing term or an index
below the offset.

The Lander–Parkin–Selfridge conjecture concerns arbitrary positive exponents and
two nonempty finite families of positive integers. An equality of their power
sums with no base present on both sides forces the total number of summands,
counted with multiplicity, to be at least the exponent. See question (c) on
p. 458 of https://doi.org/10.1090/S0025-5718-1967-0222008-0.
Uniqueness means that for each natural number the set of representing unordered
pairs of positive bases has at most one element.

Robert Israel, Nov 13 2020:
"The Lander, Parkin, and Selfridge conjecture implies that for n >= 5 a number can be the sum of two n-th powers of positive integers in at most one way, and in particular that a(n) does not exist for n >= 5."
-/

namespace OMA.S_oeis_a338799

/-- The general term-count conjecture for disjoint sums of like powers. -/
def LanderParkinSelfridge : Prop :=
  ∀ (k m n : ℕ) (x : Fin m → ℕ) (y : Fin n → ℕ),
    0 < k → 0 < m → 0 < n →
    (∀ i, 0 < x i) → (∀ j, 0 < y j) → (∀ i j, x i ≠ y j) →
    (∑ i, x i ^ k) = (∑ j, y j ^ k) → k ≤ m + n

/-- A representation by a nondecreasing pair of positive bases. -/
def Represents (n value : ℕ) (p : ℕ × ℕ) : Prop :=
  0 < p.1 ∧ p.1 ≤ p.2 ∧ p.1 ^ n + p.2 ^ n = value

/-- Two distinct representations with prime bases. -/
def PrimeCollision (n value : ℕ) : Prop :=
  ∃ p q : ℕ × ℕ, Represents n value p ∧ Represents n value q ∧
    p.1.Prime ∧ p.2.Prime ∧ q.1.Prime ∧ q.2.Prime ∧ p ≠ q

open Classical in
/-- The least value with two prime representations, when one exists at an index at least 1. -/
noncomputable def a (n : ℕ) : Option ℕ :=
  if h : 1 ≤ n ∧ ∃ value, PrimeCollision n value then some (Nat.find h.2) else none

theorem main :
    LanderParkinSelfridge → ∀ n : ℕ, 5 ≤ n →
      (∀ value : ℕ, {p | Represents n value p}.Subsingleton) ∧ a n = none := by
  sorry

end OMA.S_oeis_a338799
