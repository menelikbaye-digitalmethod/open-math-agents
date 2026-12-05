import Mathlib

/-!
# A237495: Primes which start a Cunningham chain of length 5 where every prime in the chain is the smaller of a pair of twin primes.

Source: https://oeis.org/A237495
Credit: @sobrien032

"This sequence is infinite under Dickson's conjecture."

Definition (Abhiram R Devesh, 2014; offset 1,1). The terms are the starting primes in
increasing order, with a(1) = 41887255409. The second 1 is the index of the first term
greater than 1 in absolute value. The statement uses infinitude of the set of starts,
so it does not require a total indexing function before infinitude is proved.

The example specifies a Cunningham chain of the first kind: start at p and repeatedly
send q to 2q + 1. The entry numbers its five terms from 1 to 5. In the code, the same
positions are i = 0 through 4, with term 2^i (p + 1) - 1 and twin 2^i (p + 1) + 1.
Each term and its twin must be prime. The entry's b-file applies exactly these ten
primality tests, allowing the chain to extend past the five specified terms. Its term
at index 51, for example, starts six twin pairs.

Dickson's conjecture quantifies over arbitrary finite families of affine linear forms
a_i n + b_i with integer coefficients and positive slopes. For every prime q, there
must be a positive n at which q divides none of the values. Then infinitely many
positive n give positive primes in all the forms. The code tests primality by
`Int.toNat` followed by `Nat.Prime`, which excludes nonpositive integer values.
-/

namespace OMA.S_oeis_a237495

/-- The term at position i of the first-kind Cunningham recurrence from p, starting at i = 0. -/
def chainTerm (p i : ℕ) : ℕ :=
  2 ^ i * (p + 1) - 1

/-- A starting prime of A237495, with all five specified twin pairs. -/
def IsTerm (p : ℕ) : Prop :=
  ∀ i : Fin 5, (chainTerm p i).Prime ∧ (chainTerm p i + 2).Prime

/-- Dickson's conjecture for arbitrary admissible finite families with positive slopes. -/
def DicksonConjecture : Prop :=
  ∀ (ι : Type) [Finite ι] (a b : ι → ℤ),
    (∀ i, 0 < a i) →
    (∀ q : ℕ, q.Prime → ∃ n : ℕ, 0 < n ∧ ∀ i, ¬ (q : ℤ) ∣ a i * (n : ℤ) + b i) →
    Set.Infinite {n : ℕ | 0 < n ∧ ∀ i, (a i * (n : ℤ) + b i).toNat.Prime}

/-- Under Dickson's conjecture, A237495 has infinitely many terms. -/
theorem main : DicksonConjecture → Set.Infinite {p : ℕ | IsTerm p} := by
  sorry

end OMA.S_oeis_a237495
