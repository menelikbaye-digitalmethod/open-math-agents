import Mathlib

/-!
# A273216: Initial prime numbers encountered by Collatz (3x+1) evaluation at odd, composite, ascending starts.

Source: https://oeis.org/A273216
Credit: @sobrien032

Definition (Bill McEachen, 2016, OEIS offset 1,1). List the positive odd composites
in increasing order, beginning with 9, 15, and 21. A composite is a natural number
greater than 1 that is not prime. At a positive even value, halve it. At a positive
odd value, replace it by three times that value plus one. Count these as separate
steps as in the entry's examples and programs.

For each index n ≥ 1, begin at the n-th odd composite and take the first prime
on that trajectory. Step zero is the starting value, which is composite. For example,
9 gives 28, 14, 7 and 15 gives 46, 23, so a(1) = 7 and a(2) = 23.
Each start gets one index even if its first prime also occurs at another index.
The second offset component is 1 because the first term already exceeds 1.

The term is represented by its graph: it exists at n exactly when that start has
a finite first-prime trace. The infinitude claim means that every index n ≥ 1 has
a term if the standard Collatz conjecture holds, meaning that every positive
integer reaches 1. The coverage claim concerns the first primes at the defined
indices, with no Collatz hypothesis. Both comments are included:

"The sequence is infinite provided the Collatz conjecture is true."
"Conjecture: every prime number is encountered except 3."
-/

namespace OMA.S_oeis_a273216

open Function

/-- One step of the unaccelerated Collatz iteration. -/
def step (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else 3 * x + 1

/-- The positive odd composite starting values. -/
def OddComposite (x : ℕ) : Prop :=
  1 < x ∧ x % 2 = 1 ∧ ¬ x.Prime

/-- The odd composite at one-based index n. -/
noncomputable def start (n : ℕ) : ℕ :=
  Nat.nth OddComposite (n - 1)

/-- The orbit starting at x reaches the prime p with no prime at any earlier step. -/
def FirstPrime (x p : ℕ) : Prop :=
  p.Prime ∧ ∃ k : ℕ, (step^[k]) x = p ∧ ∀ j < k, ¬ ((step^[j]) x).Prime

/-- The graph of A273216 on indices n ≥ 1. -/
def IsTerm (n p : ℕ) : Prop :=
  1 ≤ n ∧ FirstPrime (start n) p

/-- The usual Collatz conjecture for positive integers. -/
def CollatzConjecture : Prop :=
  ∀ x : ℕ, 0 < x → ∃ k : ℕ, (step^[k]) x = 1

/-- Collatz implies a term at every positive index, and the primes that occur are exactly those other than 3. -/
theorem main :
    (CollatzConjecture → ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, IsTerm n p) ∧
    (∀ p : ℕ, p.Prime → ((∃ n : ℕ, IsTerm n p) ↔ p ≠ 3)) := by
  sorry

end OMA.S_oeis_a273216
