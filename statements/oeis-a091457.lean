import Mathlib

/-!
# A091457: greatest numerator of the remainder in a reciprocal expansion of 1

Source: https://oeis.org/A091457

Write 1 = 1/x_1 + ... + 1/x_(n-1) + p/q with 1/x_1 >= ... >= 1/x_(n-1) >= p/q and gcd(p, q) = 1.
a(n) is the maximal p over all such expansions (offset 1): 1, 1, 1, 5, 59, 4951, 9770455, ... .
The corresponding denominators are A091458.

Conjecture (in the entry's comments): in the extremal expansion, x_i = A000058(i) for
i = 1..n-3, where A000058 is Sylvester's sequence 2, 3, 7, 43, 1807, ... .

Reading of the source:
* The x_i are positive integers and p/q > 0 (p, q positive, coprime); the chain of inequalities is
  the condition that x is nondecreasing and p/q <= 1/x_i for every i.
* An extremal expansion is one whose numerator p is maximal among all such expansions with n - 1
  unit fractions. The conjecture is stated for every extremal expansion, for n >= 4 (for n <= 3 the
  range i = 1..n-3 is empty).
* Index shift: A000058 has offset 0 (A000058(0) = 2, A000058(1) = 3, ...). Read with that offset
  the claim is false already for n = 4: the unique extremal expansion is
  1 = 1/2 + 1/3 + 1/11 + 5/66, so x_1 = 2 = A000058(0), not A000058(1) = 3. The extremal expansions
  for n = 4, 5, 6 (found by exhaustive search) are (2, 3, 11; 5/66), (2, 3, 11, 25; 59/1650) and
  (2, 3, 7, 121, 127; 4951/...), matching x_i = A000058(i-1). The conjecture is therefore read as
  x_i = A000058(i-1), i.e. with 0-indexed `x i = sylvester i` for i < n - 3.
-/

namespace OMA.S_oeis_a091457

/-- Sylvester's sequence A000058 (offset 0): 2, 3, 7, 43, 1807, ... -/
def sylvester : ℕ → ℕ
  | 0 => 2
  | (n + 1) => sylvester n ^ 2 - sylvester n + 1

/-- `1 = ∑ 1 / x i + p / q` with positive integers `x 0 ≤ x 1 ≤ ... ≤ x (n-2)`, positive coprime
`p, q`, and `p / q ≤ 1 / x i` for all `i`. -/
def IsExpansion (n : ℕ) (x : Fin (n - 1) → ℕ) (p q : ℕ) : Prop :=
  (∀ i, 0 < x i) ∧ Monotone x ∧ 0 < p ∧ 0 < q ∧ Nat.Coprime p q ∧
    (∀ i, (p : ℚ) / q ≤ 1 / (x i : ℚ)) ∧
    ∑ i, (1 / (x i : ℚ)) + (p : ℚ) / q = 1

/-- In every expansion with maximal numerator, the first n - 3 denominators are the first
n - 3 terms of Sylvester's sequence. -/
theorem main : ∀ n : ℕ, 4 ≤ n → ∀ (x : Fin (n - 1) → ℕ) (p q : ℕ), IsExpansion n x p q →
    (∀ (y : Fin (n - 1) → ℕ) (p' q' : ℕ), IsExpansion n y p' q' → p' ≤ p) →
    ∀ i : Fin (n - 1), i.val < n - 3 → x i = sylvester i.val := by
  sorry

end OMA.S_oeis_a091457
