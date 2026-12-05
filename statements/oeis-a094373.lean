import Mathlib

/-!
# A094373: Ianakiev's palindrome conjecture

Source: https://oeis.org/A094373
Credit: @ivillar

Status: open conjecture (Ivan N. Ianakiev, Aug 20 2019)

A094373 (offset 0): expansion of (1-x-x^2)/((1-x)*(1-2*x)); data 1, 2, 3, 5, 9, 17, 33, 65, 129, ...

Conjecture (Ivan N. Ianakiev, Aug 20 2019): Take A007843 and count the repeated values. The result is
1,1,2,1,3,1,2,1,4,1,2,1,3,1,2,1,5,.... Build a third sequence, where a(1) = 1 and a(n) equals the length
(greater than 1) of the shortest palindromic subsequence of consecutive terms of the second sequence
starting with a(n) of the second sequence. The third sequence starts 1,3,5,3,9,3,5,3,17,3,5,3,9,3,5,3,33,....
Conjecturally, in the third sequence: (1) the indices of the first occurrence of each value form the
present sequence and (2) for n>1, a(n) is in the a(n-1)-th position.

Formalization:
* `A007843 n` is the least positive integer k such that 2^n divides k! (A007843, offset 0; data
  1, 2, 4, 4, 6, 8, 8, 8, 10, ...).
* `val j` is the (j+1)-th smallest value taken by A007843 (j ≥ 0), and the second sequence (offset 1) is
  `second j`, the number of indices n with A007843(n) = val (j - 1): how often the j-th distinct value of
  A007843 is repeated (A007843 is nondecreasing, so these are its run lengths).
* The third sequence (offset 1): `third 1 = 1`, and for n ≥ 2, `third n` is the least L > 1 such that the L
  consecutive terms second n, ..., second (n + L - 1) form a palindrome.
* `firstOcc n`: n ≥ 1 and third m ≠ third n for every 1 ≤ m < n, i.e. n is the index of the first
  occurrence of its value in the third sequence.
* A094373 is the sequence a whose ordinary generating function, multiplied by (1-x)(1-2x), equals
  1 - x - x^2 (over ℤ); this determines a (its terms are positive integers).
  Part (1): for every k ≥ 0 the k-th smallest first-occurrence index (`Nat.nth firstOcc k`, counted from 0)
  is a(k). Part (2): third (a(n-1)) = a(n) for n > 1.
-/

namespace OMA.S_oeis_a094373

open PowerSeries

/-- A007843(n): the least positive integer k such that 2^n divides k!. -/
noncomputable def A007843 (n : ℕ) : ℕ := sInf {k : ℕ | 0 < k ∧ 2 ^ n ∣ k.factorial}

/-- The (j+1)-th smallest value taken by A007843 (j ≥ 0). -/
noncomputable def val (j : ℕ) : ℕ := Nat.nth (fun v => v ∈ Set.range A007843) j

/-- The second sequence (offset 1): how often the j-th distinct value of A007843 is repeated. -/
noncomputable def second (j : ℕ) : ℕ := Nat.card {n : ℕ // A007843 n = val (j - 1)}

/-- The third sequence (offset 1): third 1 = 1, and for n ≥ 2 the least L > 1 such that
second n, ..., second (n + L - 1) is a palindrome. -/
noncomputable def third (n : ℕ) : ℕ :=
  if n = 1 then 1
  else sInf {L : ℕ | 1 < L ∧ ∀ i < L, second (n + i) = second (n + (L - 1 - i))}

/-- n is the index of the first occurrence of its value in the third sequence. -/
def firstOcc (n : ℕ) : Prop := 1 ≤ n ∧ ∀ m, 1 ≤ m → m < n → third m ≠ third n

/-- Ianakiev's conjecture: (1) the first-occurrence indices of the third sequence, in increasing
order, are A094373; (2) for n > 1, the third sequence at position a(n-1) is a(n). -/
theorem main : ∀ a : ℕ → ℕ,
    PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 - 2 * X)) = 1 - X - X ^ 2 →
      (∀ k, Nat.nth firstOcc k = a k) ∧ (∀ n, 1 < n → third (a (n - 1)) = a n) := by
  sorry

end OMA.S_oeis_a094373
