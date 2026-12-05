import Mathlib

/-!
# Reverse and Add! in base 2: lower(k) family in OEIS A306516 and infinitely many seeds

Source: https://oeis.org/A306516 (A. H. M. Smeets, Feb 21 2019).

OEIS A306516 lists the decimal representations of binary numbers with string structure `10s00`
(`s ∈ {0, 1}*`) that enter a non-palindromic cycle of length 4 under the Reverse and Add!
procedure in base 2 (`radd n = n + rev₂(n)`) and are not in the trajectory of any smaller
such number.

The entry conjectures (comments of A306516):
* Every number `lower(k) = 81 * 2^k + 2^⌊(k+6)/2⌋ + 2^6 * (2^⌊(k-8)/2⌋ - 1) + 4` for `k ≥ 11`
  (as defined in A306514) belongs to A306516.
* Consequently, there are infinitely many seeds for the Reverse and Add! procedure in base 2
  (numbers with no `radd`-preimage whose trajectories never hit a binary palindrome and are
  pairwise disjoint).

Modelling choices:
* `binDigits n = (Nat.digits 2 n).reverse` is the standard MSB-first binary expansion of `n`.
  `rev2 n = Nat.ofDigits 2 (Nat.digits 2 n).reverse` reverses the binary digits of `n`, and
  `radd n = n + rev2 n` is one base-2 Reverse and Add! step.
* A non-palindromic length-4 cycle (`HasPeriod4Cycle n`) means no iterate `radd^[t] n` is a
  binary palindrome and the binary expansion grows with period 4 via Smeets's `S_a` production
  `10 s 00 ↦ 10 1^m s 0^m 00` at step `4 * m` for all `m : ℕ`.
* In the A306516 minimality condition, `m < n` ranges over numbers with structure `10s00`
  (matching the OEIS terms themselves: e.g. `a(1) = 84 = radd 35` and `a(12) = 166212 =
  lower 11 = radd 66243`, where `35 = 100011₂` and `66243 = 10000001011000011₂` are odd and
  do not have structure `10s00`).
* The informal context-free grammar remark in A306516 mentions unspecified terminating strings
  `T_a0, T_b0, T_c0, T_d0` and is not a self-contained claim; `main` states the two precise
  conjectures: `∀ k ≥ 11, InA306516 (lower k)` and the existence of infinitely many base-2
  Reverse and Add! seeds with pairwise disjoint non-palindromic trajectories.
-/

namespace OMA.S_oeis_a306516

/-- The MSB-first binary digits of `n`. -/
def binDigits (n : ℕ) : List ℕ :=
  (Nat.digits 2 n).reverse

/-- Reverse the binary representation of `n` (ignoring leading zeros of the reversed string). -/
def rev2 (n : ℕ) : ℕ :=
  Nat.ofDigits 2 (Nat.digits 2 n).reverse

/-- One step of the Reverse and Add! procedure in base 2. -/
def radd (n : ℕ) : ℕ :=
  n + rev2 n

/-- `n` is a palindrome in base 2. -/
def IsBinPalindrome (n : ℕ) : Prop :=
  (Nat.digits 2 n).reverse = Nat.digits 2 n

/-- `n` has binary string structure `10s00` for some binary string `s`. -/
def HasStructure10s00 (n : ℕ) : Prop :=
  ∃ s : List ℕ, binDigits n = [1, 0] ++ s ++ [0, 0]

/-- `n` enters a non-palindromic period-4 growth cycle `10 1^m s 0^m 00` under `radd`. -/
def HasPeriod4Cycle (n : ℕ) : Prop :=
  (∀ t : ℕ, ¬ IsBinPalindrome (radd^[t] n)) ∧
  ∃ s : List ℕ, ∀ m : ℕ,
    binDigits (radd^[4 * m] n) = [1, 0] ++ List.replicate m 1 ++ s ++ List.replicate m 0 ++ [0, 0]

/-- Membership in OEIS A306516: structure `10s00`, non-palindromic length-4 cycle under base-2
Reverse and Add!, and not in the `radd`-trajectory of any smaller number with structure `10s00`. -/
def InA306516 (n : ℕ) : Prop :=
  HasStructure10s00 n ∧
  HasPeriod4Cycle n ∧
  ∀ m : ℕ, HasStructure10s00 m → m < n → ∀ t : ℕ, radd^[t] m ≠ n

/-- The explicit family `lower(k)` from A306514 / A306516 for `k ≥ 11`. -/
def lower (k : ℕ) : ℕ :=
  81 * 2 ^ k + 2 ^ ((k + 6) / 2) + 2 ^ 6 * (2 ^ ((k - 8) / 2) - 1) + 4

/-- Every `lower(k)` for `k ≥ 11` belongs to OEIS A306516, and there exist infinitely many base-2
Reverse and Add! seeds (numbers with no `radd`-preimage that never reach a binary palindrome and
have pairwise disjoint trajectories). -/
theorem main :
    (∀ k : ℕ, 11 ≤ k → InA306516 (lower k)) ∧
    ∃ S : Set ℕ, S.Infinite ∧
      (∀ y ∈ S, (∀ z : ℕ, radd z ≠ y) ∧ ∀ t : ℕ, ¬ IsBinPalindrome (radd^[t] y)) ∧
      (∀ y₁ ∈ S, ∀ y₂ ∈ S, y₁ ≠ y₂ → ∀ t₁ t₂ : ℕ, radd^[t₁] y₁ ≠ radd^[t₂] y₂) := by
  sorry

end OMA.S_oeis_a306516
