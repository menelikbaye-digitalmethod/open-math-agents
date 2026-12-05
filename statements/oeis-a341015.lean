import Mathlib

/-!
# OEIS A341015: numbers k such that A124446(k) = 1

Source: https://oeis.org/A341015 (with https://oeis.org/A124446, https://oeis.org/A066840,
https://oeis.org/A124440)
Credit: @Timochouk

For `n ≥ 1` let
* `A066840(n)` be the sum of the integers `k` with `1 ≤ k ≤ n/2` and `gcd(k, n) = 1`;
* `A124440(n)` be the sum of the integers `k` with `n/2 ≤ k ≤ n` and `gcd(k, n) = 1`;
* `A124446(n) = gcd(A066840(n), A124440(n))`.

A341015 lists the `k ≥ 1` with `A124446(k) = 1`:
`1, 2, 3, 4, 5, 6, 9, 18, 25, 27, 54, 81, 125, …`. The entry notes that it contains every
number of the forms `3^j`, `2*3^j` and `5^j`, and records the conjecture

  the only term not of one of those forms is `4`.

Conventions. For an integer `k`, the condition `k ≤ n/2` is `k ≤ n / 2` in `ℕ` (floor), and
`n/2 ≤ k` is `(n + 1) / 2 ≤ k` (ceiling). `j` ranges over `ℕ`, so `1 = 3^0` and `2 = 2*3^0`
are of the listed forms. The conjecture is stated as an equality of sets: the terms that are
not of the listed forms are exactly `{4}`. This includes the fact that `4` is a term
(`gcd(1, 4) = 1`). These definitions reproduce A124446(1..31) and the terms of A341015
below `4000` (checked by computer).

This file only states the conjecture; it proves nothing.
-/

namespace OMA.S_oeis_a341015

/-- A066840(n): the sum of the `k` with `1 ≤ k ≤ n/2` coprime to `n`. -/
def lowerSum (n : ℕ) : ℕ :=
  ∑ k ∈ (Finset.Icc 1 (n / 2)).filter (fun k => Nat.Coprime k n), k

/-- A124440(n): the sum of the `k` with `n/2 ≤ k ≤ n` coprime to `n`. -/
def upperSum (n : ℕ) : ℕ :=
  ∑ k ∈ (Finset.Icc ((n + 1) / 2) n).filter (fun k => Nat.Coprime k n), k

/-- `k` is a term of A341015: `k ≥ 1` and `A124446(k) = gcd(A066840(k), A124440(k)) = 1`. -/
def IsTerm (k : ℕ) : Prop := 1 ≤ k ∧ Nat.gcd (lowerSum k) (upperSum k) = 1

/-- `k` has one of the forms `3^j`, `2*3^j` or `5^j`. -/
def SpecialForm (k : ℕ) : Prop := ∃ j : ℕ, k = 3 ^ j ∨ k = 2 * 3 ^ j ∨ k = 5 ^ j

/-- The conjecture: the only term of A341015 that is not of the form `3^j`, `2*3^j` or `5^j`
is `4`. -/
theorem main : {k : ℕ | IsTerm k ∧ ¬ SpecialForm k} = {4} := by
  sorry

end OMA.S_oeis_a341015
