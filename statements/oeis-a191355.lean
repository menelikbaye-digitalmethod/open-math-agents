import Mathlib

/-!
# OEIS A191355: Indices of terms in A069748 with two decimal digits 1 and all others 0

Source: https://oeis.org/A191355
Credit: Sudharsan Rajendiran

A069748 (offset 1) lists the numbers `k` such that `k` and `k^3` are both palindromes in base 10
(`0, 1, 2, 7, 11, 101, ...`). A191355 (offset 1) lists, in increasing order, the indices `i` such
that `A069748(i)` has exactly two decimal digits equal to `1` and all other digits `0`.
R. J. Mathar stated (Jul 11 2011) the equivalent conjecture
`a(n) = -(-1)^n/8 + A049347(n)/3 + 115/24 + n/6 + n^2/4`, where A049347 (offset 0) is periodic with
period 3, repeating `1, -1, 0`. We state this closed form for all `n ≥ 1`, over `ℚ`.

Conventions: a natural number is a palindrome when its list of base-10 digits `Nat.digits 10 k`
equals its reverse (so `0`, with empty digit list, is a palindrome, as in A069748). The `n`-th term
of a sequence listing the elements of a set in increasing order is `Nat.nth p (n - 1)`.
-/

namespace OMA.S_oeis_a191355

/-- `k` is a palindrome in base 10. -/
def IsPal (k : ℕ) : Prop := (Nat.digits 10 k).reverse = Nat.digits 10 k

/-- A069748(n) (offset 1): the `n`-th number `k` such that `k` and `k^3` are both palindromes. -/
noncomputable def A069748 (n : ℕ) : ℕ := Nat.nth (fun k => IsPal k ∧ IsPal (k ^ 3)) (n - 1)

/-- `k` has exactly two decimal digits `1` and all its other digits are `0`. -/
def TwoOnes (k : ℕ) : Prop :=
  (Nat.digits 10 k).count 1 = 2 ∧ ∀ d ∈ Nat.digits 10 k, d = 0 ∨ d = 1

/-- A191355(n) (offset 1): the `n`-th index `i ≥ 1` with `A069748(i)` of the form `TwoOnes`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => 1 ≤ i ∧ TwoOnes (A069748 i)) (n - 1)

/-- A049347(n): period 3, repeating `1, -1, 0`. -/
def A049347 (n : ℕ) : ℚ := if n % 3 = 0 then 1 else if n % 3 = 1 then -1 else 0

theorem main : ∀ n : ℕ, 1 ≤ n →
    (a n : ℚ) = -(-1 : ℚ) ^ n / 8 + A049347 n / 3 + 115 / 24 + (n : ℚ) / 6 + (n : ℚ) ^ 2 / 4 := by
  sorry

end OMA.S_oeis_a191355
