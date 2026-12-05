import Mathlib

/-!
# A097563: Least integer that can be written as a sum of zero or more distinct squares in exactly n ways, or -1 if no such number exists.

Source: https://oeis.org/A097563
Credit: @jsnider3

Formalizes the conjecture of Charles R Greathouse IV (Sep 04 2015) recorded in A097563:
for n > 34189857569982621, this sequence is the integers > 37163, in order, interspersed with -1s.

Conventions:
* `r m` is the number of ways to write m as a sum of zero or more distinct positive squares, i.e.
  the number of finite sets S of positive integers with Sum_{k in S} k^2 = m (r 0 = 1, r 2 = 0).
  `a n` is the least m with r m = n, or -1 if there is none. This reproduces the listed terms
  2, 0, 25, 50, 65, 94, ... (offset 0).
* The literal bound `> 37163` cannot be meant. A direct computation of r (the coefficients of
  Product_{k>=1} (1 + x^(k^2)) through degree 40000) gives r(37161) = 34189857569982621, which is the
  constant in the conjecture; r(37162) = 34189849328826518, slightly smaller; and
  r(37163) = 34194598301334385. The values of r increase strictly from m = 37162 up to 40000, and
  r(m) <= 34189857569982621 for all m <= 37162. So a(34194598301334385) = 37163 at an index
  n > 34189857569982621, and the integers that occur beyond the bound start at 37163. The statement
  is therefore the evidently intended one: beyond n = 34189857569982621, the values of the sequence
  other than -1 are exactly the integers >= 37163, each occurring once and in increasing order.
* This is stated as three clauses: beyond the bound every value is -1 or at least 37163; every
  integer m >= 37163 occurs beyond the bound; and the values other than -1 beyond the bound
  increase with n.
-/

namespace OMA.S_oeis_a097563

/-- The number of ways to write m as a sum of distinct positive squares. -/
def r (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m).powerset.filter (fun S => ∑ k ∈ S, k ^ 2 = m)).card

/-- A097563: the least m with exactly n representations, or -1 if there is none. -/
noncomputable def a (n : ℕ) : ℤ := by
  classical
  exact if h : ∃ m, r m = n then (Nat.find h : ℤ) else -1

/-- The bound in the conjecture (equal to r(37161)). -/
def N₀ : ℕ := 34189857569982621

/-- Greathouse's conjecture recorded in A097563 (with the threshold read as >= 37163, see above). -/
theorem main :
    (∀ n : ℕ, N₀ < n → a n = -1 ∨ 37163 ≤ a n) ∧
    (∀ m : ℕ, 37163 ≤ m → ∃ n : ℕ, N₀ < n ∧ a n = m) ∧
    (∀ n n' : ℕ, N₀ < n → n < n' → a n ≠ -1 → a n' ≠ -1 → a n < a n') := by
  sorry

end OMA.S_oeis_a097563
