import Mathlib

/-!
# A096135: Smallest multiple of n from concatenating a permutation of row n

Source: https://oeis.org/A096135
-- Credit: @julianibarz

Statement:
Triangle read by rows which contains in row n that permutation of the n numbers
T(n-1)+1..T(n) which yields a smallest multiple of n after concatenation.
T(n) are the triangular numbers. If no such multiple exists, the row contains zeros.
Conjecture: No term is zero.

Conventions:
- Offset 1: a(1) is the single entry of row 1; row n (n at least 1) holds
  a(T(n-1)+1), ..., a(T(n)), with T(n) = n(n+1)/2.
- Row n is built from the numbers T(n-1)+1, ..., T(n) (the list rowNums n).
  The concatenation of a list of positive integers is the number whose decimal
  digits are the digits of the entries written one after another (concatNum).
- Among all orderings (List.permutations') of rowNums n whose concatenation is
  divisible by n, row n is one with the smallest concatenation (List.argmin);
  if there is none, row n is n zeros. Ties (two orderings with the same digit
  string) do not affect the conjecture, since every entry of such a row is a
  positive integer.
- a(k) is the k-th entry (1-based) of the rows 1, 2, 3, ... read in order.
- The conjecture says a(k) is nonzero for every k at least 1; equivalently, for
  every n at least 1 some ordering of T(n-1)+1..T(n) concatenates to a multiple of n.
-/

namespace OMA.S_oeis_a096135

/-- The triangular number T(n) = n(n+1)/2. -/
def tri (n : ℕ) : ℕ := n * (n + 1) / 2

/-- The n numbers T(n-1)+1, ..., T(n). -/
def rowNums (n : ℕ) : List ℕ := List.range' (tri (n - 1) + 1) n

/-- Decimal concatenation of a list of numbers. -/
def concatNum (l : List ℕ) : ℕ :=
  l.foldl (fun acc x => acc * 10 ^ (Nat.digits 10 x).length + x) 0

/-- Orderings of row n whose concatenation is a multiple of n. -/
def candidates (n : ℕ) : List (List ℕ) :=
  (rowNums n).permutations'.filter (fun l => decide (n ∣ concatNum l))

/-- Row n of the triangle: the ordering with the smallest concatenation that is a
multiple of n, or n zeros if there is no such ordering. -/
def row (n : ℕ) : List ℕ :=
  match (candidates n).argmin concatNum with
  | some l => l
  | none => List.replicate n 0

/-- a(k), k at least 1: the k-th entry of the triangle read by rows. -/
def a (k : ℕ) : ℕ := ((List.range (k + 1)).flatMap row).getD (k - 1) 0

theorem main : ∀ k : ℕ, 1 ≤ k → a k ≠ 0 := by
  sorry

end OMA.S_oeis_a096135
