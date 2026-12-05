import Mathlib

/-!
# OEIS A096136: no term is zero

Source: https://oeis.org/A096136

Credit: @max-otc

A096136(n) is the concatenation of row n of A096135, divided by n. Row n of A096135 is the permutation of T(n-1)+1..T(n) (T = triangular numbers) whose concatenation is the smallest multiple of n, or zeros if no such multiple exists. A term is therefore zero exactly when no permutation of T(n-1)+1..T(n) concatenates to a multiple of n.
The conjecture 'no term is zero' is stated as: for every n ≥ 1, some permutation of T(n-1)+1..T(n) concatenates (in decimal) to a multiple of n.
Offset is 1; the sequence itself is not defined, only the equivalent existence claim.
-/

namespace OMA.S_oeis_a096136

/-- Triangular number T(k) = k(k+1)/2. -/
def tri (k : ℕ) : ℕ := k * (k + 1) / 2

/-- Decimal concatenation of a list of natural numbers. -/
def cat (l : List ℕ) : ℕ :=
  l.foldl (fun acc m => acc * 10 ^ (Nat.digits 10 m).length + m) 0

/-- For every n ≥ 1, some permutation of the n numbers T(n-1)+1..T(n) concatenates to a multiple of n. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    ∃ l : List ℕ, l.Perm (List.range' (tri (n - 1) + 1) n) ∧ n ∣ cat l := by
  sorry

end OMA.S_oeis_a096136
