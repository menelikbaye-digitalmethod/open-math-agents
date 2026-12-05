import Mathlib

/-!
# A087599: Smallest nonzero n-digit term of A087597

Source: https://oeis.org/A087599
-- Credit: @julianibarz

Statement:
A087599(n) is the smallest nonzero n-digit term of A087597, or 0 if no such
number exists. Conjecture (from the COMMENTS): No term is zero.

Conventions:
- Offset 1: a(n) is defined for n at least 1 (a(1) = 1, a(2) = 10, a(3) = 105,
  a(4) = 2211, a(5) = 16836, ...).
- A087597 is taken as in the PARI program of the entry (isA087597): triangular
  numbers T (T = k(k+1)/2 for some natural k, so 0 counts as triangular, as in
  A000217) whose digital difference A040115(T) is also triangular.
- The digital difference of m (PARI function dd, A040115) is the number whose
  decimal digits are the absolute differences of adjacent decimal digits of m,
  read in order (leading zeros vanish); for a one-digit m it is 0.
- Number of decimal digits of m is the length of Nat.digits 10 m.
- a(n) is the infimum of the set of nonzero n-digit terms of A087597; sInf of
  the empty set is 0 in Lean, matching the or 0 clause. The conjecture is that
  a(n) is nonzero for every n at least 1.
-/

namespace OMA.S_oeis_a087599

/-- `m` is a triangular number `k * (k + 1) / 2` (A000217, includes 0). -/
def IsTriangular (m : ℕ) : Prop := ∃ k : ℕ, k * (k + 1) / 2 = m

/-- Absolute difference of two naturals. -/
def absDiff (a b : ℕ) : ℕ := if a ≤ b then b - a else a - b

/-- On a little-endian digit list, the number formed by absolute differences of
adjacent digits (also little-endian). -/
def ddList : List ℕ → ℕ
  | a :: b :: t => absDiff a b + 10 * ddList (b :: t)
  | _ => 0

/-- The digital difference A040115 of `m`. -/
def digitDiff (m : ℕ) : ℕ := ddList (Nat.digits 10 m)

/-- Membership in A087597: triangular with triangular digital difference. -/
def InA087597 (m : ℕ) : Prop := IsTriangular m ∧ IsTriangular (digitDiff m)

/-- A087599(n): smallest nonzero n-digit term of A087597, or 0 if none. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | m ≠ 0 ∧ (Nat.digits 10 m).length = n ∧ InA087597 m}

theorem main : ∀ n : ℕ, 1 ≤ n → a n ≠ 0 := by
  sorry

end OMA.S_oeis_a087599
