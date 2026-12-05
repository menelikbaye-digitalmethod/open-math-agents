import Mathlib

/-!
# A248727: A046802(x,y) --> A046802(x,y+1), transform of e.g.f. for the graded number of positroids of the totally nonnegative Grassmannians G+(k,n); enumerates faces of the stellahedra.

Source: https://oeis.org/A248727
Credit: @xor2k

Formula section of A248727 (entry by Tom Copeland, Oct 12 2014; the sentence is unsigned, the
parenthetical note dates it to Nov 08 2016):
  Second diagonal is A052944. (Changed from conjecture to fact on Nov 08 2016.)

Conventions:
* `eulerian n k` is the Eulerian number A173018(n,k) (Concrete Mathematics indexing, offset 0),
  defined by the recurrence of that entry (Maple program of A. P. Heinz): T(n,0) = 1, T(n,k) = 0
  for k > n, T(n,k) = (n-k) T(n-1,k-1) + (k+1) T(n-1,k). Below it is written with n+1, k+1 in
  place of n, k; the truncated subtraction only matters for k > n, where both sides are 0.
* `a046802 n k` is A046802(n,k) by the name of that entry:
  T(n,k) = Sum_{j=k..n} binomial(n,j) E1(j,j-k), with E1 = A173018.
* `T n k` is A248727(n,k) (offset 0, 0 <= k <= n) by the name of the entry: the row
  polynomial of A046802, h_n(y) = Sum_k A046802(n,k) y^k, with y replaced by y+1;
  T(n,k) is the coefficient of y^k in h_n(y+1).
* `a052944 n` is A052944(n) = 2^n + n - 1 (its name; offset 0).
* Second diagonal: the entries T(n,n-1), n >= 1 (the main diagonal T(n,n) is all ones).
  In the DATA these are 2, 5, 10, 19, 36, ... = A052944(n) for n >= 1, so the claim is
  T(n,n-1) = A052944(n) for all n >= 1 (A052944(0) = 0 has no counterpart: row 0 has a single
  entry). (The example table of the entry numbers the rows from 1; with that numbering the same
  diagonal is T(n,n-2) = A052944(n-1); it is the same sequence of numbers.)

Numerical check: a Python copy of these definitions gives the 66 DATA terms of A173018, the 58 DATA
terms of A046802 and the 45 DATA terms of A248727 (compared with DATA: identical for all of them).
T(n,n-1) for n = 1..20: 2, 5, 10, 19, 36, 69, 134, 263, 520, 1033, 2058, 4107, 8204, 16397,
32782, 65551, 131088, 262161, 524306, 1048595, equal to A052944(1..20) of its DATA.
-/

namespace OMA.S_oeis_a248727

open Polynomial

/-- The Eulerian numbers A173018(n,k), by the recurrence of that entry. -/
def eulerian : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => (n - k) * eulerian n k + (k + 2) * eulerian n (k + 1)

/-- A046802(n,k) = Sum_{j=k..n} binomial(n,j) * E1(j,j-k). -/
def a046802 (n k : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc k n, n.choose j * eulerian j (j - k)

/-- The n-th row polynomial of A046802. -/
noncomputable def h (n : ℕ) : ℕ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (a046802 n k) * X ^ k

/-- A248727(n,k): the coefficient of y^k in h_n(y+1). -/
noncomputable def T (n k : ℕ) : ℕ :=
  ((h n).comp (X + 1)).coeff k

/-- A052944(n) = 2^n + n - 1. -/
def a052944 (n : ℕ) : ℕ := 2 ^ n + n - 1

/-- The second diagonal of A248727 is A052944. -/
theorem main : ∀ n : ℕ, 1 ≤ n → T n (n - 1) = a052944 n := by
  sorry

end OMA.S_oeis_a248727
