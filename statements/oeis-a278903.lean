import Mathlib

/-!
# A278903: Second series of Hankel determinants based on Bell numbers of argument k^2, Bell(k^2).

Source: Karol A. Penson, https://oeis.org/A278903 (OEIS Foundation, CC BY-SA 4.0).
Credit: @ceejcake

Comment in the entry: If we regard Bell(k^2) as the k-th Stieltjes moment for k>=0, then the
solution of the Stieltjes moment problem is given in the P. Blasiak et al. reference, see below.
We conjecture that a(n)>0 for n>=0. The positivity of these Hankel determinants a(n), n>=0 is one
of the conditions for the existence of a positive solution. Apparently this solution is not
unique.

Reading:
* The entry's programs take the n by n matrix with entry Bell((i+j-1)^2) in row i and column j,
  for i, j = 1, ..., n, and a(n) is its determinant, with offset 0 (the empty determinant
  a(0) = 1). Data: 1, 1, 20922, 96938760190744854628604, ...
* Here rows and columns are counted from 0, so the entry in row i and column j is the Bell number
  with index (i+j+1)^2 (`Nat.bell`, A000110).
* The conjecture is that every such determinant is positive.
-/

namespace OMA.S_oeis_a278903

/-- The n by n Hankel matrix with entries Bell((i+j+1)^2), rows and columns counted from 0. -/
def hankel (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (Nat.bell ((i.val + j.val + 1) ^ 2) : ℤ)

/-- All the Hankel determinants of the second series are positive. -/
theorem main : ∀ n : ℕ, 0 < (hankel n).det := by
  sorry

end OMA.S_oeis_a278903
