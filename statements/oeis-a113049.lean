import Mathlib.Data.Nat.Choose.Basic

/-!
# A113049. Indices of the residue two among the quaternary Catalan numbers

Source: https://oeis.org/A113049
Related sequence: https://oeis.org/A113048
Credit: @jiyongparkphysics

Paul Barry's conjecture uses the triangle with rows indexed from zero and
columns from zero through the row index. A113048 is the remainder of the
quaternary Catalan number modulo four. The conjecture states the implication
from remainder two to membership in this triangle.
-/

namespace OMA.S_oeis_a113049

def fuss (n : ℕ) : ℕ := (4*n).choose n / (3*n+1)

def jac : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k+2 => jac (k+1) + 2*jac k

def triangle (i j : ℕ) : ℕ :=
  if j ≤ i then jac (2*i+3) + 2*jac (2*j) else 0

theorem main : ∀ n : ℕ, fuss n % 4 = 2 →
    ∃ i j : ℕ, j ≤ i ∧ n = triangle i j := by
  sorry

end OMA.S_oeis_a113049
