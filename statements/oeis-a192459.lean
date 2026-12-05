import Mathlib

/-!
The determinant transform of triangular numbers proposed by Ratajczak. The pair stores the constant and linear coefficients of the polynomial modulo x²-x-2. The matrix indices in the source begin at one.

Source: https://oeis.org/A192459 (CC BY-SA 4.0).
-/

namespace OMA.S_oeis_a192459

open Filter Topology
open scoped Classical

def remainderPair : ℕ → ℤ × ℤ
  | 0 => (0,1)
  | n+1 =>
    let (a,b) := remainderPair n
    (2*(n+1:ℕ)*a+2*b, a+(2*(n+1:ℕ)+1)*b)

def triangular (s : ℕ) : ℤ := ↑(s*(s+1)/2)

def mat (m : ℕ) : Matrix (Fin m) (Fin m) ℤ := fun i j =>
  triangular (if i.val > j.val then 2*j.val+2 else i.val+j.val+1)

theorem main : ∀ n : ℕ, (remainderPair n).2 = |(mat (n+1)).det| := by sorry

end OMA.S_oeis_a192459
