import Mathlib

/-!
The determinants of cyclically shifted prefixes of the Fibonacci word at Fibonacci and Lucas lengths. Chuan previously gave the Fibonacci-length case. For the Lucas assertion the index two fails in the source convention.

Source: https://oeis.org/A370724 (CC BY-SA 4.0).
-/

namespace OMA.S_oeis_a370724

open Filter Topology
open scoped Classical

def words : ℕ → List ℤ
  | 0 => []
  | 1 => [1]
  | 2 => [0]
  | n+3 => words (n+2) ++ words (n+1)

def luc : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n+2 => luc (n+1) + luc n

def mat (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j =>
  (words (n+3))[(i.val+j.val) % n]?.getD 0

theorem main : (∀ j : ℕ, 2 ≤ j → (mat (Nat.fib j)).det.natAbs = Nat.fib (j-2)) ∧
    (∀ j : ℕ, 3 ≤ j → (mat (luc j)).det.natAbs = luc (j-2)) := by sorry

end OMA.S_oeis_a370724
