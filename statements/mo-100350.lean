import Mathlib

/-!
# Gaussian elimination for a rectangular linear system

Source: https://mathoverflow.net/questions/100350

A rectangular system can be solved by pivoting in the first nonzero column
of the current first row, eliminating that variable from the remaining
equations, and back-substituting. Zero rows are either removed or certify an
inconsistency. The solver returns a solution precisely for consistent systems.
At each pivot the updated coefficient table is materialized.
-/

namespace OMA.S_mo_100350

open scoped BigOperators

def dot {K : Type*} [Field K] {n : ℕ} (a x : Fin n → K) : K :=
  ∑ j, a j * x j

def lowerRows {K : Type*} [Field K] {m n : ℕ}
    (A : Fin (m + 1) → Fin n → K) (j : Fin n) : Fin m → Fin n → K :=
  fun i k => A i.succ k - (A i.succ j / A 0 j) * A 0 k

def lowerRhs {K : Type*} [Field K] {m n : ℕ}
    (A : Fin (m + 1) → Fin n → K) (b : Fin (m + 1) → K) (j : Fin n) : Fin m → K :=
  fun i => b i.succ - (A i.succ j / A 0 j) * b 0

def solve {K : Type*} [Field K] [DecidableEq K] (n : ℕ) :
    (m : ℕ) → (Fin m → Fin n → K) → (Fin m → K) → Option (Fin n → K)
  | 0, _, _ => some (fun _ => 0)
  | m + 1, A, b =>
    match (List.finRange n).find? (fun j => decide (A 0 j ≠ 0)) with
    | none =>
      if b 0 = 0 then solve n m (fun i => A i.succ) (fun i => b i.succ) else none
    | some j =>
      let rows := Vector.ofFn (fun i => Vector.ofFn (lowerRows A j i))
      let rhs := Vector.ofFn (lowerRhs A b j)
      (solve n m (fun i k => (rows.get i).get k) rhs.get).map fun x =>
        let value := x j + (b 0 - dot (A 0) x) / A 0 j
        (Vector.ofFn (Function.update x j value)).get

theorem main : ∀ {K : Type*} [Field K] [DecidableEq K] (m n : ℕ)
    (A : Fin m → Fin n → K) (b : Fin m → K),
    match solve n m A b with
    | none => ¬ ∃ x, ∀ i, dot (A i) x = b i
    | some x => ∀ i, dot (A i) x = b i := by
  sorry

end OMA.S_mo_100350
