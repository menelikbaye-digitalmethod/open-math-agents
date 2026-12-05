import Mathlib

open scoped BigOperators
open Matrix

namespace OMA.S_mo_455584

abbrev Mat (K : Type*) (n m : ℕ) := Matrix (Fin n) (Fin m) K

def unitLower {K : Type*} [Zero K] [One K] {n : ℕ} (L : Mat K n n) : Prop :=
  (∀ i, L i i = 1) ∧ ∀ i j, i < j → L i j = 0

def upper {K : Type*} [Zero K] {n : ℕ} (U : Mat K n n) : Prop :=
  ∀ i j, j < i → U i j = 0

def tail {K : Type*} {n : ℕ} (M : Mat K (n + 1) (n + 1)) : Mat K n n :=
  Matrix.of fun i j => M i.succ j.succ

def lowerExtend {K : Type*} [Zero K] [One K] {n : ℕ}
    (col : Fin n → K) (L : Mat K n n) : Mat K (n + 1) (n + 1) :=
  Matrix.of (Fin.cases (Fin.cases 1 fun _ => 0) fun i => Fin.cases (col i) (L i))

def upperExtend {K : Type*} [Zero K] {n : ℕ}
    (row : Fin (n + 1) → K) (U : Mat K n n) : Mat K (n + 1) (n + 1) :=
  Matrix.of (Fin.cases row fun i => Fin.cases 0 (U i))

def pivotRow {K : Type*} [Field K] {n k : ℕ} (U : Mat K (n + 1) (n + 1))
    (P : Mat K (n + 1) k) (Q : Mat K k (n + 1)) : Fin (n + 1) → K :=
  fun j => U 0 j + ∑ a, P 0 a * Q a j

def tailP {K : Type*} [Field K] {n k : ℕ} (L : Mat K (n + 1) (n + 1))
    (P : Mat K (n + 1) k) : Mat K n k :=
  Matrix.of fun i a => P i.succ a - L i.succ 0 * P 0 a

def tailQ {K : Type*} [Field K] {n k : ℕ} (row : Fin (n + 1) → K)
    (Q : Mat K k (n + 1)) : Mat K k n :=
  Matrix.of fun a j => Q a j.succ - Q a 0 * (row j.succ / row 0)

def lowerCol {K : Type*} [Field K] {n k : ℕ} (L : Mat K (n + 1) (n + 1))
    (P' : Mat K n k) (Q : Mat K k (n + 1)) (d : K) : Fin n → K :=
  fun i => L i.succ 0 + (∑ a, P' i a * Q a 0) / d

/-- Each iteration stores the new row, new column, and the two updated low-rank factors. -/
def update {K : Type*} [Field K] [DecidableEq K] (k : ℕ) :
    (n : ℕ) → Mat K n n → Mat K n n → Mat K n k → Mat K k n →
      Option (Mat K n n × Mat K n n)
  | 0, _, _, _, _ => some (0, 0)
  | n + 1, L, U, P, Q =>
    let row := pivotRow U P Q
    if row 0 = 0 then none
    else
      let P' := tailP L P
      let Q' := tailQ row Q
      let col := lowerCol L P' Q (row 0)
      (update k n (tail L) (tail U) P' Q').map
        (fun pair => (lowerExtend col pair.1, upperExtend row pair.2))

/-- The arithmetic bound counts the dot products, quotient, and entrywise updates at each stage. -/
def arithmetic (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => arithmetic k n + (2 * k + 1) * (n + 1) + (6 * k + 3) * n

def valid {K : Type*} [Field K] {n : ℕ} (A : Mat K n n)
    (pair : Mat K n n × Mat K n n) : Prop :=
  unitLower pair.1 ∧ upper pair.2 ∧ (∀ i, pair.2 i i ≠ 0) ∧ pair.1 * pair.2 = A

/-- A low-rank update takes quadratic work for fixed rank whenever the updated matrix
has a nonsingular unpivoted LU factorization. The pivot requirement is necessary. -/
theorem main :
    (∀ (K : Type) [Field K] [DecidableEq K] (n k : ℕ)
      (L U : Mat K n n) (P : Mat K n k) (Q : Mat K k n),
      unitLower L → upper U →
      (∀ pair, update k n L U P Q = some pair → valid (L * U + P * Q) pair) ∧
      ((∃ pair, valid (L * U + P * Q) pair) ↔
        (∃ pair, update k n L U P Q = some pair))) ∧
    (∀ n k, arithmetic k n ≤ (8 * k + 4) * n ^ 2) ∧
    (∃ (L U : Mat ℚ 2 2) (P : Mat ℚ 2 1) (Q : Mat ℚ 1 2),
      unitLower L ∧ upper U ∧ (∀ i, U i i ≠ 0) ∧ IsUnit (L * U + P * Q) ∧
      ¬ ∃ (L' U' : Mat ℚ 2 2), unitLower L' ∧ upper U' ∧ L' * U' = L * U + P * Q) := by
  sorry

end OMA.S_mo_455584
