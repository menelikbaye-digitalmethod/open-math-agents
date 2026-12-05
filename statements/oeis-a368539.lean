import Mathlib

/-!
# OEIS A368539: structure of matrices maximizing the element sum of A^2

Source: https://oeis.org/A368539
Credit: Sudharsan Rajendiran

A368539(n) is the maximal sum of the elements of `A^2`, where `A` is an `n x n` matrix whose
entries are a permutation of `1, 2, ..., n^2`. Hugo Pfoertner observed (Jan 2024) that the
conjecturally optimal matrices found by simulated annealing have an additional property: if the
matrix is brought, by a simultaneous rearrangement of rows and columns, into the form in which
the main diagonal is sorted in ascending order, then every row and every column is
monotonically increasing.

Formalization conventions: we state the conjecture that every optimal matrix has this property,
for every `n`. A simultaneous rearrangement is a permutation `σ` of the indices, giving the
matrix `(i, j) ↦ A (σ i) (σ j)`; since the entries are distinct, increasing means strictly
increasing. Sum of elements of `A^2` is `∑ i, ∑ j, (A * A) i j`. Checked by brute force for
`n = 2, 3` (all 4 resp. 24 optimal matrices).
-/

namespace OMA.S_oeis_a368539

/-- `A` has as entries a permutation of `1, ..., n^2`. -/
def Admissible (n : ℕ) (A : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  (∀ i j, 1 ≤ A i j ∧ A i j ≤ n ^ 2) ∧ Function.Injective (fun p : Fin n × Fin n => A p.1 p.2)

/-- The sum of the elements of `A^2`. -/
def score {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : ℕ := ∑ i, ∑ j, (A * A) i j

/-- `A` attains the maximum A368539(n) of `score` over admissible matrices. -/
def Optimal (n : ℕ) (A : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  Admissible n A ∧ ∀ B, Admissible n B → score B ≤ score A

/-- Conjecture: after simultaneously permuting rows and columns so that the diagonal increases,
an optimal matrix has strictly increasing rows and columns. -/
theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℕ) (σ : Equiv.Perm (Fin n)),
    Optimal n A → StrictMono (fun i => A (σ i) (σ i)) →
      (∀ i j k : Fin n, j < k → A (σ i) (σ j) < A (σ i) (σ k)) ∧
      (∀ i j k : Fin n, j < k → A (σ j) (σ i) < A (σ k) (σ i)) := by
  sorry

end OMA.S_oeis_a368539
