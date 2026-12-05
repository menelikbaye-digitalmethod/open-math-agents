import Mathlib

/-!
# A387098: Triangle read by rows: T(n,k) is the number of ways to place k non-attacking kings in each row and column of an n X n board, 0 <= k <= floor(n/4) + [n=1].

Status: open conjecture (Hamidreza Maleki Tirabadi, Oct 16 2025).

Source: https://oeis.org/A387098

A placement on the n X n board is a map K : Fin n → Fin n → Bool (K i j = true when the cell in row i and
column j holds a king). Two kings attack each other when their cells are distinct and adjacent horizontally,
vertically or diagonally, i.e. both their row indices and their column indices differ by at most 1. T(n, k) counts
the placements with no two attacking kings and exactly k kings in each row and in each column; it is defined here
for all n, k (the triangle lists 0 ≤ k ≤ floor(n/4) + [n=1], rows n ≥ 1).
Conjecture (in the entry): T(n,k) = 0 for n < 4k, except for T(1,1) = 1. The rows of the triangle start at n = 1,
so n ≥ 1 (for n = 0 the empty placement is counted for every k).
-/

namespace OMA.S_oeis_a387098

/-- No two kings attack each other. -/
def NonAttacking {n : ℕ} (K : Fin n → Fin n → Bool) : Prop :=
  ∀ i j i' j' : Fin n, K i j = true → K i' j' = true → (i, j) ≠ (i', j') →
    ¬ ((i : ℕ) ≤ i' + 1 ∧ (i' : ℕ) ≤ i + 1 ∧ (j : ℕ) ≤ j' + 1 ∧ (j' : ℕ) ≤ j + 1)

/-- A placement of non-attacking kings with exactly k kings in each row and in each column. -/
def Valid (n k : ℕ) (K : Fin n → Fin n → Bool) : Prop :=
  NonAttacking K ∧ (∀ i : Fin n, (Finset.univ.filter (fun j => K i j = true)).card = k) ∧
    (∀ j : Fin n, (Finset.univ.filter (fun i => K i j = true)).card = k)

instance (n k : ℕ) : DecidablePred (Valid n k) := fun K => by
  unfold Valid NonAttacking; infer_instance

/-- T(n, k): the number of such placements. -/
def T (n k : ℕ) : ℕ := (Finset.univ.filter (fun K : Fin n → Fin n → Bool => Valid n k K)).card

theorem main : T 1 1 = 1 ∧ ∀ n k : ℕ, 1 ≤ n → n < 4 * k → (n, k) ≠ (1, 1) → T n k = 0 := by
  sorry

end OMA.S_oeis_a387098
