import Mathlib

/-!
# OEIS A352801: maximum number of 1s in symmetric rectangle-free 01-matrices

Source: https://oeis.org/A352801

Credit: @max-otc

Claim: for n ≥ 1, the maximum number of 1s in a symmetric n X n 01-matrix with no 2 X 2 all-1 submatrix equals the maximum over all n X n 01-matrices with no such submatrix (A072567(n)).
Conventions: a matrix is a Finset of positions (i, j) holding a 1. A 2 X 2 all-1 submatrix is any two distinct rows and two distinct columns (not necessarily adjacent), diagonal entries included. The claim is stated for n ≥ 1, the offset of A072567.
Not stated here: the formula a(n) = A350189(n, A072567(n)), a restatement that depends on the triangle A350189.
-/

namespace OMA.S_oeis_a352801

/-- The 1-positions S contain no 2 X 2 all-1 submatrix. -/
def RectFree {n : ℕ} (S : Finset (Fin n × Fin n)) : Prop :=
  ∀ i i' j j' : Fin n, i ≠ i' → j ≠ j' →
    ¬ ((i, j) ∈ S ∧ (i, j') ∈ S ∧ (i', j) ∈ S ∧ (i', j') ∈ S)

/-- The 1-positions S form a symmetric matrix. -/
def Symm {n : ℕ} (S : Finset (Fin n × Fin n)) : Prop :=
  ∀ i j : Fin n, (i, j) ∈ S ↔ (j, i) ∈ S

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ,
    IsGreatest {k : ℕ | ∃ S : Finset (Fin n × Fin n), Symm S ∧ RectFree S ∧ S.card = k} m ↔
    IsGreatest {k : ℕ | ∃ S : Finset (Fin n × Fin n), RectFree S ∧ S.card = k} m := by
  sorry

end OMA.S_oeis_a352801
