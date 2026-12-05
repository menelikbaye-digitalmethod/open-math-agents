import Mathlib

/-!
# Verifying uniqueness of a non-negative solution of an underdetermined linear system

Source: https://mathoverflow.net/questions/257043
Credit: @zarnab222-dev

The source considers A in R^(m x n) and y in R^m with non-negative entries, m < n, and a known
non-negative solution x* of Ax = y, with support I = {i : x*_i != 0}, and states a deterministic test:
if the columns A_I of A indexed by I have rank less than their number, there exists for sure another
non-negative solution; otherwise, with d_i = 1 if x*_i = 0 and d_i = 0 otherwise, the original system
has unique non-negative solution if and only if the linear programming problem dx -> max subject to
Ax = y, x >= 0 outputs x* as its solution. This states both claims. Rank less than the number of
columns is stated as linear dependence of the columns indexed by I; the LP outputs x* is read as x*
being an optimal solution, that is, d.x <= d.x* for every non-negative solution x.
-/

namespace OMA.S_mo_257043

/-- The support I of x*. -/
noncomputable def supp {n : ℕ} (xs : Fin n → ℝ) : Finset (Fin n) := Finset.univ.filter (fun i => xs i ≠ 0)

/-- The objective vector d. -/
noncomputable def dvec {n : ℕ} (xs : Fin n → ℝ) : Fin n → ℝ := fun i => if xs i = 0 then 1 else 0

/-- The columns of A indexed by the support of x*. -/
def cols {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (xs : Fin n → ℝ) : supp xs → (Fin m → ℝ) :=
  fun i r => A r i

theorem main : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (xs : Fin n → ℝ),
    m < n → (∀ r i, 0 ≤ A r i) → (∀ r, 0 ≤ y r) → (∀ i, 0 ≤ xs i) → A.mulVec xs = y →
    (¬ LinearIndependent ℝ (cols A xs) →
      ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ A.mulVec x = y ∧ x ≠ xs) ∧
    (LinearIndependent ℝ (cols A xs) →
      ((∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → A.mulVec x = y → x = xs) ↔
        (∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → A.mulVec x = y → dvec xs ⬝ᵥ x ≤ dvec xs ⬝ᵥ xs))) := by
  sorry

end OMA.S_mo_257043
