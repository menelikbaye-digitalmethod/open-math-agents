import Mathlib

/-!
# Subspace separation and M-matrices

Source: https://mathoverflow.net/questions/36655
Credit: @marcusbuffett

We use AX − XB, the sign in the question's displayed definition. A right
eigenvector of A and a left eigenvector of B give an upper bound in terms
of their eigenvalues. Entrywise increase can decrease the separation even
for nonsingular M-matrices. We use the positive-vector characterization
of nonsingular M-matrices with nonpositive off-diagonal entries.
-/

namespace OMA.S_mo_36655

open Matrix
open scoped Matrix.Norms.Frobenius

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

noncomputable def separation {n m : ℕ} (A : Mat n) (B : Mat m) : ℝ :=
  sInf {r | ∃ X : Matrix (Fin n) (Fin m) ℝ, X ≠ 0 ∧ r = ‖A * X - X * B‖ / ‖X‖}

def nonsingularM {n : ℕ} (A : Mat n) : Prop :=
  (∀ i j, i ≠ j → A i j ≤ 0) ∧
    ∃ u : Fin n → ℝ, (∀ i, 0 < u i) ∧ ∀ i, 0 < (A *ᵥ u) i

theorem main :
    (∀ (n m : ℕ) (A : Mat n) (B : Mat m) (a b : ℝ) (u : Fin n → ℝ) (v : Fin m → ℝ),
      u ≠ 0 → v ≠ 0 → A *ᵥ u = a • u → v ᵥ* B = b • v →
      separation A B ≤ |a - b|) ∧
    (∃ (n : ℕ) (A A' B : Mat n), nonsingularM A ∧ nonsingularM A' ∧ nonsingularM B ∧
      (∀ i j, A i j ≤ A' i j) ∧ separation A' B < separation A B) := by sorry

end OMA.S_mo_36655
