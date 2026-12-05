import Mathlib

/-!
# Saturation of the inverse-trace bound in a circulant SDP

Source: https://mathoverflow.net/questions/499217

The post conjectures in Edit 1 that at every optimum for its two-matrix
semidefinite program, the sum of the reciprocals of the eigenvalues of the
circulant matrix is the matrix size.

## Formalization notes

The positive dimension is indexed by its predecessor. A circulant entry uses
the first row at the cyclic difference of its column and row indices. A
skew-circulant entry picks up a minus sign when the column precedes the row.
The constraint on the circulant matrix is written in the equivalent form
derived in the post: positive definiteness and an inverse trace at most the
dimension. Trace of the inverse is the sum of reciprocal eigenvalues.
The other Loewner inequality and the mean-entry-sum objective retain their
original matrix form. The optimality predicate compares against all feasible
pairs, and the conclusion is the saturation asserted in Edit 1.
-/

namespace OMA.S_mo_499217

open scoped BigOperators

def Circulant {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop :=
  ∃ row : Fin (n + 1) → ℝ, ∀ i j, B i j = row (j - i)

def SkewCirculant {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop :=
  ∃ row : Fin (n + 1) → ℝ, ∀ i j,
    A i j = if i ≤ j then row (j - i) else -row (j - i)

def Feasible {n : ℕ} (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop :=
  SkewCirculant A ∧ Circulant B ∧ (A - B).PosSemidef ∧
    B.PosDef ∧ (B⁻¹).trace ≤ (n + 1 : ℕ)

noncomputable def objective {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : ℝ :=
  (∑ i, ∑ j, A i j) / (n + 1 : ℕ)

theorem main :
    ∀ {n : ℕ} (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
      Feasible A B →
      (∀ A' B' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, Feasible A' B' → objective A ≤ objective A') →
      (B⁻¹).trace = (n + 1 : ℕ) := by
  sorry

end OMA.S_mo_499217
