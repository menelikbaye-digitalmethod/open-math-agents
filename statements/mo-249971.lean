import Mathlib

/-! # About Frobenius's theorem for differential forms
https://mathoverflow.net/questions/249971

The proposed algebraic step: if the first coefficient is nonzero and
`dv = v ∧ σ` locally, is the form normalized by its first coefficient closed?
We use the coefficients in the standard coordinate coframe.
-/
namespace OMA.S_mo_249971
open scoped ContDiff

abbrev Space (n : ℕ) := Fin (n+1) → ℝ
abbrev Form (n : ℕ) := Space n → Fin (n+1) → ℝ

def basisVec {n : ℕ} (i : Fin (n+1)) : Space n := fun j => if i = j then 1 else 0

noncomputable def exterior {n : ℕ} (v : Form n) (x : Space n) (i j : Fin (n+1)) : ℝ :=
  fderiv ℝ (fun y => v y j) x (basisVec i) - fderiv ℝ (fun y => v y i) x (basisVec j)

noncomputable def normalized {n : ℕ} (v : Form n) : Form n := fun x i => v x i / v x 0

theorem main : ∀ (n : ℕ) (U : Set (Space n)) (v : Form n), IsOpen U →
    (∀ i, ContDiffOn ℝ ∞ (fun x => v x i) U) → (∀ x ∈ U, v x 0 ≠ 0) →
    (∀ x ∈ U, ∃ (V : Set (Space n)) (σ : Form n), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      (∀ i, ContDiffOn ℝ ∞ (fun y => σ y i) V) ∧
      ∀ y ∈ V, ∀ i j, exterior v y i j = v y i * σ y j - v y j * σ y i) →
    ∀ x ∈ U, ∀ i j, exterior (normalized v) x i j = 0 := by sorry

end OMA.S_mo_249971
