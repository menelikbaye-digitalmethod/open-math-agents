import Mathlib

namespace OMA.S_mo_277912

abbrev Idx (n r : ℕ) := Fin 3 × Fin r × Fin n

def Allowed {n r : ℕ} (row col : Idx n r) : Prop :=
  row.1 ≠ col.1 ∨ row.2.2 = col.2.2

def Matches {n r : ℕ} (i j : Idx n r) (σ : Equiv.Perm (Idx n r)) : Prop :=
  ∀ k, if σ k = j then k = i else Allowed (σ k) k

noncomputable def blockDet {n r : ℕ} (A : Matrix (Idx n r) (Idx n r) ℂ) : ℂ := by
  classical
  exact ∑ σ : Equiv.Perm (Idx n r) with ∀ k, Allowed (σ k) k,
    ((σ.sign : ℤ) : ℂ) * ∏ k, A (σ k) k

noncomputable def cofactorBound {n r : ℕ} (A : Matrix (Idx n r) (Idx n r) ℂ)
    (i j : Idx n r) : ℝ := by
  classical
  exact ∑ σ : Equiv.Perm (Idx n r) with Matches i j σ,
    ∏ k ∈ Finset.univ.erase i, ‖A (σ k) k‖

noncomputable def frobeniusNorm {n r : ℕ} (A : Matrix (Idx n r) (Idx n r) ℂ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2)

theorem main : ∀ (n r : ℕ) (A : Matrix (Idx n r) (Idx n r) ℂ),
    (∀ i j, ¬ Allowed i j → A i j = 0) → A.det ≠ 0 →
    frobeniusNorm A⁻¹ ≤ Real.sqrt
      (∑ i, ∑ j, (cofactorBound A i j / ‖blockDet A‖) ^ 2) := by
  sorry

end OMA.S_mo_277912
