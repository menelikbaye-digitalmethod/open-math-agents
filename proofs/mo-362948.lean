import OMAStatements.S_mo_362948
import Mathlib

open scoped Matrix

namespace OMA.S_mo_362948

def D : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal ![1, 1, 1, -1, -1, -1]

lemma DD : D * D = 1 := by
  unfold D
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i; fin_cases i <;> simp

def Dg : GL6 := ⟨D, D, DD, DD⟩

lemma qD (v : Fin 6 → ℝ) : q (D *ᵥ v) = - q v := by
  unfold q D
  simp [Matrix.mulVec_diagonal]
  ring

end OMA.S_mo_362948

open scoped Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362948.main) := by
  intro h
  have hm : Matrix.ProjGenLinGroup.mk OMA.S_mo_362948.Dg ∈
      Matrix.ProjGenLinGroup.mk '' OMA.S_mo_362948.preserves := by
    refine ⟨OMA.S_mo_362948.Dg, ?_, rfl⟩
    intro v
    show OMA.S_mo_362948.q (OMA.S_mo_362948.D *ᵥ v) = 0 ↔ _
    rw [OMA.S_mo_362948.qD]
    simp
  rw [h] at hm
  obtain ⟨B, hB, hBe⟩ := hm
  obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hBe
  have hv := congrArg (fun M : GL (Fin 6) ℝ => M.val) hu
  simp only [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar] at hv
  set v : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 1] with hvdef
  have h1 := hB (((u : ℝ)) • v)
  have h2 : B.val *ᵥ ((u : ℝ) • v) = OMA.S_mo_362948.D *ᵥ v := by
    have := congrArg (fun M => M *ᵥ v) hv
    change _ = (OMA.S_mo_362948.Dg).val *ᵥ v
    rw [← this, ← Matrix.mulVec_mulVec]
    congr 1
    ext i
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.mulVec, dotProduct]
  rw [h2, OMA.S_mo_362948.qD] at h1
  have : OMA.S_mo_362948.q ((u : ℝ) • v) = (u : ℝ)^2 := by
    simp [OMA.S_mo_362948.q, hvdef]; ring
  rw [this] at h1
  have h3 : OMA.S_mo_362948.q v = 1 := by simp [OMA.S_mo_362948.q, hvdef]
  rw [h3] at h1
  nlinarith [sq_nonneg (u : ℝ)]
