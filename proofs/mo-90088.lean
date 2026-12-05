import OMAStatements.S_mo_90088
import Mathlib
open OMA.S_mo_90088 WeierstrassCurve
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private theorem ell (a : ℚ_[7]) (h : a ≠ 0) : (model a).IsElliptic := by
  constructor
  simp [model, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, h]
private theorem jj (a : ℚ_[7]) (h : a ≠ 0) [(model a).IsElliptic] : (model a).j = 1728 := by
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val]
  change (model a).Δ⁻¹ * (model a).c₄ ^ 3 = _
  simp [model, WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;> field_simp <;> ring
theorem OMA.solution : type_of% @OMA.S_mo_90088.main := by
  refine ⟨-1,1,by decide,by decide,by decide,by decide,ell _ (by norm_num),ell _ (by norm_num),@jj _ (by norm_num) (ell _ (by norm_num)),@jj _ (by norm_num) (ell _ (by norm_num)),by decide,by decide⟩
