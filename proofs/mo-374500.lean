import OMAStatements.S_mo_374500
import Mathlib

open OMA.S_mo_374500

theorem OMA.solution : type_of% @OMA.S_mo_374500.main := by
  refine ⟨isClosed_Iic, isClosed_Ici, ?_⟩
  intro B D _ _ δ f g hm he
  have hz : g.comp f = 0 := by ext s; exact (he (f s)).2 ⟨s, rfl⟩
  refine ⟨hz, ?_⟩
  rw [hz]
  intro hd
  let u : H0 (L ∪ R) := ⟨LocallyConstant.const ℝ 1, by intro x hx; exact False.elim (hx (le_total x 0))⟩
  obtain ⟨⟨a,b⟩, hab⟩ := (hm u).1 (by simp [hd])
  have ha := a.property (1 : ℝ) (by norm_num [L])
  have hb := b.property (-1 : ℝ) (by norm_num [R])
  have h := congrArg (fun t : H0 (L ∪ R) => t.val 0) hab
  change a.val 0 + b.val 0 = (1 : ℤ) at h
  rw [a.val.apply_eq_of_preconnectedSpace 0 1, b.val.apply_eq_of_preconnectedSpace 0 (-1), ha, hb] at h
  norm_num at h
