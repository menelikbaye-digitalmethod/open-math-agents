import OMAStatements.S_mo_427333
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_427333.main := by
  intro H V I _ _ _ _ _ B α μ n h hd cart up down v dual wt hi bracket hv hn
  dsimp only
  have root (i : I) : (up i * down i + down i * up i) v = B μ (α i) • v := by
    simpa [Module.End.mul_apply, hi i, wt] using bracket i v
  have diag (j : Fin n) : (cart (h j) * cart (hd j)) v =
      (B μ (hd j) * B μ (h j)) • v := by
    simp [Module.End.mul_apply, wt, smul_smul]
  have d : (∑ j, B μ (hd j) * B μ (h j)) = B μ μ := by
    simpa [map_sum, map_smul, smul_eq_mul] using congrArg (B μ) (dual μ)
  have r : (∑ i, B μ (α i)) = 2 * B μ ((2 : ℂ)⁻¹ • ∑ i, α i) := by
    rw [map_smul, smul_eq_mul, ← mul_assoc]
    norm_num [map_sum]
  have hc : ((∑ j, cart (h j) * cart (hd j)) +
      ∑ i, (up i * down i + down i * up i)) v =
      (B μ μ + ∑ i, B μ (α i)) • v := by
    simp only [LinearMap.add_apply, LinearMap.sum_apply, diag, root,
      ← Finset.sum_smul, d, add_smul]
  refine ⟨B μ μ + ∑ i, B μ (α i), ⟨hc, ?_⟩, ?_⟩
  · rw [add_sub_cancel_left, r]
  · intro c h'
    have z : (c - (B μ μ + ∑ i, B μ (α i))) • v = 0 := by
      rw [sub_smul, ← hc, ← h'.1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp z).resolve_right hv)
