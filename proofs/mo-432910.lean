import OMAStatements.S_mo_432910
import Mathlib
open OMA.S_mo_432910

theorem OMA.solution : type_of% @OMA.S_mo_432910.main := by
  constructor
  · intro p L g hL hg h
    have h0 : (0:ℝ) ∈ Set.Icc 0 L := ⟨le_rfl,hL.le⟩
    have he : L ∈ Set.Icc 0 L := ⟨hL.le,le_rfl⟩
    have sign : ∀ t ∈ Set.Icc 0 L, g t - p = t ∨ g t - p = -t := by
      intro t ht
      apply abs_eq_abs.mp
      simpa [Real.dist_eq,hg] using h t ht 0 h0
    rcases sign L he with hp|hm
    · refine ⟨right, ?_⟩
      intro t ht
      have hh := h L he t ht
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.2)] at hh
      change g t = p + t * 1
      linarith [le_abs_self (g L - g t), le_abs_self (g t - p), show |g t - p| = t by rcases sign t ht with h|h <;> simp [h,abs_of_nonneg ht.1]]
    · refine ⟨left, ?_⟩
      intro t ht
      have hh := h t ht L he
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)] at hh
      change g t = p + t * (-1)
      have hs := sign t ht
      rcases hs with hs|hs <;> linarith [le_abs_self (g t - g L),ht.1]
  · have hd : angle left right = Real.pi := by simp [angle,left,right]
    refine ⟨hd, ?_⟩
    rintro ⟨c,c0,c1,hc⟩
    have hz : angle left (c 0) = 0 := by simp [c0,angle,left]
    have ho : angle left (c 1) = Real.pi := by rw [c1,hd]
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) (hc left) (show Real.pi/2 ∈ Set.Icc (angle left (c 0)) (angle left (c 1)) by rw [hz,ho]; constructor <;> linarith [Real.pi_pos])
    have hs := (c t).property
    have hv : |(c t).val| = |(1:ℝ)| := by simpa using hs
    rcases abs_eq_abs.mp hv with hh|hh <;> change Real.arccos ((-1) * (c t).val) = Real.pi / 2 at ht <;> simp [hh] at ht <;> linarith [Real.pi_pos]
