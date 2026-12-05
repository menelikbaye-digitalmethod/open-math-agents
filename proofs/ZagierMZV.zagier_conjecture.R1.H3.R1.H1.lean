import OMAReductions.R_ZagierMZV_zagier_conjecture_R1_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_ZagierMZV_zagier_conjecture_R1_H3_R1.H1 := by
  unfold OMA.R_ZagierMZV_zagier_conjecture_R1_H3_R1.H1
  have h_set : ZagierMZV.mzvSetOfWeight 2 = {ZagierMZV.multiZeta [2]} := by
    ext x
    simp only [ZagierMZV.mzvSetOfWeight, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, ⟨hadm, hw⟩, rfl⟩
      have hs : s = [2] := by
        cases s with
        | nil => simp [ZagierMZV.weight] at hw
        | cons a rest =>
          obtain ⟨h1, h2⟩ := hadm
          simp only [ZagierMZV.weight, List.sum_cons] at hw
          cases rest with
          | nil =>
            simp only [List.sum_nil, add_zero] at hw
            rw [hw]
          | cons b r =>
            have hb := h2 b (by simp)
            simp only [List.sum_cons] at hw
            omega
      rw [hs]
    · rintro rfl
      exact ⟨[2], ⟨⟨by norm_num, by simp⟩, by simp [ZagierMZV.weight]⟩, rfl⟩
  have hne : ZagierMZV.multiZeta [2] ≠ 0 := by
    have hsum : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
      have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
      simpa using h
    have hpos : 0 < ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 :=
      hsum.tsum_pos (fun n => by positivity) 0 (by positivity)
    have heq : ZagierMZV.multiZeta [2] = ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 := by
      simp [ZagierMZV.multiZeta, ZagierMZV.multiZeta.aux]
    rw [heq]
    exact hpos.ne'
  rw [ZagierMZV.mzvSpanOfWeight, h_set, finrank_span_singleton hne]
  rfl
