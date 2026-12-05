import OMAStatements.S_mo_98508
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_98508.main := by
  let H : ℤ → ℤ → Submodule ℚ ℚ := fun i j => if i ≤ j then ⊤ else ⊥
  refine ⟨H, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; simp [H]
  · intro i j k f g hf hg
    by_cases h : i ≤ j
    · by_cases t : j ≤ k
      · simp [H, h.trans t]
      · simp [H,t] at hg
        simp [hg]
    · simp [H,h] at hf
      simp [hf]
  · intro i j k l f g hf hg
    by_cases h : i ≤ j
    · by_cases t : k ≤ l
      · simp [H, add_le_add h t]
      · simp [H,t] at hg
        simp [hg]
    · simp [H,h] at hf
      simp [hf]
  · refine ⟨1, 0, 1, ?_⟩
    norm_num [H]
  · intro R hR hA
    letI := hR
    letI := hA
    intro a h0 _ hn i
    apply Units.ext
    rcases le_total i 0 with h|h
    · have e := hn i 0 1 (by simp [H,h])
      simpa [h0] using e
    · have e := hn 0 i 1 (by simp [H,h])
      simpa [h0] using e.symm
