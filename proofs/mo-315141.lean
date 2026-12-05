import OMAStatements.S_mo_315141
import Mathlib

open OMA.S_mo_315141

theorem OMA.solution : type_of% @OMA.S_mo_315141.main := by
  have hn : ∀ t y : ℕ, ‖e t y‖ = if y = t then 1 else 0 := by
    intro t y; unfold e; by_cases h : t = y <;> simp [h, eq_comm]
  have hr : ∀ q : ℝ, 1 ≤ q → ∀ t y : ℕ, Real.rpow ‖e t y‖ q = if y = t then 1 else 0 := by
    intro q hq t y
    rw [hn]
    split_ifs
    · exact Real.one_rpow q
    · exact Real.zero_rpow (by linarith)
  have hns : ¬ Summable (fun _ : ℕ => (1 : ℝ)) := by
    rw [summable_const_iff]; norm_num
  have hsup : ∀ t : ℕ, sSup (Set.range (fun y : ℕ => ‖e t y‖)) = 1 := by
    intro t
    apply le_antisymm
    · apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨y, rfl⟩
      simp only [hn]; split_ifs <;> norm_num
    · apply le_csSup
      · refine ⟨1, ?_⟩
        rintro _ ⟨y, rfl⟩
        simp only [hn]; split_ifs <;> norm_num
      · exact ⟨t, by simp only [hn]; simp⟩
  refine ⟨⟨1, fun t => ?_⟩, ⟨1, fun y => ?_⟩, fun p q hp hq => ?_, fun p hp => ?_⟩
  · simp only [hn, tsum_ite_eq, le_refl]
  · have : ∀ t, ‖e t y‖ = if t = y then 1 else 0 := by
      intro t; rw [hn]; by_cases h : y = t <;> simp [h, eq_comm]
    simp only [this, tsum_ite_eq, le_refl]
  · intro hs
    apply hns
    unfold MemLpLqFinite at hs
    simp only [hr q hq, tsum_ite_eq] at hs
    simpa [Real.one_rpow] using hs
  · intro hs
    apply hns
    unfold MemLpLInf at hs
    simp only [hsup] at hs
    simpa [Real.one_rpow] using hs
