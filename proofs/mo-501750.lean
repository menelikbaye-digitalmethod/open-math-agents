import OMAStatements.S_mo_501750
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_501750.main := by
  classical
  intro ι hι a ha X hX
  let α : ℕ → ℂ := fun n => if n = 1 then 1 else 0
  have he (i : ι) : (∑ n ∈ Finset.Icc 1 X, α n * a i n) = 1 := by
    rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl, hX⟩)]
    · simp [α, ha]
    · intro n _ hn
      simp [α, hn]
  refine ⟨α, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    simp [α, hn]
  · rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl, hX⟩)]
    · simp [α]
    · intro n _ hn
      simp [α, hn]
  · simp only [he]
    simp [summable_const_iff]
  · simp only [he]
    simp [summable_const_iff]
  · intro M
    obtain ⟨k, hk⟩ := exists_nat_gt (max M 1)
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq ι k
    have hM : M < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
    have h1 : 1 ≤ (k : ℝ) := le_trans (le_max_right _ _) hk.le
    refine ⟨s, ?_, ?_⟩
    · simpa [he, hs] using hM
    · simp [he, hs, pow_two]
      nlinarith
