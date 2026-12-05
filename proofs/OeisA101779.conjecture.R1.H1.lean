import OMAReductions.R_OeisA101779_conjecture_R1

-- Ak n k は n について単調なので、n = 6 の witness 154769 が n ≤ 6 のすべてで使える。
theorem OMA.solution : OMA.R_OeisA101779_conjecture_R1.H1 := by
  intro n _ _
  exact ⟨154769, fun i _ _ => by interval_cases n <;> interval_cases i <;> norm_num⟩
