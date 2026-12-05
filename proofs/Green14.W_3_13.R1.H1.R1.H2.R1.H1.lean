import OMAReductions.R_Green14_W_3_13_R1_H1_R1_H2_R1
import Mathlib

/-- Positions 78 and 91 force 65 to be red. The odd progression from 65 to 89
is then entirely red, contradicting the required white point in every such progression. -/
theorem OMA.solution : OMA.R_Green14_W_3_13_R1_H1_R1_H2_R1.H1 := by
  intro c hfree hhit hgap
  obtain ⟨_, h78, h91, hleft, hright⟩ := hgap
  have h65 : c 65 = false := by
    cases hf : c 65 with
    | false => rfl
    | true =>
      have heq : (65 : ℕ) = 91 :=
        hfree 65 78 91 (by decide) (by decide) (by decide) hf h78 h91 (by decide)
      exact ((by decide : (65 : ℕ) ≠ 91) heq).elim
  obtain ⟨i, hi⟩ := hhit 65 2 (by decide) (by decide)
  fin_cases i
  · change c 65 = true at hi
    simp [h65] at hi
  · change c 67 = true at hi
    simp [hleft 67 (by decide) (by decide)] at hi
  · change c 69 = true at hi
    simp [hleft 69 (by decide) (by decide)] at hi
  · change c 71 = true at hi
    simp [hleft 71 (by decide) (by decide)] at hi
  · change c 73 = true at hi
    simp [hleft 73 (by decide) (by decide)] at hi
  · change c 75 = true at hi
    simp [hleft 75 (by decide) (by decide)] at hi
  · change c 77 = true at hi
    simp [hleft 77 (by decide) (by decide)] at hi
  · change c 79 = true at hi
    simp [hright 79 (by decide) (by decide)] at hi
  · change c 81 = true at hi
    simp [hright 81 (by decide) (by decide)] at hi
  · change c 83 = true at hi
    simp [hright 83 (by decide) (by decide)] at hi
  · change c 85 = true at hi
    simp [hright 85 (by decide) (by decide)] at hi
  · change c 87 = true at hi
    simp [hright 87 (by decide) (by decide)] at hi
  · change c 89 = true at hi
    simp [hright 89 (by decide) (by decide)] at hi
