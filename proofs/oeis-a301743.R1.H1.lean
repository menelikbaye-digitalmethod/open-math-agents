import OMAReductions.R_oeis_a301743_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a301743_R1.H1 := by
  obtain ⟨f, _, _, hf⟩ :=
    OMA.R_oeis_a301743_R1.exists_strictMono_valid_from_digit 1 (by decide) (by decide)
  exact ⟨f, hf⟩
