import OMAStatements.S_mo_120415
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_120415.main := by
  intro m n i j x1 x2 h S L
  rintro ⟨C, hC, -, hcase⟩
  have k : x1 - x2 = Real.pi := by
    rcases hcase with ⟨⟨a, haC, ha⟩, ⟨b, hbC, hb⟩⟩ | ⟨⟨a, haC, ha⟩, ⟨b, hbC, hb⟩⟩ <;>
    obtain ⟨haL, _, _, _, _⟩ := hC haC <;> obtain ⟨hbL, _, _, _, _⟩ := hC hbC <;>
    linarith [show a.1 = Real.pi + a.2 from haL, show b.1 = Real.pi + b.2 from hbL]
  exact irrational_pi ⟨((i - j : ℤ) : ℚ) / 2 ^ m, by
    push_cast; rw [← k, show x1 = (i : ℝ) / 2 ^ m from rfl, show x2 = (j : ℝ) / 2 ^ m from rfl]; ring⟩
