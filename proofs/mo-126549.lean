import OMAStatements.S_mo_126549
import Mathlib
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_126549.main := by
  intro Ω m P hp X Y fX fY hX hY hfX hfY lawX lawY β a ε hβ ha hε bounds
  rw [← lawY _ measurableSet_Icc, ← lawX _ measurableSet_Icc]
  apply measure_mono_ae
  filter_upwards [bounds] with ω h
  change (a ≤ Y ω ∧ Y ω ≤ a * (1 + ε)) → a / β ≤ X ω ∧ X ω ≤ a * (1 + ε)
  intro hy
  exact ⟨(div_le_iff₀ (by linarith : 0 < β)).2 (by simpa [mul_comm] using hy.1.trans h.2.2), h.2.1.trans hy.2⟩
