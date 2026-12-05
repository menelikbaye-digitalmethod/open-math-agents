import OMAStatements.S_mo_251720
import Mathlib
open Set MeasureTheory
open scoped Pointwise ENNReal
theorem OMA.solution : type_of% @OMA.S_mo_251720.main := by
  intro A B hA hB _ _ u v
  let S := {x : ℝ | (x,u) ∈ A}
  let T := {y : ℝ | (v,y) ∈ B}
  change volume S * volume T ≤ _
  have h : (fun p : ℝ × ℝ => p + (-v,-u)) ⁻¹' (S ×ˢ T) ⊆ A + B := by
    intro p hp
    obtain ⟨x,y⟩ := p
    change (x + -v,u) ∈ A ∧ (v,y + -u) ∈ B at hp
    refine ⟨(x + -v,u), hp.1, (v,y + -u), hp.2, ?_⟩
    ext <;> simp <;> ring
  have hm := measure_mono (μ := volume) h
  rw [measure_preimage_add_right, MeasureTheory.Measure.volume_eq_prod, Measure.prod_prod] at hm
  exact hm
