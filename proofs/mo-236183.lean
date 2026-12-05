import OMAStatements.S_mo_236183
import Mathlib

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_236183.main := by
  intro m hm μ hμ Y hY hsel A hA
  let P := Measure.pi (fun _ : Fin m => μ)
  have lower (B : Set ℝ) : (μ B)^m ≤ P (Y ⁻¹' B) := by
    have hs : (univ.pi (fun _ : Fin m => B)) ⊆ Y ⁻¹' B := by
      intro x hx
      obtain ⟨i, hi⟩ := hsel x
      change Y x ∈ B
      rw [hi]
      exact hx i (mem_univ i)
    have h := measure_mono (μ := P) hs
    simpa [P, Measure.pi_pi] using h
  rw [Measure.map_apply hY hA]
  refine ⟨lower A, ?_⟩
  have h := tsub_le_tsub_left (lower Aᶜ) (1 : ENNReal)
  rw [prob_compl_eq_one_sub hA] at h
  calc P (Y ⁻¹' A) = P (Y ⁻¹' Aᶜ)ᶜ := by simp
       _ = 1 - P (Y ⁻¹' Aᶜ) := prob_compl_eq_one_sub (hY hA.compl)
       _ ≤ _ := h
