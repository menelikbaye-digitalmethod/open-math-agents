import OMAStatements.S_mo_230128
import Mathlib
open MeasureTheory
open OMA.S_mo_230128

theorem OMA.solution : type_of% @OMA.S_mo_230128.main := by
  intro Ω m P hP U hU hpos hnull W
  have ht (t : ℝ) : ∀ᵐ ω ∂P, spike U t ω = 0 := by
    have hn : ∀ᵐ ω ∂P, U ω ≠ t := by
      apply ae_iff.mpr
      have heq : {a : Ω | U a = t} = U ⁻¹' ({t} : Set ℝ) := by
        ext a
        simp [Set.mem_preimage]
      simpa only [not_not, heq] using hnull t
    filter_upwards [hn] with ω hω
    simp [spike, hω]
  refine ⟨?_, ?_, ht, ht 0, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_eq_fun (hU.comp measurable_snd) measurable_fst)
      measurable_const measurable_const
  · intro k ts
    apply Measure.map_congr
    have h : ∀ᵐ ω ∂P, ∀ i : Fin k, spike U (ts i) ω = 0 := by
      exact (ae_all_iff).mpr (fun i => ht (ts i))
    filter_upwards [h] with ω hω
    funext i
    simp [hω i]
  · intro t ω
    exact tendsto_const_nhds
  · intro h
    have hf : ∀ᵐ ω ∂P, False := by
      filter_upwards [h, hpos] with ω hω hp
      have hz := hω (U ω) (le_of_lt hp)
      simp [spike] at hz
    exact hf.exists.elim (fun _ h => h)
