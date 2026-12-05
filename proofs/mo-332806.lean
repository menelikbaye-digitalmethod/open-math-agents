import OMAStatements.S_mo_332806
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_332806.main := by
  intro Ω m μ hμ F Path mPath record hm
  refine ⟨Measure.infinitePi μ, inferInstance, ?_⟩
  intro n
  dsimp only
  have hp := measurable_pi_apply (X := Ω) n
  have he := Measure.infinitePi_map_eval μ n
  refine ⟨⟨hp, he⟩, ?_, ?_⟩
  · rw [← Measure.map_map (hm n) hp, he]
  · refine ⟨⟨fun t => (F n t).comap (fun ω : (∀ k, Ω k) => ω n), ?_, ?_⟩, fun _ => rfl⟩
    · intro s t h
      exact MeasurableSpace.comap_mono ((F n).mono' h)
    · intro t
      exact (MeasurableSpace.comap_mono ((F n).le' t)).trans hp.comap_le
