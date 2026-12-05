import Mathlib

/-! # Commonly used metrics to compare two Young measures
https://mathoverflow.net/questions/353741

A pointwise-sup alternative to the sup-TV distance: use truncated Lévy–Prokhorov distances in the fibers. This gives uniform weak convergence, not the integrated weak-star topology. -/
namespace OMA.S_mo_353741
open MeasureTheory Set Topology Filter
abbrev Young (Ω K : Type*) [MeasurableSpace Ω] [MeasurableSpace K] [TopologicalSpace K] [OpensMeasurableSpace K] := {v : Ω → ProbabilityMeasure K // Measurable v}
noncomputable def cost {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] (p q : ProbabilityMeasure K) : ℝ := min 1 (dist (LevyProkhorov.probabilityMeasureHomeomorph p) (LevyProkhorov.probabilityMeasureHomeomorph q))
theorem main : ∀ (Ω K : Type*) [MeasurableSpace Ω] [Nonempty Ω] [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K], ∃ M : MetricSpace (Young Ω K), (∀ v w, @dist _ M.toDist v w = ⨆ x, cost (v.val x) (w.val x)) ∧ (∀ (v : ℕ → Young Ω K) w, @Tendsto _ _ v atTop (@nhds _ M.toUniformSpace.toTopologicalSpace w) → ∀ x, Tendsto (fun n => (v n).val x) atTop (𝓝 (w.val x))) := by sorry
end OMA.S_mo_353741
