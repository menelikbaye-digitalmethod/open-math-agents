import OMAStatements.S_mo_418429
import Mathlib
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_418429.main := by
  intro d x l μ hl hx hn
  rw [tendsto_atTop] at hn
  push Not at hn
  obtain ⟨R, hR⟩ := hn
  obtain ⟨a, ha, hb⟩ := extraction_of_frequently_atTop hR
  have hm (k : ℕ) : x (a k) ∈ Metric.closedBall 0 R := by
    simpa [Metric.mem_closedBall] using (hb k).le
  obtain ⟨z, _, b, hb', hz⟩ := (isCompact_closedBall _ _).tendsto_subseq hm
  refine ⟨a ∘ b, ha.comp hb', z, ?_, hz⟩
  have hc := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (d+1))).continuous.tendsto z).comp hz
  exact le_of_tendsto_of_tendsto' hc (hl.comp (ha.comp hb').tendsto_atTop) (fun k => (hx _).le)
