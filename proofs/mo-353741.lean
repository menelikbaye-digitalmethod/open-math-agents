import OMAStatements.S_mo_353741
import Mathlib
open MeasureTheory Set Topology Filter OMA.S_mo_353741

theorem OMA.solution : type_of% @OMA.S_mo_353741.main := by
  intro Ω K _ _ _ _ _ _
  classical
  let D (v w : Young Ω K) := ⨆ x, cost (v.val x) (w.val x)
  have hb (v w : Young Ω K) : BddAbove (range (fun x => cost (v.val x) (w.val x))) := ⟨1, by rintro _ ⟨x,rfl⟩; exact min_le_left ..⟩
  have hle (v w : Young Ω K) (x : Ω) : cost (v.val x) (w.val x) ≤ D v w := le_ciSup (hb v w) x
  have ht (a b c : ProbabilityMeasure K) : cost a c ≤ cost a b + cost b c := by
    unfold cost
    have h := dist_triangle (LevyProkhorov.probabilityMeasureHomeomorph a) (LevyProkhorov.probabilityMeasureHomeomorph b) (LevyProkhorov.probabilityMeasureHomeomorph c)
    grind [dist_nonneg]
  let M : MetricSpace (Young Ω K) := { dist := D
                                       dist_self := by intro v; simp [D,cost]
                                       dist_comm := by intro v w; simp only [D,cost,dist_comm]
                                       dist_triangle := by intro v w u; apply ciSup_le; intro x; exact (ht _ (w.val x) _).trans (add_le_add (hle v w x) (hle w u x))
                                       eq_of_dist_eq_zero := by intro v w h; apply Subtype.ext; funext x; have hh := hle v w x; rw [h] at hh; apply LevyProkhorov.probabilityMeasureHomeomorph.injective; apply dist_le_zero.mp; unfold cost at hh; grind }
  refine ⟨M, fun _ _ => rfl, ?_⟩
  intro v w h x
  apply LevyProkhorov.probabilityMeasureHomeomorph.isInducing.tendsto_nhds_iff.mpr
  letI := M
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h (min 1 ε) (lt_min zero_lt_one hε)] with n hn
  have hh := (hle (v n) w x).trans_lt hn
  unfold cost at hh
  change dist _ _ < ε
  grind
