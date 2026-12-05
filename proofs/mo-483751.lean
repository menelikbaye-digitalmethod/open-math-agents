import OMAStatements.S_mo_483751
import Mathlib
open MeasureTheory Set OMA.S_mo_483751

theorem OMA.solution : type_of% @OMA.S_mo_483751.main := by
  classical
  intro n M _ _ _ _ _ _ _ μ h
  let U := fun a : M => (chartAt (EuclideanQuadrant n) a).source
  obtain ⟨t, ht⟩ := isCompact_univ (X := M) |>.elim_finite_subcover U (fun a => (chartAt _ a).open_source) (fun p _ => mem_iUnion.mpr ⟨p, mem_chart_source _ p⟩)
  let K := fun i : Fin n => (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap.ker
  have hn (i : Fin n) : volume (↑(K i) : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
    apply Measure.addHaar_submodule
    intro he
    have hh : EuclideanSpace.single i (1 : ℝ) ∈ K i := by rw [he]; trivial
    change (EuclideanSpace.single i (1 : ℝ)) i = 0 at hh
    simpa using hh
  let B := fun (a : ↥t) (i : Fin n) => U a ∩ (extChartAt (Q n) (a : M)) ⁻¹' (↑(K i) : Set (EuclideanSpace ℝ (Fin n)))
  have hB : μ (⋃ a, ⋃ i, B a i) = 0 := by
    apply measure_iUnion_null
    intro a
    apply measure_iUnion_null
    intro i
    apply h
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) i).isClosed_ker).measurableSet
    · exact hn i
  have hz : μ (low (n := n) (M := M))ᶜ = 0 := by
    apply measure_mono_null _ hB
    intro p hp
    obtain ⟨a, ha⟩ := mem_iUnion.mp (ht (mem_univ p))
    obtain ⟨hat, hu⟩ := mem_iUnion.mp ha
    by_contra hx
    apply hp
    refine ⟨a, hu, ?_⟩
    intro i j hi _
    exact False.elim (hx (mem_iUnion.mpr ⟨⟨a,hat⟩, mem_iUnion.mpr ⟨i, hu, hi⟩⟩))
  refine ⟨hz, fun f => ?_⟩
  rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hz)]
