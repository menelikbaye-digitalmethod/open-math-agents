import OMAStatements.S_mo_483269
import Mathlib
open OMA.S_mo_483269 MeasureTheory Set Filter

theorem OMA.solution : type_of% @OMA.S_mo_483269.main := by
  let a : C := (Real.sqrt 2 : ℝ)
  let T := fun x : C => a + x
  have hd : DenseRange (fun n : ℤ => n • a) := AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using irrational_sqrt_two)
  have he : Ergodic T volume := (ergodic_add_left_iff_denseRange_zsmul volume).mpr hd
  refine ⟨a, he.toMeasurePreserving, ?_, ?_, ?_⟩
  · intro s hs hpos hinv
    rcases eventuallyConst_set.mp (he.quasiErgodic.aeconst_set₀ hs hinv) with h|h
    · exact ae_iff.mp h
    · exact (hpos (by simpa using ae_iff.mp h)).elim
  · intro s hs h0
    exact he.toMeasurePreserving.conservative.exists_gt_measure_inter_ne_zero hs h0 0
  · have ha : a ≠ 0 := by
      intro h
      have hh := AddCircle.ergodic_add_left.mp he
      change addOrderOf a = 0 at hh
      simp [h] at hh
    obtain ⟨u,v,hu,hv,h0,ha',huv⟩ := t2_separation (Ne.symm ha)
    refine ⟨v, hv.measurableSet, hv.measure_ne_zero volume ⟨a,ha'⟩, ?_⟩
    let w := u ∩ T ⁻¹' v
    have hw : IsOpen w := hu.inter (hv.preimage (by dsimp [T]; fun_prop))
    have hw0 : (0 : C) ∈ w := ⟨h0, by simpa [T] using ha'⟩
    apply ne_of_gt
    apply lt_of_lt_of_le (pos_iff_ne_zero.mpr (hw.measure_ne_zero volume ⟨0,hw0⟩))
    apply measure_mono
    intro x hx
    exact ⟨hx.2, fun hz => Set.disjoint_left.mp huv hx.1 hz⟩
