import OMAReductions.R_mo_33841_R1
import Mathlib

open Set Metric

theorem OMA.solution : OMA.R_mo_33841_R1.H2 := by
  classical
  intro M _ _ _ hM N _ _ _ hP
  obtain ⟨hM⟩ := hM
  obtain ⟨hP⟩ := hP
  let E := EuclideanSpace ℝ (Fin 4)
  let e : (ℝ × N) ≃ₜ E := hP.toHomeomorph.symm.trans hM
  let : ContractibleSpace (ℝ × N) := e.contractibleSpace
  refine ⟨?_, ?_⟩
  · apply (contractible_iff_id_nullhomotopic N).2
    let i : C(N, ℝ × N) := ⟨fun x => (0, x), by fun_prop⟩
    let r : C(ℝ × N, N) := ContinuousMap.snd
    obtain ⟨p, h⟩ := id_nullhomotopic (ℝ × N)
    refine ⟨p.2, ?_⟩
    have hh := (ContinuousMap.Homotopic.refl r).comp
      (h.comp (ContinuousMap.Homotopic.refl i))
    convert hh using 1 <;> ext x <;> rfl
  · intro hN
    let : CompactSpace N := hN
    let n : N := (e.symm 0).2
    let g (t : ℝ) : E := e (t, n)
    let f (x : E) : ℝ := (e.symm x).1
    have hg : Continuous g := e.continuous.comp (by fun_prop)
    have hf : Continuous f := continuous_fst.comp e.symm.continuous
    have hfg (t : ℝ) : f (g t) = t := by simp [f, g]
    have hslice : IsCompact (range (fun x : N => e (0, x))) :=
      isCompact_range (e.continuous.comp (by fun_prop))
    obtain ⟨R, hR, hs⟩ := hslice.isBounded.subset_closedBall_lt 0 (0 : E)
    let ρ := R + 1
    have hzero : dist (g 0) 0 < ρ :=
      (mem_closedBall.mp (hs (mem_range_self n))).trans_lt (by dsimp [ρ]; linarith)
    have hf0 (x : E) (hx : x ∈ sphere 0 ρ) : f x ≠ 0 := by
      intro h
      have heq : (0, (e.symm x).2) = e.symm x := Prod.ext h.symm rfl
      have hx' : x ∈ range (fun z : N => e (0, z)) := by
        refine ⟨(e.symm x).2, ?_⟩
        change e (0, (e.symm x).2) = x
        rw [heq, e.apply_symm_apply]
      have hle := mem_closedBall.mp (hs hx')
      have he := mem_sphere.mp hx
      dsimp [ρ] at he
      linarith
    have hc : IsCompact (f '' closedBall (0 : E) ρ) :=
      (isCompact_closedBall _ _).image hf
    obtain ⟨B, hB, hb⟩ := hc.isBounded.subset_closedBall_lt 0 (0 : ℝ)
    let T := B + 1
    have hT : 0 < T := by dsimp [T]; linarith
    have hfar (t : ℝ) (ht : B < |t|) : ρ < dist (g t) 0 := by
      by_contra! h
      have him : t ∈ f '' closedBall (0 : E) ρ := ⟨g t, h, hfg t⟩
      have hh := mem_closedBall.mp (hb him)
      rw [Real.dist_eq, sub_zero] at hh
      linarith
    have hp : ρ < dist (g T) 0 := hfar T (by rw [abs_of_pos hT]; dsimp [T]; linarith)
    have hm : ρ < dist (g (-T)) 0 := hfar (-T) (by rw [abs_neg, abs_of_pos hT]; dsimp [T]; linarith)
    have hcont : Continuous (fun t => dist (g t) 0) := hg.dist continuous_const
    obtain ⟨a, ha, ha'⟩ := intermediate_value_Icc hT.le hcont.continuousOn ⟨hzero.le, hp.le⟩
    obtain ⟨b, hb', hb''⟩ := intermediate_value_Icc' (neg_nonpos.mpr hT.le)
      hcont.continuousOn ⟨hzero.le, hm.le⟩
    have hsphere : IsPreconnected (sphere (0 : E) ρ) := by
      apply isPreconnected_sphere
      rw [← Module.finrank_eq_rank]
      norm_num [E, finrank_euclideanSpace]
    have haS : g a ∈ sphere (0 : E) ρ := mem_sphere.mpr ha'
    have hbS : g b ∈ sphere (0 : E) ρ := mem_sphere.mpr hb''
    obtain ⟨x, hx, hfx⟩ := hsphere.intermediate_value hbS haS hf.continuousOn
      (show (0 : ℝ) ∈ Icc (f (g b)) (f (g a)) by
        rw [hfg, hfg]
        exact ⟨hb'.2, ha.1⟩)
    exact hf0 x hx hfx