import OMAStatements.S_mo_495108

open OMA.S_mo_495108
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_495108.main := by
  intro n N f _ L u e d hu he hd ha hj
  obtain ⟨p, r, hr⟩ := ha
  have hzero (x : Coord n) (hx : x ∈ Metric.eball 0 r) : residual f L u d x = 0 := by
    have hs := hr.hasSum_iteratedFDeriv hx
    simpa [hj, zero_add] using hs.tsum_eq.symm
  have hu' : HasStrictFDerivAt u (e : Coord n →L[ℝ] Coord n) 0 := by
    rw [← he]
    exact hu.contDiffAt.hasStrictFDerivAt (by norm_num)
  let H := hu'.toOpenPartialHomeomorph u
  refine ⟨H.source ∩ Metric.eball 0 r,
    Filter.inter_mem (H.open_source.mem_nhds hu'.mem_toOpenPartialHomeomorph_source)
      (Metric.eball_mem_nhds _ hr.r_pos), ?_⟩
  intro x hx y hy hxy
  apply H.injOn hx.1 hy.1
  change u x = u y
  have h₁ := sub_eq_zero.mp (hzero x hx.2)
  have h₂ := sub_eq_zero.mp (hzero y hy.2)
  funext i
  apply (hd i).pow_injective
  exact congrFun (h₁.symm.trans ((congrArg L hxy).trans h₂)) i
