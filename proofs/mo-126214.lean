import OMAStatements.S_mo_126214
import Mathlib
open Filter Topology
 theorem OMA.solution : type_of% @OMA.S_mo_126214.main := by
  rintro ⟨n,U,p,f,g,a,b,hU,hp,hf,hg,hprod,ha,hb,hac,hbd,haft,hbgt⟩
  have hau : ∀ᶠ t in 𝓝 0, a t ∈ U := hac (hU.mem_nhds (ha ▸ hp))
  have hz : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, fderiv ℝ g (a t) = 0 := by
    filter_upwards [hau.filter_mono nhdsWithin_le_nhds, haft.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht he hn
    have hn' : f (a t) ≠ 0 := by rw [he]; exact hn
    have hc := (hf.continuousOn (a t) ht).continuousAt (hU.mem_nhds ht)
    have heq : g =ᶠ[𝓝 (a t)] fun _ => 0 := by
      filter_upwards [hU.mem_nhds ht, hc.eventually_ne hn'] with x hx hx'
      exact (mul_eq_zero.mp (hprod x hx)).resolve_left hx'
    rw [heq.fderiv_eq]; simp
  have hc := (hg.continuousOn_fderiv_of_isOpen hU (by norm_num)) p hp
  have hlim := (hc.continuousAt (hU.mem_nhds hp)).tendsto.comp (ha ▸ hac.tendsto)
  have hlim' := hlim.mono_left (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) {0}ᶜ ≤ 𝓝 0)
  have hzt : Tendsto (fun t => fderiv ℝ g (a t)) (nhdsWithin (0 : ℝ) {0}ᶜ) (𝓝 0) := by
    apply tendsto_congr' ?_ |>.mpr tendsto_const_nhds
    exact hz
  have h0 : fderiv ℝ g p = 0 := tendsto_nhds_unique hlim' hzt
  have hd := ((hg.differentiableOn (by norm_num)) p hp).differentiableAt (hU.mem_nhds hp)
  have hh := ((hb ▸ hd.hasFDerivAt : HasFDerivAt g (fderiv ℝ g p) (b 0)).comp 0 hbd.hasFDerivAt)
  rw [h0] at hh
  have hfun : (g ∘ b) =ᶠ[𝓝 (0 : ℝ)] (id : ℝ → ℝ) := by
    filter_upwards [hbgt] with t ht
    exact ht
  have hzero : HasDerivAt (g ∘ b) 0 0 := hh.hasDerivAt
  have hidzero : HasDerivAt (id : ℝ → ℝ) 0 0 := hzero.congr_of_eventuallyEq hfun.symm
  have : (1 : ℝ) = 0 := by simpa using hidzero.deriv
  norm_num at this
