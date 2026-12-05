import OMAStatements.S_mo_487286
import Mathlib

open Filter Asymptotics OMA.S_mo_487286
open scoped Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487286.main) := by
  rintro ⟨P, r, hr, _, hc, hh, hx⟩
  have hr0 : |(0 : ℝ)| < r := by simpa using hr
  have hz (x : ℝ) (hx' : |x| < r) : P 0 x = 0 := by
    have hp : ContinuousAt (fun h : ℝ => P h x) 0 := by
      have hpair : ContinuousAt (fun t : ℝ => (t, x)) 0 := by fun_prop
      exact (hc 0 x hr0 hx').1.continuousAt.comp_of_eq hpair rfl
    have hs : ContinuousAt (fun h : ℝ => smallH h x) 0 := by
      unfold smallH
      fun_prop
    have hlim := (hp.sub hs).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
    have hpow : Tendsto (fun h : ℝ => h^10) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have ht : ContinuousAt (fun h : ℝ => h^10) 0 := by fun_prop
      simpa only [zero_pow (by decide : 10 ≠ 0)] using ht.tendsto.mono_left nhdsWithin_le_nhds
    have he := tendsto_nhds_unique hlim ((hh x hx').trans_tendsto hpow)
    simpa [smallH] using he
  have he : ∀ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), |x| < r :=
    nhdsWithin_le_nhds (continuous_abs.continuousAt.eventually_lt continuousAt_const hr0)
  have hEq : (fun x : ℝ => P 0 x - smallX 0 x) =ᶠ[𝓝[≠] (0 : ℝ)] fun x => x := by
    filter_upwards [he] with x hx'
    norm_num [hz x hx', smallX]
  have hO : (fun x : ℝ => x) =O[𝓝[≠] (0 : ℝ)] (fun x => x^3) :=
    (hx 0 hr0).congr' hEq Filter.EventuallyEq.rfl
  obtain ⟨C, hC⟩ := hO.bound
  have hl : Tendsto (fun x : ℝ => C * ‖x‖^2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have ht : ContinuousAt (fun x : ℝ => C * ‖x‖^2) 0 := by fun_prop
    simpa using ht.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  have hle : ∀ᶠ x in 𝓝[≠] (0 : ℝ), (1 : ℝ) ≤ C * ‖x‖^2 := by
    filter_upwards [hC, self_mem_nhdsWithin] with x hx' hxne
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr (show x ≠ 0 from hxne)
    apply (le_of_mul_le_mul_left ?_ hpos)
    rw [mul_one]
    calc
      ‖x‖ ≤ C * ‖x^3‖ := hx'
      _ = ‖x‖ * (C * ‖x‖^2) := by rw [norm_pow]; ring
  have hbad : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hl hle
  norm_num at hbad
