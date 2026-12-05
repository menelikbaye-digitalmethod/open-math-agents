import OMAStatements.S_mo_272374
import Mathlib
open OMA.S_mo_272374 Filter Set
open scoped Topology
theorem OMA.solution : type_of% @OMA.S_mo_272374.main := by
  intro d k hk E G _ _ _ f h c
  have avoid (z : E) (hz : z ≠ 0) : ∀ᶠ A : Vec d →L[ℝ] Vec k in residual _, A (c.symm z).1 ≠ (c.symm z).2 := by
    let x := (c.symm z).1
    let y := (c.symm z).2
    change ∀ᶠ A : Vec d →L[ℝ] Vec k in residual _, A x ≠ y
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by
        intro hh
        apply hz
        apply c.symm.injective
        exact Prod.ext (by simpa [x] using hx) (by simpa [y] using hh)
      simpa [hx] using (Filter.Eventually.of_forall (fun _ : Vec d →L[ℝ] Vec k => Ne.symm hy) : ∀ᶠ _ : Vec d →L[ℝ] Vec k in residual _, 0 ≠ y)
    have hi : ∃ i, x i ≠ 0 := by contrapose! hx; exact funext hx
    obtain ⟨i, hi⟩ := hi
    let B : Vec d →L[ℝ] Vec k := (ContinuousLinearMap.proj i).smulRight (fun _ => 1)
    have hb : B x ≠ 0 := by
      intro he
      apply hi
      simpa [B, ContinuousLinearMap.smulRight_apply] using congrFun he (0 : Fin k)
    have hopen : IsOpen {A : Vec d →L[ℝ] Vec k | A x ≠ y} := isOpen_ne.preimage (continuous_id.clm_apply continuous_const)
    apply residual_of_dense_open hopen
    rw [Metric.dense_iff]
    intro A ε he
    by_cases ha : A x = y
    · have ht : Tendsto (fun t : ℝ => A + t • B) (𝓝 0) (𝓝 (A + (0:ℝ) • B)) := (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      rw [zero_smul, add_zero] at ht
      have H : ∀ᶠ t : ℝ in 𝓝[≠] 0, A + t • B ∈ Metric.ball A ε := mem_nhdsWithin_of_mem_nhds (ht (Metric.ball_mem_nhds A he))
      have H0 : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
      obtain ⟨t, ht0, htε⟩ := (H0.and H).exists
      refine ⟨A + t • B, htε, ?_⟩
      change A x + t • B x ≠ y
      simp [ha, hb, ht0]
    · exact ⟨A, Metric.mem_ball_self he, ha⟩
  have H : ∀ᶠ A : Vec d →L[ℝ] Vec k in residual _, ∀ z ∈ (f.ker : Set E), z ≠ 0 → A (c.symm z).1 ≠ (c.symm z).2 := by
    apply (eventually_countable_ball h).2
    intro z hz
    by_cases hn : z = 0
    · simp [hn]
    · filter_upwards [avoid z hn] with A ha using fun _ => ha
  filter_upwards [H] with A ha
  intro x y he
  let z := c (graphParam A x) - c (graphParam A y)
  have hz : z ∈ f.ker := by simpa [z, AddMonoidHom.mem_ker, map_sub, sub_eq_zero] using he
  have hc : c.symm z = (x-y, A (x-y)) := by simp [z, graphParam, map_sub, Prod.mk_sub_mk]
  by_contra hn
  have hne : z ≠ 0 := by
    intro hh
    have hzero := congrArg Prod.fst hc
    exact hn (sub_eq_zero.mp (by simpa [hh] using hzero.symm))
  exact ha z hz hne (by simp [hc])
