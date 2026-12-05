import OMAStatements.S_mo_295497
import Mathlib

open Filter Set Metric
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_295497.main := by
  intro X _ A hA f hf
  classical
  let F : X → ℝ := fun x => if hx : x ∈ A then f ⟨x,hx⟩ else (infDist x A)⁻¹
  refine ⟨F, ?_, ?_⟩
  · rw [lowerSemicontinuous_iff]
    intro x
    rw [lowerSemicontinuousAt_iff]
    intro r hr
    by_cases hx : x ∈ A
    · have hr' : r < f ⟨x,hx⟩ := by simpa [F, hx] using hr
      have hsub : ∀ᶠ y : A in 𝓝 (⟨x,hx⟩ : A), r < f y :=
        (lowerSemicontinuousAt_iff.mp ((lowerSemicontinuous_iff.mp hf) ⟨x,hx⟩)) r hr'
      have hnear : ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ A, r < f ⟨y,hy⟩ := by
        have hs : ∀ᶠ y : A in 𝓝 (⟨x,hx⟩ : A), ∀ hy : (y : X) ∈ A, r < f ⟨y,hy⟩ := by
          filter_upwards [hsub] with y hy
          intro _
          exact hy
        have hw := (eventually_nhds_subtype_iff A ⟨x,hx⟩ (fun y : X => ∀ hy : y ∈ A, r < f ⟨y,hy⟩)).mp hs
        filter_upwards [eventually_nhdsWithin_iff.mp hw] with y hy hyA
        exact hy hyA hyA
      let δ : ℝ := (max r 0 + 1)⁻¹
      have hδ : 0 < δ := by dsimp [δ]; positivity
      have hd : ∀ᶠ y in 𝓝 x, infDist y A < δ := by
        have hc : ContinuousAt (fun y => infDist y A) x := (continuous_infDist_pt A).continuousAt
        have ht : ∀ᶠ y in 𝓝 x, infDist y A < δ :=
          hc.eventually (eventually_lt_nhds (by simpa [infDist_zero_of_mem hx] using hδ))
        exact ht
      filter_upwards [hnear, hd] with y hy hdy
      by_cases hyA : y ∈ A
      · simpa [F, hyA] using hy hyA
      · have hp : 0 < infDist y A := (hA.notMem_iff_infDist_pos ⟨x,hx⟩).mp hyA
        have hb : r < (infDist y A)⁻¹ := by
          have hp' : 0 < max r 0 + 1 := by positivity
          have hlt : max r 0 + 1 < (infDist y A)⁻¹ :=
            (lt_inv_comm₀ hp hp').mp (by simpa [δ] using hdy)
          have := le_max_left r 0
          linarith
        simpa [F, hyA] using hb
    · have hc : ContinuousAt (fun y => (infDist y A)⁻¹) x :=
        continuousAt_inv_infDist_pt (by simpa [hA.closure_eq] using hx)
      have he : ∀ᶠ y in 𝓝 x, y ∉ A := hA.isOpen_compl.mem_nhds hx
      have hr' : r < (infDist x A)⁻¹ := by simpa [F, hx] using hr
      have hi : ∀ᶠ y in 𝓝 x, r < (infDist y A)⁻¹ := hc.eventually (eventually_gt_nhds hr')
      filter_upwards [he,hi] with y hy hi
      simpa [F,hy] using hi
  · intro a
    simp [F, a.property]