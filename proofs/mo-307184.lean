import OMAStatements.S_mo_307184
import Mathlib

open MeasureTheory Set Filter

noncomputable section

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307184.main) := by
  intro H
  let P : Measure ℝ := volume.restrict (Icc 0 1)
  haveI : IsProbabilityMeasure P := ⟨by simp [P, Real.volume_Icc]⟩
  let M : ℝ → Icc (0 : ℝ) 1 → (Fin 1 → ℝ) → ℝ := fun ω _ x => if x 0 = ω then 1 else 0
  have hm (x : Fin 1 → ℝ) : Measurable (fun z : ℝ × Icc (0 : ℝ) 1 => M z.1 z.2 x) := by
    have h : MeasurableSet {z : ℝ × Icc (0 : ℝ) 1 | x 0 = z.1} := measurableSet_eq_fun measurable_const measurable_fst
    exact Measurable.ite h measurable_const measurable_const
  have HH := H P 1 (by norm_num) 1 0 1 (by norm_num) (by norm_num) M hm
  dsimp only at HH
  specialize HH (by
    intro p hp
    refine ⟨1, by norm_num, ?_⟩
    intro x y θ ϑ hθ hϑ
    let e : Fin 1 → ℝ := fun j => if j = 0 then 1 else 0
    have avoid (a : ℝ) : ∀ᵐ ω ∂P, a ≠ ω := by
      rw [ae_iff]
      have he : {ω : ℝ | ¬ a ≠ ω} = {a} := by ext ω; simp [eq_comm]
      rw [he]
      simp [P]
    have hz : (fun ω => ⨆ t : Icc (0 : ℝ) 1, ENNReal.ofReal
      (|((M ω t (x + θ • e) - M ω t x) / θ) - ((M ω t (y + ϑ • e) - M ω t y) / ϑ)| ^ p)) =ᵐ[P] fun _ => 0 := by
      filter_upwards [avoid ((x + θ • e) 0), avoid (x 0), avoid ((y + ϑ • e) 0), avoid (y 0)] with ω ha hb hc hd
      have hha : x 0 + θ * e 0 ≠ ω := by simpa using ha
      have hhc : y 0 + ϑ * e 0 ≠ ω := by simpa using hc
      simp [M, hha, hb, hhc, hd, Real.zero_rpow (by linarith : p ≠ 0)]
    change (∫⁻ ω, (⨆ t : Icc (0 : ℝ) 1, ENNReal.ofReal
      (|((M ω t (x + θ • e) - M ω t x) / θ) - ((M ω t (y + ϑ • e) - M ω t y) / ϑ)| ^ p)) ∂P) ≤ _
    rw [lintegral_congr_ae hz, lintegral_zero]
    exact bot_le)
  have hfalse : ∀ᵐ ω ∂P, False := by
    filter_upwards [HH] with ω hω
    have hc := (hω ⟨0, by norm_num⟩ (fun _ => ω)).continuousAt
    have hn : ∀ᶠ h : ℝ in nhds (0 : ℝ), M ω ⟨0, by norm_num⟩ ((fun _ : Fin 1 => ω) + h • (fun j : Fin 1 => if j = 0 then 1 else 0)) ∈ Set.Ioo (1/2 : ℝ) 2 := by
      apply hc
      apply Ioo_mem_nhds <;> norm_num [M]
    have hn' : ∀ᶠ h : ℝ in nhds (0 : ℝ), h = 0 := by
      filter_upwards [hn] with h hh
      by_contra hne
      have hh' : ω + h ≠ ω := by intro he; apply hne; linarith
      norm_num [M, hh'] at hh
    have hs : ({0} : Set ℝ) ∈ nhds (0 : ℝ) := hn'
    have hi : (0 : ℝ) ∈ interior ({0} : Set ℝ) := mem_interior_iff_mem_nhds.mpr hs
    simpa using hi
  simpa [ae_iff] using hfalse
