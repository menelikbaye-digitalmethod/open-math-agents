import OMAStatements.S_mo_466167
import Mathlib
open MeasureTheory Set OMA.S_mo_466167

theorem OMA.solution : type_of% @OMA.S_mo_466167.main := by
  intro d hd Λ ho hb hn Ω _ P _ T ν K A B hT hν hK hA hB hsmall q g₁ g₂ hq hg X G M hLp hE hM hIto t ht
  let c := volume.real Λ * (K * A)
  have bound (s : ℝ) (hs : s ∈ Icc 0 t) (x : D d) (hx : x ∈ Λ) (z : D d) : rate q g₁ g₂ s x z ≤ K * A := by
    obtain ⟨h1,h2⟩ := hg s ⟨hs.1, hs.2.trans ht.2⟩ z
    have p := mul_le_mul_of_nonneg_right (hq x hx).2 (sq_nonneg (g₂ s z))
    have r := mul_le_mul_of_nonneg_left h2 hK
    have v := mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖z‖)
    have w := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖z‖)
    unfold rate
    linarith only [p,r,v,w]
  have path : ∀ᵐ ω ∂P, energy Λ (X t ω) ≤ energy Λ (X 0 ω) + t * c + M t ω := by
    filter_upwards [hIto t ht] with ω h
    obtain ⟨hsp,htm,he⟩ := h
    have hst (s : ℝ) (hs : s ∈ Icc 0 t) : (∫ x in Λ, rate q g₁ g₂ s x (G s ω x)) ≤ c := by
      have hi : IntegrableOn (fun _ : D d => K * A) Λ := integrableOn_const hb.measure_lt_top.ne
      have v := setIntegral_mono_on (hsp s hs) hi ho.measurableSet (fun x hx => bound s hs x hx _)
      simpa [c, setIntegral_const] using v
    have v := intervalIntegral.integral_mono_on ht.1 htm (intervalIntegrable_const (c := c)) hst
    rw [intervalIntegral.integral_const] at v
    simp only [sub_zero, smul_eq_mul] at v
    linarith
  have h0 := hE 0 ⟨le_rfl,hT.le⟩
  have hconst : Integrable (fun _ : Ω => t * c) P := integrable_const _
  obtain ⟨hm,hm0⟩ := hM t ht
  have hadd : Integrable (fun ω => energy Λ (X 0 ω) + t * c) P := h0.add hconst
  have hi := integral_mono_ae (hE t ht) (hadd.add hm) path
  change (∫ ω, energy Λ (X t ω) ∂P) ≤ ∫ ω, (energy Λ (X 0 ω) + t * c + M t ω) ∂P at hi
  rw [integral_add hadd hm, integral_add h0 hconst, hm0] at hi
  simpa [c, mul_assoc] using hi
