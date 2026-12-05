import OMAStatements.S_mo_290073
import Mathlib

open Filter OMA.S_mo_290073
open scoped Topology ContDiff

namespace OMA.P_mo_290073

noncomputable def ramp (s : ℝ) : ℝ := Real.smoothTransition (2 * s - 1)

noncomputable def denom (s : ℝ) : ℝ := ramp s * s + (1 - ramp s)

lemma denom_pos (s : ℝ) : 0 < denom s := by
  by_cases hs : s ≤ 1 / 2
  · have hr : ramp s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [denom, hr]
  · have hr : 0 < ramp s := Real.smoothTransition.pos_of_pos (by linarith)
    have hle : ramp s ≤ 1 := Real.smoothTransition.le_one _
    exact add_pos_of_pos_of_nonneg (mul_pos hr (by linarith)) (sub_nonneg.mpr hle)

lemma denom_eq {s : ℝ} (hs : 1 ≤ s) : denom s = s := by
  have h : ramp s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  simp [denom, h]

noncomputable def mix (a b : ℝ) : ℝ := (a - a ^ 2) / denom b

noncomputable def flow (z : State 1 1) : State 1 1 :=
  (fun _ => -z.1 0 + z.2 0 * mix (z.1 0) (z.2 0),
   fun _ => -z.1 0 * mix (z.1 0) (z.2 0))

lemma flow_smooth : ContDiff ℝ ∞ flow := by
  have hr : ContDiff ℝ ∞ ramp := by unfold ramp; fun_prop
  have hd : ContDiff ℝ ∞ denom := by unfold denom; fun_prop
  have ha : ContDiff ℝ ∞ (fun z : State 1 1 => z.1 0) := by fun_prop
  have hb : ContDiff ℝ ∞ (fun z : State 1 1 => z.2 0) := by fun_prop
  have hm : ContDiff ℝ ∞ (fun z : State 1 1 => mix (z.1 0) (z.2 0)) :=
    (ha.sub (ha.pow 2)).div (hd.comp hb) fun z => (denom_pos (z.2 0)).ne'
  exact (contDiff_pi.mpr fun _ => ha.neg.add (hb.mul hm)).prodMk
    (contDiff_pi.mpr fun _ => ha.neg.mul hm)

lemma flow_dissipates : Dissipates 2 flow := by
  intro z
  simp only [flow, Fin.sum_univ_one]
  ring_nf
  rfl

noncomputable def slow (t : ℝ) : ℝ := 1 / (1 + t)

noncomputable def radicand (t : ℝ) : ℝ := 1 + 2 * slow t - (slow t) ^ 2

noncomputable def reserve (t : ℝ) : ℝ := Real.sqrt (radicand t)

noncomputable def path (t : ℝ) : State 1 1 := (fun _ => slow t, fun _ => reserve t)

lemma slow_pos {t : ℝ} (ht : 0 ≤ t) : 0 < slow t := by
  unfold slow
  positivity

lemma slow_le {t : ℝ} (ht : 0 ≤ t) : slow t ≤ 1 := by
  exact (div_le_iff₀ (by linarith : 0 < 1 + t)).mpr (by linarith)

lemma radicand_ge {t : ℝ} (ht : 0 ≤ t) : 1 ≤ radicand t := by
  unfold radicand
  nlinarith [mul_nonneg (slow_pos ht).le (sub_nonneg.mpr (slow_le ht))]

lemma reserve_ge {t : ℝ} (ht : 0 ≤ t) : 1 ≤ reserve t := by
  change 1 ≤ Real.sqrt (radicand t)
  simpa using Real.sqrt_le_sqrt (radicand_ge ht)

lemma slow_deriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt slow (-(slow t) ^ 2) t := by
  have h : HasDerivAt (fun t : ℝ => 1 + t) 1 t := (hasDerivAt_id t).const_add 1
  have hcoeff : -(slow t) ^ 2 = -1 / (1 + t) ^ 2 := by
    rw [slow, div_pow]
    ring
  have hfun : slow = (fun q : ℝ => 1 + q)⁻¹ := by
    funext q
    change 1 / (1 + q) = (1 + q)⁻¹
    exact one_div _
  rw [hcoeff, hfun]
  exact h.inv (by linarith : 1 + t ≠ 0)

lemma reserve_deriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt reserve (-(slow t) * mix (slow t) (reserve t)) t := by
  have h := slow_deriv ht
  have hr : HasDerivAt radicand
      (2 * (-(slow t) ^ 2) - 2 * slow t ^ (2 - 1) * (-(slow t) ^ 2)) t := by
    have hfun : (fun q : ℝ => 1 + 2 * slow q) - slow ^ (2 : ℕ) = radicand := by
      funext q
      rfl
    rw [← hfun]
    simpa only [Nat.cast_ofNat] using ((h.const_mul 2).const_add 1).sub (h.pow 2)
  have hp : 0 < radicand t := zero_lt_one.trans_le (radicand_ge ht)
  have hcoeff :
      (2 * (-(slow t) ^ 2) - 2 * slow t ^ (2 - 1) * (-(slow t) ^ 2)) / (2 * reserve t) =
        -(slow t) * mix (slow t) (reserve t) := by
    rw [mix, denom_eq (reserve_ge ht)]
    field_simp [show reserve t ≠ 0 from (zero_lt_one.trans_le (reserve_ge ht)).ne']
    ring
  rw [← hcoeff]
  exact hr.sqrt hp.ne'

lemma path_solves (t : ℝ) (ht : 0 ≤ t) : HasDerivAt path (flow (path t)) t := by
  have hfirst : -slow t + reserve t * mix (slow t) (reserve t) = -(slow t) ^ 2 := by
    rw [mix, denom_eq (reserve_ge ht)]
    field_simp [show reserve t ≠ 0 from (zero_lt_one.trans_le (reserve_ge ht)).ne']
    ring
  have h₁ : HasDerivAt (fun q => fun _ : Fin 1 => slow q) ((flow (path t)).1) t :=
    hasDerivAt_pi.mpr fun _ => by simpa only [flow, path, hfirst] using slow_deriv ht
  have h₂ : HasDerivAt (fun q => fun _ : Fin 1 => reserve q) ((flow (path t)).2) t :=
    hasDerivAt_pi.mpr fun _ => reserve_deriv ht
  exact h₁.prodMk h₂

lemma no_exponential {r C : ℝ} (hr : 0 < r)
    (h : ∀ t : ℝ, 0 ≤ t → |slow t| ≤ C * Real.exp (-r * t)) : False := by
  have hz : Tendsto (fun t : ℝ => Real.exp (-r * t)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 r hr
  have ht : Tendsto (fun t : ℝ => t * Real.exp (-r * t)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 r hr
  have hlim : Tendsto (fun t : ℝ => (C * Real.exp (-r * t)) * (1 + t)) atTop (𝓝 0) := by
    have hs := tendsto_const_nhds (x := C) |>.mul (hz.add ht)
    convert hs using 1
    · funext t
      ring
    · simp
  have hge : ∀ᶠ t : ℝ in atTop, 1 ≤ (C * Real.exp (-r * t)) * (1 + t) :=
    (eventually_ge_atTop 0).mono fun t ht => by
      have h' := h t ht
      rw [abs_of_pos (slow_pos ht), slow] at h'
      exact (div_le_iff₀ (by linarith : 0 < 1 + t)).mp h'
  exact (not_le_of_gt zero_lt_one) (ge_of_tendsto hlim hge)

end OMA.P_mo_290073

open OMA.P_mo_290073

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290073.main) := by
  intro h
  obtain ⟨r, hr, hf⟩ := h 2 (by norm_num)
  obtain ⟨C, _, hC⟩ := hf 1 1 flow flow_smooth flow_dissipates path path_solves
  exact no_exponential hr fun t ht => hC t ht 0
