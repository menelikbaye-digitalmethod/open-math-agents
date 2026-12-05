import OMAStatements.S_mo_417515
import Mathlib
open OMA.S_mo_417515 MeasureTheory Set Filter Topology
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417515.main) := by
  intro h
  obtain ⟨u, ⟨⟨hu,h0,hpos,hdec,he,hi⟩,hev⟩,hun⟩ := h 6 (by decide)
  norm_num at he hi
  let v := deriv u
  let P := fun r : ℝ => r^6*(v r^2/2-u r^2/2+u r^3/3)+2*r^5*u r*v r
  have hcv : ContDiff ℝ 1 v := hu.deriv'
  have du : ∀ r, HasDerivAt u (v r) r := fun r => (hu.differentiable (by decide) r).hasDerivAt
  have dv : ∀ r, HasDerivAt v (deriv v r) r := fun r => (hcv.differentiable (by decide) r).hasDerivAt
  have dP (r : ℝ) (hr : 0 < r) : HasDerivAt P (-(r^5*u r^2)) r := by
    have eq := he r hr
    change deriv v r + 5/r*v r - u r + u r^2 = 0 at eq
    field_simp at eq
    have a := (((dv r).pow 2).div_const 2).sub (((du r).pow 2).div_const 2)
    have b := ((hasDerivAt_id r).pow 6).mul (a.add (((du r).pow 3).div_const 3))
    have c := (((((hasDerivAt_id r).pow 5).const_mul 2).mul (du r)).mul (dv r))
    apply (b.add c).congr_deriv
    simp only [Pi.pow_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, id_eq]
    linear_combination r^5*v r*eq + 2*r^4*u r*eq
  have hc : Continuous P := by have := hu.continuous; have := hcv.continuous; dsimp only [P]; fun_prop
  have hm : StrictAntiOn P (Ici 0) := strictAntiOn_of_deriv_neg (convex_Ici _) hc.continuousOn (by intro r hr; rw [interior_Ici] at hr; rw [(dP r hr).deriv]; exact neg_lt_zero.mpr (mul_pos (pow_pos hr _) (pow_pos (hpos r hr.le) _)))
  have neg : P 1 < 0 := by simpa [P] using hm (show (0:ℝ) ∈ Ici 0 by simp) (show (1:ℝ) ∈ Ici 0 by simp) (by norm_num : (0:ℝ)<1)
  have bd (r : ℝ) (hr : 1 ≤ r) : -P 1 / r ≤ r^5*(v r^2+u r^2+u r^3)*2 := by
    have hh := hm.antitoneOn (show (1:ℝ) ∈ Ici 0 by simp) (show r ∈ Ici 0 from zero_le_one.trans hr) hr
    rw [div_le_iff₀ (by linarith)]
    change r^6*(v r^2/2-u r^2/2+u r^3/3)+2*r^5*u r*v r ≤ P 1 at hh
    have hp := hpos r (zero_le_one.trans hr)
    have hrr : 0 ≤ r-1 := by linarith
    nlinarith only [hh, mul_nonneg (show 0 ≤ r^5 by positivity) (sq_nonneg (u r+v r)), mul_nonneg (show 0 ≤ r^5*(r-1) by positivity) (sq_nonneg (u r)), mul_nonneg (show 0 ≤ r^5*(r-1) by positivity) (sq_nonneg (v r)), show 0 ≤ r^6*u r^3 by positivity, show 0 ≤ r^6*v r^2 by positivity, show 0 ≤ r^6*u r^2 by positivity]
  have hbig := (hi.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1))).mul_const 2
  have hs : IntegrableOn (fun r : ℝ => -P 1 / r) (Ioi 1) := by
    apply hbig.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) (zero_le_one.trans hr.le))]
    exact bd r hr.le
  have ht := hs.const_mul (-P 1)⁻¹
  apply not_integrableOn_Ioi_inv (a := 1)
  unfold IntegrableOn
  simpa only [← mul_div_assoc, inv_mul_cancel₀ (ne_of_gt (neg_pos.mpr neg)), one_div] using ht
