import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
import Mathlib

open Real


-- Step Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4: hypothesis H4 of reduction Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H1.R1.H4.R1.H4.R1
-- Credit: @carterleffen

/-! # Floored starting ratio for the linear sieve extension -/

open Filter Real Asymptotics
open scoped Topology
namespace CenteredStart

noncomputable def sourceW (L : ℝ) : ℝ := L/(log L)^2
noncomputable def sourceB (L : ℝ) : ℝ := L/log (sourceW L)

theorem log_square_le_sqrt_eventually : ∀ᶠ L : ℝ in atTop,(log L)^2 ≤ sqrt L := by
  have h := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (s:=1/2) (by norm_num)).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with L hL hpos
  have hr : 0 ≤ L^((1/2:ℝ)) := rpow_nonneg (by linarith) _
  simpa only [rpow_ofNat,norm_eq_abs,abs_of_nonneg (sq_nonneg (log L)),
    abs_of_nonneg hr,one_mul,← sqrt_eq_rpow,abs_of_nonneg (sqrt_nonneg L)] using hL

theorem sourceW_bounds_eventually : ∀ᶠ L : ℝ in atTop,
    1 < sourceW L ∧ sqrt L ≤ sourceW L ∧ sourceW L ≤ L := by
  filter_upwards [log_square_le_sqrt_eventually,eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with L hsmall hL hlog
  have hL0 : 0 < L := by linarith
  have hden : 0 < (log L)^2 := sq_pos_of_pos (by linarith)
  have hsq : sqrt L ≤ sourceW L := by
    apply (le_div_iff₀ hden).mpr
    have hm := mul_le_mul_of_nonneg_left hsmall (sqrt_nonneg L)
    simpa only [mul_self_sqrt hL0.le] using hm
  have hlow : 1 < sqrt L := by
    simpa only [sqrt_one] using sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hL
  refine ⟨hlow.trans_le hsq,hsq,?_⟩
  exact div_le_self hL0.le (by nlinarith : 1 ≤ (log L)^2)

theorem sourceW_tendsto : Tendsto sourceW atTop atTop := by
  apply tendsto_atTop.mpr
  intro R
  filter_upwards [sourceW_bounds_eventually,Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop R)] with L hW hR
  exact hR.trans hW.2.1

theorem source_scale_eventually : ∀ᶠ L : ℝ in atTop,
    1 < sourceW L ∧ 0 < sourceB L ∧ sqrt L ≤ sourceB L ∧ sourceB L ≤ L ∧
      log (sourceB L) ≤ 2*log (sourceW L) := by
  filter_upwards [sourceW_bounds_eventually,log_square_le_sqrt_eventually,eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    sourceW_tendsto.eventually (eventually_ge_atTop (exp 1))] with L hW hsmall hL hlog hWexp
  have hL0 : 0 < L := by linarith
  have hW0 : 0 < sourceW L := by linarith [hW.1]
  have hlogW : 1 ≤ log (sourceW L) := by simpa only [log_exp] using log_le_log (exp_pos 1) hWexp
  have hlogWL : log (sourceW L) ≤ log L := log_le_log hW0 hW.2.2
  have hlogSmall : log (sourceW L) ≤ sqrt L := by
    have hh : log L ≤ (log L)^2 := by nlinarith
    exact hlogWL.trans (hh.trans hsmall)
  have hBpos : 0 < sourceB L := div_pos hL0 (by linarith)
  have hBsq : sqrt L ≤ sourceB L := by
    apply (le_div_iff₀ (show 0 < log (sourceW L) by linarith)).mpr
    have hm := mul_le_mul_of_nonneg_left hlogSmall (sqrt_nonneg L)
    simpa only [mul_self_sqrt hL0.le] using hm
  have hBL : sourceB L ≤ L := div_le_self hL0.le hlogW
  have hLWsq : L ≤ (sourceW L)^2 := by
    have hh := mul_self_le_mul_self (sqrt_nonneg L) hW.2.1
    nlinarith [sq_sqrt hL0.le]
  have hcomp := log_le_log hBpos (hBL.trans hLWsq)
  refine ⟨hW.1,hBpos,hBsq,hBL,?_⟩
  simpa only [log_pow,Nat.cast_ofNat] using hcomp

theorem sourceB_tendsto : Tendsto sourceB atTop atTop := by
  apply tendsto_atTop.mpr
  intro R
  filter_upwards [source_scale_eventually,Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop R)] with L h hR
  exact hR.trans h.2.2.1


noncomputable def sourceY (z : ℝ) : ℕ := ⌊z^2/(log z)^2⌋₊

noncomputable def paperGap (a : ℝ) (e : ℝ → ℝ) (L : ℝ) : ℝ :=
  2*sourceB L-a+2-2*log L/log (sourceW L)+e L

theorem paper_ratio_tendsto (a : ℝ) {e : ℝ → ℝ} (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun L => paperGap a e L/sourceB L) atTop (𝓝 2) := by
  have hn : Tendsto (fun L : ℝ => (-a+2+e L)/sourceB L) atTop (𝓝 0) :=
    ((tendsto_const_nhds.add he).div_atTop sourceB_tendsto)
  have hl : Tendsto (fun L : ℝ => log L/L) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have ht : Tendsto (fun L : ℝ => 2+(-a+2+e L)/sourceB L-2*(log L/L)) atTop (𝓝 2) := by
    simpa only [add_zero,mul_zero,sub_zero] using (tendsto_const_nhds.add hn).sub (hl.const_mul 2)
  apply ht.congr'
  filter_upwards [source_scale_eventually,eventually_gt_atTop (0:ℝ)] with L hs hL
  have hw : log (sourceW L) ≠ 0 := (log_pos hs.1).ne'
  unfold paperGap sourceB
  field_simp
  ring


noncomputable def unroundedY (L : ℝ) : ℝ := exp (2*L)/L^2

noncomputable def floorRemainder (L : ℝ) : ℝ :=
  (log (⌊unroundedY L⌋₊ : ℝ)-(2*L-2*log L))/log (sourceW L)

theorem unroundedY_tendsto : Tendsto unroundedY atTop atTop := by
  simpa only [unroundedY,rpow_two] using! tendsto_exp_mul_div_rpow_atTop 2 2 (by norm_num)

theorem floor_log_error_tendsto :
    Tendsto (fun L => log (⌊unroundedY L⌋₊ : ℝ)-(2*L-2*log L)) atTop (𝓝 0) := by
  have hratio := (tendsto_nat_floor_div_atTop (R := ℝ)).comp unroundedY_tendsto
  have hh := (continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp hratio
  simp only [log_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),unroundedY_tendsto.eventually (eventually_ge_atTop (2:ℝ))] with L hL hY
  have hYpos : 0 < unroundedY L := by linarith
  have hfloor : 0 < (⌊unroundedY L⌋₊ : ℝ) := by
    exact_mod_cast (Nat.floor_pos.mpr (by linarith : 1 ≤ unroundedY L))
  have hL0 : L ≠ 0 := by linarith
  change log ((⌊unroundedY L⌋₊ : ℝ)/unroundedY L)=_
  rw [log_div hfloor.ne' hYpos.ne']
  congr 1
  rw [unroundedY,log_div (exp_ne_zero _) (pow_ne_zero 2 hL0),log_exp,log_pow]
  norm_num

theorem floorRemainder_tendsto : Tendsto floorRemainder atTop (𝓝 0) := by
  exact floor_log_error_tendsto.div_atTop (Real.tendsto_log_atTop.comp sourceW_tendsto)

theorem sourceY_exp (L : ℝ) :
    sourceY (exp L)=⌊unroundedY L⌋₊ := by
  unfold sourceY unroundedY
  rw [log_exp,pow_two,← exp_add]
  congr 2
  ring_nf

theorem paperGap_floor_eq (a : ℝ) {L : ℝ} (hW : 1 < sourceW L) :
    paperGap a floorRemainder L=
      log (sourceY (exp L):ℝ)/log (sourceW L)-a+2 := by
  rw [sourceY_exp]
  have hw0 : log (sourceW L) ≠ 0 := (log_pos hW).ne'
  unfold paperGap floorRemainder sourceB
  field_simp
  ring


theorem log_sourceW_div_log_tendsto :
    Tendsto (fun L : ℝ => log (sourceW L)/log L) atTop (𝓝 1) := by
  have h0 : Tendsto (fun L : ℝ => log (log L)/log L) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq] using! Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_atTop
  have hh : Tendsto (fun L : ℝ => 1-2*(log (log L)/log L)) atTop (𝓝 1) := by
    simpa only [mul_zero,sub_zero] using tendsto_const_nhds.sub (h0.const_mul 2)
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with L hL
  have hL0 : L ≠ 0 := by linarith
  have hlog : log L ≠ 0 := (log_pos hL).ne'
  rw [sourceW,log_div hL0 (pow_ne_zero 2 hlog),log_pow]
  norm_num only [Nat.cast_ofNat]
  field_simp

theorem log_div_log_sourceW_tendsto :
    Tendsto (fun L : ℝ => log L/log (sourceW L)) atTop (𝓝 1) := by
  have hh := log_sourceW_div_log_tendsto.inv₀ (by norm_num : (1:ℝ)≠0)
  simpa only [inv_one,inv_div] using! hh

theorem centered_paper_gap_tendsto (a : ℝ) :
    Tendsto (fun L => paperGap a floorRemainder L-2*sourceB L) atTop (𝓝 (-a)) := by
  have hc : Tendsto (fun _ : ℝ => -a+2) atTop (𝓝 (-a+2)) := tendsto_const_nhds
  have hh := (hc.sub (log_div_log_sourceW_tendsto.const_mul 2)).add floorRemainder_tendsto
  convert! hh using 1
  · funext L
    unfold paperGap
    ring
  · ring_nf


noncomputable def extension (r : ℝ) : ℝ := 2*exp eulerMascheroniConstant*log (r-1)/r

lemma derivative_two : HasDerivAt extension (exp eulerMascheroniConstant) 2 := by
  have hlog := ((hasDerivAt_id (2:ℝ)).sub_const 1).log (by norm_num)
  have hd := ((hlog.const_mul (2*exp eulerMascheroniConstant)).div (hasDerivAt_id (2:ℝ)) (by norm_num))
  change HasDerivAt extension _ 2 at hd
  norm_num at hd
  convert! hd using 1
  ring

noncomputable def slope (r : ℝ) := Function.update (fun t : ℝ => (extension t-extension 2)/(t-2)) 2 (exp eulerMascheroniConstant) r

lemma factor (r : ℝ) : extension r = slope r*(r-2) := by
  have h0 : extension 2=0 := by norm_num [extension]
  by_cases h : r=2
  · simp [h,h0]
  rw [slope,Function.update_of_ne h,h0,sub_zero,div_mul_cancel₀ _ (sub_ne_zero.mpr h)]

lemma small_start :
    Tendsto (fun L => sourceB L*extension (paperGap (1/100) floorRemainder L/sourceB L))
      atTop (𝓝 (exp eulerMascheroniConstant*(-(1:ℝ)/100))) := by
  have hs : ContinuousAt slope 2 := derivative_two.continuousAt_div
  have ht := hs.tendsto.comp (paper_ratio_tendsto (1/100) floorRemainder_tendsto)
  have hg := (centered_paper_gap_tendsto (1/100))
  have hh := ht.mul hg
  rw [show slope 2=exp eulerMascheroniConstant by simp [slope]] at hh
  rw [neg_div]

  apply hh.congr'
  filter_upwards [source_scale_eventually] with L hL
  change slope _ * (_-2*sourceB L) = sourceB L * extension _
  rw [factor]
  field_simp [hL.2.1.ne']
end CenteredStart

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H4 := by
  apply (CenteredStart.small_start.comp tendsto_log_atTop).congr'
  filter_upwards [Real.tendsto_log_atTop.eventually CenteredStart.source_scale_eventually,
    eventually_gt_atTop (0:ℝ)] with z hs hz
  dsimp only [Function.comp_apply]
  rw [CenteredStart.paperGap_floor_eq _ hs.1, exp_log hz]
  unfold CenteredStart.sourceB CenteredStart.sourceW CenteredStart.sourceY CenteredStart.extension
  ring_nf
