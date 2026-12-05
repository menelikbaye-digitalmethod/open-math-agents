import OMAStatements.S_mo_66206

namespace FourierSets
open MeasureTheory Filter Set AddCircle
open scoped ENNReal

noncomputable def moment (S : Set UnitAddCircle) (n : ℤ) : ℂ :=
  ∫ t in S, fourier n t

noncomputable def energy (S : Set UnitAddCircle) (n : ℤ) : ℝ := ‖moment S n‖ ^ 2

lemma mass_zero (S : Set UnitAddCircle) : energy S 0 = (volume.real S)^2 := by
  simp [energy, moment, fourier_zero, -fourier_apply, Real.norm_of_nonneg measureReal_nonneg]

lemma energy_sum {S : Set UnitAddCircle} (hS : MeasurableSet S) :
    HasSum (energy S) (volume.real S) := by
  classical
  let f : UnitAddCircle → ℂ := S.indicator (fun _ => 1)
  have hv : (haarAddCircle : Measure UnitAddCircle) = volume := by
    simp [volume_eq_smul_haarAddCircle]
  have hf : MemLp f 2 haarAddCircle := memLp_indicator_const _ hS _ (Or.inr (measure_ne_top _ _))
  have hcoef (n : ℤ) : fourierCoeff (hf.toLp f) n = moment S (-n) := by
    rw [fourierCoeff_congr_ae hf.coeFn_toLp, fourierCoeff, moment, hv, ← integral_indicator hS]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t ∈ S <;> simp [f, ht, -fourier_apply]
  have hnorm : (∫ t, ‖hf.toLp f t‖^2 ∂haarAddCircle) = volume.real S := by
    calc
      _ = ∫ t, S.indicator (fun _ => (1 : ℝ)) t ∂haarAddCircle := by
        apply integral_congr_ae
        filter_upwards [hf.coeFn_toLp] with t ht
        rw [ht]
        by_cases h : t ∈ S <;> simp [f,h]
      _ = _ := by rw [hv, integral_indicator_const _ hS]; simp
  have h := hasSum_sq_fourierCoeff (hf.toLp f)
  simp only [hcoef, hnorm] at h
  exact (Equiv.neg ℤ).hasSum_iff.mp h

def comb (K : ℕ) (d : ℝ) : Set UnitAddCircle :=
  (fun x => (2*K.factorial) • x) ⁻¹' Metric.closedBall 0 (d/2)

lemma comb_meas (K : ℕ) (d : ℝ) : MeasurableSet (comb K d) :=
  (continuous_nsmul (2*K.factorial)).measurable Metric.isClosed_closedBall.measurableSet

lemma comb_mass (K : ℕ) {d : ℝ} (hd : d ≤ 1) :
    volume (comb K d) = ENNReal.ofReal d := by
  have hm : 1 < 2*K.factorial := by have := K.factorial_pos; omega
  rw [comb, (ergodic_nsmul hm).toMeasurePreserving.measure_preimage
    Metric.isClosed_closedBall.measurableSet.nullMeasurableSet, volume_closedBall]
  congr 1
  rw [show 2*(d/2) = d by ring, min_eq_right hd]

set_option maxHeartbeats 800000 in
lemma comb_low (K : ℕ) (d : ℝ) {n : ℤ} (hn : n ≠ 0) (hk : n.natAbs ≤ K) :
    moment (comb K d) n = 0 := by
  classical
  let t : UnitAddCircle := ((1 / 2 / (n : ℝ) : ℝ) : UnitAddCircle)
  have hdiv : n ∣ (K.factorial : ℤ) := by
    rw [← Int.natAbs_dvd_natAbs]
    simpa using Nat.dvd_factorial (Int.natAbs_pos.mpr hn) hk
  obtain ⟨j,hj⟩ := hdiv
  have hreal : (K.factorial : ℝ) = (n : ℝ)*j := by exact_mod_cast hj
  have hshift : (2*K.factorial) • t = 0 := by
    change (2*K.factorial) • ((1 / 2 / (n : ℝ) : ℝ) : UnitAddCircle) = 0
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    push_cast
    rw [hreal]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [show (2*((n : ℝ)*j))*(1/2/n) = j by field_simp]
    exact (AddCircle.coe_eq_zero_iff _).mpr ⟨j, by simp⟩
  have hmem (x : UnitAddCircle) : x + t ∈ comb K d ↔ x ∈ comb K d := by
    unfold comb
    simp only [Set.mem_preimage, smul_add, hshift, add_zero]
  rw [moment, ← integral_indicator (comb_meas K d)]
  apply integral_eq_zero_of_add_right_eq_neg (g := t)
  intro x
  by_cases hx : x ∈ comb K d
  · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem ((hmem _).mpr hx)]
    exact fourier_add_half_inv_index hn zero_lt_one x
  · simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (hmem x).mp hx), neg_zero]

lemma lower_bound (α : ℕ → ℝ) (hα : ∀ n, 1 ≤ α n) (hm : Monotone α)
    (E : Set UnitAddCircle) (hE : MeasurableSet E) (he : volume.real E ≤ 1/4)
    (hsum : Summable (fun n : ℤ => energy E n * α n.natAbs))
    (K : ℕ) {d : ℝ} (hd : 0 ≤ d) (hd1 : d ≤ 1) (hsub : comb K d ⊆ E) :
    α K * (d/2) ≤ ∑' n : ℤ, energy E n * α n.natAbs := by
  let S := comb K d
  let F := E \ S
  have hS := comb_meas K d
  have hF : MeasurableSet F := hE.diff hS
  have hvol : volume.real S = d := by
    rw [Measure.real, comb_mass K hd1, ENNReal.toReal_ofReal hd]
  have hdif : volume.real F = volume.real E - d :=
    (measureReal_sdiff hsub hS).trans (by rw [hvol])
  let D (n : ℤ) := energy E n - energy F n
  have hds : HasSum D d := by
    have h := (energy_sum hE).sub (energy_sum hF)
    rwa [hdif, sub_sub_cancel] at h
  have hlow {n : ℤ} (hn : n ≠ 0) (hk : n.natAbs ≤ K) : D n = 0 := by
    have hint : Integrable (fourier n : C(UnitAddCircle,ℂ)) volume :=
      (fourier n).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have heq : moment F n = moment E n := by
      change (∫ t in E \ S, fourier n t) = _
      rw [setIntegral_sdiff hS hint.integrableOn hsub, ← moment, ← moment, comb_low K d hn hk,
        sub_zero]
    simp [D, energy, heq]
  let c := D 0
  have hc : c = (volume.real E)^2 - (volume.real E - d)^2 := by
    simp only [c, D, mass_zero, hdif]
  have hsum' := (hds.sub (hasSum_ite_eq (0 : ℤ) c)).mul_left (α K)
  have hnon i : 0 ≤ α i := le_trans zero_le_one (hα i)
  have hg (n : ℤ) : α K * (D n - (if n = 0 then c else 0)) ≤ energy E n * α n.natAbs := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [ite_true, c, sub_self, mul_zero]
      exact mul_nonneg (sq_nonneg _) (hnon _)
    · simp only [if_neg hn, sub_zero]
      rcases le_total K n.natAbs with hk | hk
      · calc
          _ ≤ α K * energy E n := mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (hnon _)
          _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hm hk) (sq_nonneg _)
      · rw [hlow hn hk, mul_zero]
        exact mul_nonneg (sq_nonneg _) (hnon _)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (hnon _)) (hasSum_le hg hsum' hsum.hasSum)
  rw [hc]
  nlinarith [mul_nonneg hd (sub_nonneg.mpr he), sq_nonneg d]

end FourierSets

open MeasureTheory FourierSets Filter

theorem OMA.solution : type_of% @OMA.S_mo_66206.main := by
  classical
  intro α hα hm hlim
  let d (k : ℕ) : ℝ := (1/4) / 2 / 2^k
  have hd (k : ℕ) : 0 < d k := by dsimp [d]; positivity
  have hsum : HasSum d (1/4) := hasSum_geometric_two' _
  have hsmall (k : ℕ) : d k ≤ 1 := le_trans
    (hsum.summable.le_tsum k (fun i _ => (hd i).le)) (by rw [hsum.tsum_eq]; norm_num)
  have hchoose (k : ℕ) : ∃ K, 2*(k+1 : ℝ) / d k ≤ α K :=
    (tendsto_atTop.mp hlim _).exists
  choose K hK using hchoose
  let E := ⋃ k : ℕ, comb (K k) (d k)
  have hE : MeasurableSet E := MeasurableSet.iUnion (fun k => comb_meas _ _)
  have hmass : volume E ≤ ENNReal.ofReal (1/4) := by
    calc
      _ ≤ _ := measure_iUnion_le (fun k => comb (K k) (d k))
      _ = ∑' k, ENNReal.ofReal (d k) := tsum_congr (fun k => comb_mass _ (hsmall k))
      _ = _ := by rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (hd k).le) hsum.summable,
                  hsum.tsum_eq]
  have he : volume.real E ≤ 1/4 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
    rwa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1/4)] at h
  refine ⟨E,hE,?_⟩
  intro hf
  change Summable (fun n : ℤ => energy E n * α n.natAbs) at hf
  obtain ⟨k,hk⟩ := exists_nat_gt (∑' n : ℤ, energy E n * α n.natAbs)
  have hb := lower_bound α hα hm E hE he hf (K k) (hd k).le (hsmall k)
    (Set.subset_iUnion (fun i => comb (K i) (d i)) k)
  have hh := (div_le_iff₀ (hd k)).mp (hK k)
  linarith
