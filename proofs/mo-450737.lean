import OMAStatements.S_mo_450737
import Mathlib

open scoped BigOperators ContDiff Classical
open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace

namespace OMA.P_mo_450737

open OMA.S_mo_450737

/-- the `L^{2(m+1)}` norm -/
noncomputable def Lp (𝕜 : Type*) [RCLike 𝕜] (n m : ℕ) (y : Fin (n + 1) → 𝕜) : ℝ :=
  (∑ i, ‖y i‖ ^ (2 * (m + 1))) ^ (((2 * (m + 1) : ℕ) : ℝ)⁻¹)

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}

lemma Lp_ge (y : Fin (n + 1) → 𝕜) : ‖y‖ ≤ Lp 𝕜 n m y := by
  have h2m : 2 * (m + 1) ≠ 0 := by omega
  refine (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg
    (Finset.sum_nonneg fun i _ => by positivity) _)).2 fun i => ?_
  calc ‖y i‖ = (‖y i‖ ^ (2 * (m + 1))) ^ (((2 * (m + 1) : ℕ) : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast (norm_nonneg _) h2m).symm
    _ ≤ _ := by
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      exact Finset.single_le_sum (f := fun j => ‖y j‖ ^ (2 * (m + 1)))
        (fun j _ => by positivity) (Finset.mem_univ i)

lemma Lp_le (y : Fin (n + 1) → 𝕜) :
    Lp 𝕜 n m y ≤ ((n : ℝ) + 1) ^ (((2 * (m + 1) : ℕ) : ℝ)⁻¹) * ‖y‖ := by
  have h2m : 2 * (m + 1) ≠ 0 := by omega
  have hS : ∑ i, ‖y i‖ ^ (2 * (m + 1)) ≤ ((n : ℝ) + 1) * ‖y‖ ^ (2 * (m + 1)) := by
    calc ∑ i, ‖y i‖ ^ (2 * (m + 1)) ≤ ∑ _i : Fin (n + 1), ‖y‖ ^ (2 * (m + 1)) :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm y i) _
      _ = _ := by simp
  calc Lp 𝕜 n m y ≤ (((n : ℝ) + 1) * ‖y‖ ^ (2 * (m + 1))) ^ (((2 * (m + 1) : ℕ) : ℝ)⁻¹) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => by positivity) hS (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.pow_rpow_inv_natCast (norm_nonneg _) h2m]

lemma Lp_smul (c : 𝕜) (y : Fin (n + 1) → 𝕜) : Lp 𝕜 n m (c • y) = ‖c‖ * Lp 𝕜 n m y := by
  have h2m : 2 * (m + 1) ≠ 0 := by omega
  unfold Lp
  have : ∑ i, ‖(c • y) i‖ ^ (2 * (m + 1)) = ‖c‖ ^ (2 * (m + 1)) * ∑ i, ‖y i‖ ^ (2 * (m + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, norm_smul, mul_pow]
  rw [this, Real.mul_rpow (by positivity) (Finset.sum_nonneg fun i _ => by positivity),
    Real.pow_rpow_inv_natCast (norm_nonneg _) h2m]

lemma Lp_smooth : IsSmoothMetric 𝕜 n (Lp 𝕜 n m) := by
  refine ⟨?_, Lp_smul, ?_, ?_⟩
  · unfold Lp
    exact (continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow _).rpow_const
      fun _ => Or.inr (by positivity)
  · intro y hy
    exact lt_of_lt_of_le (norm_pos_iff.2 hy) (Lp_ge y)
  · intro y hy
    apply ContDiffAt.contDiffWithinAt
    have hsum : ContDiff ℝ ∞ (fun y : Fin (n + 1) → 𝕜 => ∑ i, ‖y i‖ ^ (2 * (m + 1))) := by
      have : (fun y : Fin (n + 1) → 𝕜 => ∑ i, ‖y i‖ ^ (2 * (m + 1))) =
          fun y => ∑ i, (‖y i‖ ^ 2) ^ (m + 1) := by
        funext y
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_mul]
      rw [this]
      exact ContDiff.sum fun i _ => ((contDiff_norm_sq 𝕜).comp (contDiff_apply ℝ 𝕜 i)).pow _
    apply hsum.contDiffAt.rpow_const_of_ne
    have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy
    have h1 := Lp_ge (m := m) y
    intro h0
    unfold Lp at h1
    rw [h0, Real.zero_rpow (by positivity)] at h1
    linarith

lemma pi_norm_eq_iSup {E : Type*} [SeminormedAddCommGroup E] (y : Fin (n + 1) → E) :
    ‖y‖ = ⨆ i, ‖y i‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (Real.iSup_nonneg fun i => norm_nonneg _)).2
      fun i => le_ciSup (f := fun i => ‖y i‖) (Finite.bddAbove_range _) i
  · exact ciSup_le fun i => norm_le_pi_norm y i

noncomputable def cst (n m : ℕ) : ℝ := ((n : ℝ) + 1) ^ (((2 * (m + 1) : ℕ) : ℝ)⁻¹)

lemma one_le_cst (n m : ℕ) : 1 ≤ cst n m :=
  Real.one_le_rpow (by have := (n.cast_nonneg : (0:ℝ) ≤ n); linarith) (by positivity)

lemma cst_pos (n m : ℕ) : 0 < cst n m := lt_of_lt_of_le one_pos (one_le_cst n m)

lemma vol_real_bounds (m : ℕ) :
    (2 * (cst n m)⁻¹) ^ (n + 1) ≤ (volume {y : Fin (n + 1) → ℝ | Lp ℝ n m y ≤ 1}).toReal ∧
    (volume {y : Fin (n + 1) → ℝ | Lp ℝ n m y ≤ 1}).toReal ≤ 2 ^ (n + 1) := by
  have hcpos := cst_pos n m
  have hsub1 : {y : Fin (n + 1) → ℝ | Lp ℝ n m y ≤ 1} ⊆ Metric.closedBall 0 1 := by
    intro y hy
    rw [mem_closedBall_zero_iff]
    exact (Lp_ge y).trans hy
  have hsub2 : Metric.closedBall (0 : Fin (n + 1) → ℝ) (cst n m)⁻¹ ⊆ {y | Lp ℝ n m y ≤ 1} := by
    intro y hy
    rw [mem_closedBall_zero_iff] at hy
    show Lp ℝ n m y ≤ 1
    calc Lp ℝ n m y ≤ cst n m * ‖y‖ := Lp_le y
      _ ≤ cst n m * (cst n m)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hcpos.ne'
  have hfin : volume (Metric.closedBall (0 : Fin (n + 1) → ℝ) 1) ≠ ⊤ :=
    measure_closedBall_lt_top.ne
  constructor
  · calc _ = (volume (Metric.closedBall (0 : Fin (n + 1) → ℝ) (cst n m)⁻¹)).toReal := by
          rw [Real.volume_pi_closedBall _ (by positivity), ENNReal.toReal_ofReal (by positivity),
            Fintype.card_fin]
      _ ≤ _ := ENNReal.toReal_mono (ne_top_of_le_ne_top hfin (measure_mono hsub1))
          (measure_mono hsub2)
  · calc _ ≤ (volume (Metric.closedBall (0 : Fin (n + 1) → ℝ) 1)).toReal :=
          ENNReal.toReal_mono hfin (measure_mono hsub1)
      _ = _ := by
          rw [Real.volume_pi_closedBall _ zero_le_one, ENNReal.toReal_ofReal (by positivity),
            Fintype.card_fin, mul_one]

lemma vol_cplx_ball (r : ℝ) (hr : 0 ≤ r) :
    (volume (Metric.closedBall (0 : Fin (n + 1) → ℂ) r)).toReal = (r ^ 2 * Real.pi) ^ (n + 1) := by
  rw [MeasureTheory.volume_pi_closedBall _ hr]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, hr]

lemma vol_cplx_bounds (m : ℕ) :
    ((cst n m)⁻¹ ^ 2 * Real.pi) ^ (n + 1) ≤
      (volume {z : Fin (n + 1) → ℂ | Lp ℂ n m z ≤ 1}).toReal ∧
    (volume {z : Fin (n + 1) → ℂ | Lp ℂ n m z ≤ 1}).toReal ≤ Real.pi ^ (n + 1) := by
  have hcpos := cst_pos n m
  have hsub1 : {z : Fin (n + 1) → ℂ | Lp ℂ n m z ≤ 1} ⊆ Metric.closedBall 0 1 := by
    intro y hy
    rw [mem_closedBall_zero_iff]
    exact (Lp_ge y).trans hy
  have hsub2 : Metric.closedBall (0 : Fin (n + 1) → ℂ) (cst n m)⁻¹ ⊆ {z | Lp ℂ n m z ≤ 1} := by
    intro y hy
    rw [mem_closedBall_zero_iff] at hy
    show Lp ℂ n m y ≤ 1
    calc Lp ℂ n m y ≤ cst n m * ‖y‖ := Lp_le y
      _ ≤ cst n m * (cst n m)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hcpos.ne'
  have hfin : volume (Metric.closedBall (0 : Fin (n + 1) → ℂ) 1) ≠ ⊤ :=
    measure_closedBall_lt_top.ne
  constructor
  · calc _ = (volume (Metric.closedBall (0 : Fin (n + 1) → ℂ) (cst n m)⁻¹)).toReal := by
          rw [vol_cplx_ball _ (by positivity)]
      _ ≤ _ := ENNReal.toReal_mono (ne_top_of_le_ne_top hfin (measure_mono hsub1))
          (measure_mono hsub2)
  · calc _ ≤ (volume (Metric.closedBall (0 : Fin (n + 1) → ℂ) 1)).toReal :=
          ENNReal.toReal_mono hfin (measure_mono hsub1)
      _ = _ := by rw [vol_cplx_ball _ zero_le_one, one_pow, one_mul]

variable {K : Type*} [Field K] [NumberField K]

lemma mulHeight_eq_metricHeight (P : Projectivization K (Fin (n + 1) → K)) :
    Projectivization.mulHeight P =
      metricHeight (K := K) (n := n) (fun _ y => ‖y‖) (fun _ z => ‖z‖) P.rep := by
  conv_lhs => rw [← Projectivization.mk_rep P]
  rw [Projectivization.mulHeight_mk, NumberField.mulHeight_eq P.rep_nonzero,
    prod_eq_prod_mul_prod]
  unfold metricHeight
  congr 2
  · refine Finset.prod_congr rfl fun w _ => ?_
    beta_reduce
    rw [mult_isReal, pow_one, pi_norm_eq_iSup]
    simp_rw [norm_embedding_of_isReal]
  · refine Finset.prod_congr rfl fun w _ => ?_
    beta_reduce
    rw [mult_isComplex, pi_norm_eq_iSup]
    simp_rw [norm_embedding_eq]

lemma metricHeight_le_mul
    (NR NR' : {w : InfinitePlace K // w.IsReal} → (Fin (n + 1) → ℝ) → ℝ)
    (NC NC' : {w : InfinitePlace K // w.IsComplex} → (Fin (n + 1) → ℂ) → ℝ)
    (a : ℝ)
    (hR0 : ∀ w y, 0 ≤ NR' w y) (hC0 : ∀ w z, 0 ≤ NC' w z)
    (hR : ∀ w y, NR' w y ≤ a * NR w y) (hC : ∀ w z, NC' w z ≤ a * NC w z)
    (x : Fin (n + 1) → K) :
    metricHeight NR' NC' x ≤
      (a ^ nrRealPlaces K * (a ^ 2) ^ nrComplexPlaces K) * metricHeight NR NC x := by
  unfold metricHeight
  have hF : 0 ≤ ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) :=
    finprod_nonneg fun v => Real.iSup_nonneg_of_nonnegHomClass _ _
  have hA : ∏ w, NR' w (fun i => embedding_of_isReal w.2 (x i)) ≤
      a ^ nrRealPlaces K * ∏ w, NR w (fun i => embedding_of_isReal w.2 (x i)) := by
    calc _ ≤ ∏ w : {w : InfinitePlace K // w.IsReal},
          a * NR w (fun i => embedding_of_isReal w.2 (x i)) :=
          Finset.prod_le_prod (fun w _ => hR0 _ _) (fun w _ => hR _ _)
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hB : ∏ w, NC' w (fun i => w.1.embedding (x i)) ^ 2 ≤
      (a ^ 2) ^ nrComplexPlaces K * ∏ w, NC w (fun i => w.1.embedding (x i)) ^ 2 := by
    calc _ ≤ ∏ w : {w : InfinitePlace K // w.IsComplex},
          a ^ 2 * NC w (fun i => w.1.embedding (x i)) ^ 2 :=
          Finset.prod_le_prod (fun w _ => by have := hC0 w (fun i => w.1.embedding (x i)); positivity)
            (fun w _ => by
              rw [← mul_pow]; exact pow_le_pow_left₀ (hC0 _ _) (hC _ _) 2)
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hA0 : 0 ≤ ∏ w, NR' w (fun i => embedding_of_isReal w.2 (x i)) :=
    Finset.prod_nonneg fun w _ => hR0 _ _
  have hB0 : 0 ≤ ∏ w, NC' w (fun i => w.1.embedding (x i)) ^ 2 :=
    Finset.prod_nonneg fun w _ => by have := hC0 w (fun i => w.1.embedding (x i)); positivity
  calc _ ≤ (a ^ nrRealPlaces K * ∏ w, NR w (fun i => embedding_of_isReal w.2 (x i))) *
        ((a ^ 2) ^ nrComplexPlaces K * ∏ w, NC w (fun i => w.1.embedding (x i)) ^ 2) *
        ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hA hB hB0 (hA0.trans hA)) hF
    _ = _ := by ring

theorem solution_main (K : Type*) [Field K] [NumberField K] (n : ℕ) (C : ℝ) (hC : 0 < C)
    (hsmooth : ∀ (NR : {w : InfinitePlace K // w.IsReal} → (Fin (n + 1) → ℝ) → ℝ)
      (NC : {w : InfinitePlace K // w.IsComplex} → (Fin (n + 1) → ℂ) → ℝ),
      (∀ w, IsSmoothMetric ℝ n (NR w)) → (∀ w, IsSmoothMetric ℂ n (NC w)) →
      Tendsto (fun B : ℝ => (metricCount K n NR NC B : ℝ) / B ^ (n + 1)) atTop
        (𝓝 (C * metricVolume NR NC))) :
    Tendsto (fun B : ℝ => (standardCount K n B : ℝ) / B ^ (n + 1)) atTop
      (𝓝 (C * 2 ^ ((n + 1) * nrRealPlaces K) * Real.pi ^ ((n + 1) * nrComplexPlaces K))) := by
  set r1 := nrRealPlaces K with hr1
  set r2 := nrComplexPlaces K with hr2
  set V0 : ℝ := (2 ^ (n + 1)) ^ r1 * (Real.pi ^ (n + 1)) ^ r2 with hV0
  have hT : C * 2 ^ ((n + 1) * r1) * Real.pi ^ ((n + 1) * r2) = C * V0 := by
    rw [hV0, pow_mul, pow_mul]; ring
  rw [hT]
  let NRm : ℕ → {w : InfinitePlace K // w.IsReal} → (Fin (n + 1) → ℝ) → ℝ :=
    fun m _ => Lp ℝ n m
  let NCm : ℕ → {w : InfinitePlace K // w.IsComplex} → (Fin (n + 1) → ℂ) → ℝ :=
    fun m _ => Lp ℂ n m
  let E : ℕ → ℝ := fun m => cst n m ^ r1 * (cst n m ^ 2) ^ r2
  let Lo : ℕ → ℝ := fun m =>
    ((2 * (cst n m)⁻¹) ^ (n + 1)) ^ r1 * (((cst n m)⁻¹ ^ 2 * Real.pi) ^ (n + 1)) ^ r2
  have hE1 : ∀ m, 1 ≤ E m := fun m =>
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_cst n m))
      (one_le_pow₀ (one_le_pow₀ (one_le_cst n m)))
  have hEpos : ∀ m, 0 < E m := fun m => lt_of_lt_of_le one_pos (hE1 m)
  have hLopos : ∀ m, 0 < Lo m := fun m => by
    have := cst_pos n m
    have := Real.pi_pos
    show 0 < ((2 * (cst n m)⁻¹) ^ (n + 1)) ^ r1 * (((cst n m)⁻¹ ^ 2 * Real.pi) ^ (n + 1)) ^ r2
    positivity
  have hlow : ∀ m (P : Projectivization K (Fin (n + 1) → K)),
      Projectivization.mulHeight P ≤ metricHeight (NRm m) (NCm m) P.rep := by
    intro m P
    have := metricHeight_le_mul (NRm m) (fun _ y => ‖y‖) (NCm m) (fun _ z => ‖z‖) 1
      (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
      (fun _ y => by simpa [NRm] using Lp_ge y) (fun _ z => by simpa [NCm] using Lp_ge z) P.rep
    rw [mulHeight_eq_metricHeight]
    simpa using this
  have hup : ∀ m (P : Projectivization K (Fin (n + 1) → K)),
      metricHeight (NRm m) (NCm m) P.rep ≤ E m * Projectivization.mulHeight P := by
    intro m P
    rw [mulHeight_eq_metricHeight]
    exact metricHeight_le_mul (fun _ y => ‖y‖) (NRm m) (fun _ z => ‖z‖) (NCm m) (cst n m)
      (fun _ y => (norm_nonneg _).trans (Lp_ge y)) (fun _ z => (norm_nonneg _).trans (Lp_ge z))
      (fun _ y => Lp_le y) (fun _ z => Lp_le z) P.rep
  have hV : ∀ m, Lo m ≤ metricVolume (NRm m) (NCm m) ∧ metricVolume (NRm m) (NCm m) ≤ V0 := by
    intro m
    obtain ⟨h1, h2⟩ := vol_real_bounds (n := n) m
    obtain ⟨h3, h4⟩ := vol_cplx_bounds (n := n) m
    have hc := cst_pos n m
    have hpi := Real.pi_pos
    have h0 : 0 ≤ (2 * (cst n m)⁻¹) ^ (n + 1) := by positivity
    have h0' : 0 ≤ ((cst n m)⁻¹ ^ 2 * Real.pi) ^ (n + 1) := by positivity
    simp only [metricVolume, NRm, NCm, Finset.prod_const, Finset.card_univ]
    constructor
    · exact mul_le_mul (pow_le_pow_left₀ h0 h1 _) (pow_le_pow_left₀ h0' h3 _)
        (pow_nonneg h0' _) (pow_nonneg (h0.trans h1) _)
    · exact mul_le_mul (pow_le_pow_left₀ (h0.trans h1) h2 _) (pow_le_pow_left₀ (h0'.trans h3) h4 _)
        (pow_nonneg (h0'.trans h3) _) (by positivity)
  have hc : Tendsto (fun m => cst n m) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ => 2 * (m + 1)) atTop atTop :=
      Filter.tendsto_atTop_atTop.2 fun b => ⟨b, fun a ha => by omega⟩
    have h2 : Tendsto (fun m : ℕ => (((2 * (m + 1) : ℕ) : ℝ))) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp h1
    have he := tendsto_inv_atTop_zero.comp h2
    have := ((Real.continuousAt_const_rpow (a := (n : ℝ) + 1) (b := 0)
      (by positivity)).tendsto).comp he
    rw [Real.rpow_zero] at this
    exact this
  have hci : Tendsto (fun m => (cst n m)⁻¹) atTop (𝓝 1) := by
    simpa using hc.inv₀ one_ne_zero
  have hLo : Tendsto (fun m => C * Lo m) atTop (𝓝 (C * V0)) := by
    have := (tendsto_const_nhds (x := C)).mul
      (((((tendsto_const_nhds (x := (2:ℝ))).mul hci).pow (n + 1)).pow r1).mul
        ((((hci.pow 2).mul (tendsto_const_nhds (x := Real.pi))).pow (n + 1)).pow r2))
    simpa [Lo, hV0] using this
  have hUp : Tendsto (fun m => E m ^ (n + 1) * (C * V0)) atTop (𝓝 (C * V0)) := by
    have hE : Tendsto E atTop (𝓝 1) := by
      simpa using (hc.pow r1).mul ((hc.pow 2).pow r2)
    simpa using (hE.pow (n + 1)).mul_const (C * V0)
  have hg : ∀ m, Tendsto (fun B : ℝ => (metricCount K n (NRm m) (NCm m) (E m * B) : ℝ) /
      (E m * B) ^ (n + 1)) atTop (𝓝 (C * metricVolume (NRm m) (NCm m))) := fun m =>
    (hsmooth (NRm m) (NCm m) (fun _ => Lp_smooth) (fun _ => Lp_smooth)).comp
      (tendsto_id.const_mul_atTop (hEpos m))
  have hfin : ∀ m, ∀ᶠ B in atTop, {P : Projectivization K (Fin (n + 1) → K) |
      metricHeight (NRm m) (NCm m) P.rep ≤ E m * B}.Finite := by
    intro m
    have hpos : 0 < C * metricVolume (NRm m) (NCm m) :=
      mul_pos hC (lt_of_lt_of_le (hLopos m) (hV m).1)
    filter_upwards [(tendsto_order.1 (hg m)).1 0 hpos] with B hB
    apply Set.finite_of_ncard_ne_zero
    intro h0
    have h0' : metricCount K n (NRm m) (NCm m) (E m * B) = 0 := h0
    rw [h0'] at hB
    simp at hB
  have hsub' : ∀ m (B : ℝ), {P : Projectivization K (Fin (n + 1) → K) |
      Projectivization.mulHeight P ≤ B} ⊆
        {P | metricHeight (NRm m) (NCm m) P.rep ≤ E m * B} := fun m B P hP =>
    (hup m P).trans (mul_le_mul_of_nonneg_left hP (hEpos m).le)
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨m, hm⟩ := (hLo.eventually (lt_mem_nhds ha)).exists
    have hlim := hsmooth (NRm m) (NCm m) (fun _ => Lp_smooth) (fun _ => Lp_smooth)
    have hCV : C * Lo m ≤ C * metricVolume (NRm m) (NCm m) :=
      mul_le_mul_of_nonneg_left (hV m).1 hC.le
    filter_upwards [(tendsto_order.1 hlim).1 a (lt_of_lt_of_le hm hCV), hfin m,
      eventually_gt_atTop 0] with B h1 h2 h3
    have hsub : {P : Projectivization K (Fin (n + 1) → K) |
        metricHeight (NRm m) (NCm m) P.rep ≤ B} ⊆ {P | Projectivization.mulHeight P ≤ B} :=
      fun P hP => (hlow m P).trans hP
    have hcnt : (metricCount K n (NRm m) (NCm m) B : ℝ) ≤ standardCount K n B := by
      exact_mod_cast Set.ncard_le_ncard hsub (h2.subset (hsub' m B))
    calc a < _ := h1
      _ ≤ _ := by gcongr
  · obtain ⟨m, hm⟩ := (hUp.eventually (gt_mem_nhds hb)).exists
    have hEm := hEpos m
    have hlt : E m ^ (n + 1) * (C * metricVolume (NRm m) (NCm m)) < b :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hV m).2 hC.le)
        (pow_pos hEm _).le) hm
    filter_upwards [(tendsto_order.1 ((hg m).const_mul (E m ^ (n + 1)))).2 b hlt, hfin m,
      eventually_gt_atTop 0] with B h1 h2 h3
    have hcnt : (standardCount K n B : ℝ) ≤ metricCount K n (NRm m) (NCm m) (E m * B) := by
      exact_mod_cast Set.ncard_le_ncard (hsub' m B) h2
    calc (standardCount K n B : ℝ) / B ^ (n + 1)
        ≤ (metricCount K n (NRm m) (NCm m) (E m * B) : ℝ) / B ^ (n + 1) := by gcongr
      _ = E m ^ (n + 1) * ((metricCount K n (NRm m) (NCm m) (E m * B) : ℝ) /
          (E m * B) ^ (n + 1)) := by
          rw [mul_pow (E m) B, ← div_div, mul_div_assoc', mul_div_assoc',
            mul_div_cancel_left₀ _ (pow_pos hEm _).ne']
      _ < b := h1

end OMA.P_mo_450737

theorem OMA.solution : type_of% @OMA.S_mo_450737.main :=
  OMA.P_mo_450737.solution_main
