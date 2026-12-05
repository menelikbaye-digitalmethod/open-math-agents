import OMAStatements.S_mo_489275
import Mathlib

open MeasureTheory Set Filter Topology

namespace OMA_mo_489275

private noncomputable def t (k : ℕ) : ℝ := (4 : ℝ) ^ (2 ^ k)

private lemma t_zero : t 0 = 4 := by simp [t]

private lemma t_succ (k : ℕ) : t (k + 1) = (t k) ^ 2 := by
  simp only [t, pow_succ, pow_mul]

private lemma four_le_t (k : ℕ) : 4 ≤ t k := by
  induction k with
  | zero => simp [t]
  | succ k ih =>
    rw [t_succ]
    nlinarith

private lemma t_pos (k : ℕ) : 0 < t k := by linarith [four_le_t k]

private lemma t_strictMono : StrictMono t := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [t_succ]
  nlinarith [four_le_t k]

private lemma t_add_quarter_lt_succ (k : ℕ) : t k + 1 / 4 < t (k + 1) := by
  rw [t_succ]
  nlinarith [four_le_t k]

private noncomputable def w (k : ℕ) : ℝ := (t k)⁻¹ ^ 2

private lemma w_pos (k : ℕ) : 0 < w k :=
  pow_pos (inv_pos.mpr (t_pos k)) 2

private lemma w_succ (k : ℕ) : w (k + 1) = w k / (t k) ^ 2 := by
  unfold w
  rw [t_succ]
  have ht : t k ≠ 0 := (t_pos k).ne'
  field_simp

private lemma w_succ_mul_t_succ (k : ℕ) : w (k + 1) * t (k + 1) = w k := by
  rw [w_succ, t_succ]
  have ht : t k ≠ 0 := (t_pos k).ne'
  field_simp

private lemma w_le_geom (k : ℕ) : w k ≤ (1 / 16 : ℝ) ^ (k + 1) := by
  induction k with
  | zero =>
    unfold w; rw [t_zero]; norm_num
  | succ k ih =>
    rw [w_succ, pow_succ (1 / 16 : ℝ) (k + 1)]
    have h16 : (16 : ℝ) ≤ (t k) ^ 2 := by nlinarith [four_le_t k]
    have hdiv : w k / (t k) ^ 2 ≤ w k / 16 :=
      div_le_div_of_nonneg_left (w_pos k).le (by norm_num) h16
    linarith

private lemma summable_w : Summable w := by
  refine Summable.of_nonneg_of_le (fun k => (w_pos k).le) w_le_geom ?_
  have h1 : Summable (fun k : ℕ => (1 / 16 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  simpa [pow_succ] using h1.mul_right (1 / 16 : ℝ)

private noncomputable def Z : ℝ := ∑' k : ℕ, w k

private lemma Z_pos : 0 < Z := by
  have h0 : w 0 ≤ Z :=
    summable_w.le_tsum 0 (fun k _ => (w_pos k).le)
  linarith [w_pos 0]

private noncomputable def p (k : ℕ) : ℝ := w k / Z

private lemma p_pos (k : ℕ) : 0 < p k := div_pos (w_pos k) Z_pos

private lemma p_succ (k : ℕ) : p (k + 1) = p k / (t k) ^ 2 := by
  unfold p; rw [w_succ, div_right_comm]

private lemma p_succ_mul_t_succ (k : ℕ) : p (k + 1) * t (k + 1) = p k := by
  unfold p; rw [div_mul_eq_mul_div, w_succ_mul_t_succ]

private lemma summable_p : Summable p := summable_w.div_const Z

private lemma tsum_p : ∑' k : ℕ, p k = 1 := by
  unfold p
  rw [tsum_div_const]
  exact div_self Z_pos.ne'

private lemma p_shift_le (m j : ℕ) : p (m + j) ≤ p m * (1 / 16 : ℝ) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show m + (j + 1) = (m + j) + 1 by omega, p_succ, pow_succ (1 / 16 : ℝ) j]
    have h16 : (16 : ℝ) ≤ (t (m + j)) ^ 2 := by nlinarith [four_le_t (m + j)]
    have h1 : p (m + j) / (t (m + j)) ^ 2 ≤ p (m + j) / 16 :=
      div_le_div_of_nonneg_left (p_pos _).le (by norm_num) h16
    linarith

private noncomputable def Iblk (k : ℕ) : Set ℝ := Set.Icc (t k) (t k + 1 / 4)

private noncomputable def μ (k : ℕ) : Measure ℝ :=
  ENNReal.ofReal (4 * p k) • volume.restrict (Iblk k)

private noncomputable def P : Measure ℝ := Measure.sum μ

private lemma μ_univ (k : ℕ) : μ k Set.univ = ENNReal.ofReal (p k) := by
  simp only [μ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Iblk,
    Real.volume_Icc]
  have hsub : t k + 1 / 4 - t k = 1 / 4 := by ring
  rw [hsub, ← ENNReal.ofReal_mul (by linarith [p_pos k])]
  congr 1; ring

private lemma P_isProbability : IsProbabilityMeasure P := by
  constructor
  rw [P, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [μ_univ]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (p_pos k).le) summable_p, tsum_p, ENNReal.ofReal_one]

private lemma P_nullSingleton : NullSingletonClass P := by
  constructor
  intro x
  rw [P, Measure.sum_apply _ (measurableSet_singleton x)]
  have h0 : ∀ k, μ k {x} = 0 := fun k => by
    simp only [μ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton x)]
    have hsub : {x} ∩ Iblk k ⊆ {x} := Set.inter_subset_left
    have hv : volume ({x} ∩ Iblk k) = 0 :=
      measure_mono_null hsub (Real.volume_singleton)
    rw [hv, mul_zero]
  simp [h0]

private lemma P_ae_pos : ∀ᵐ x ∂P, 0 < x := by
  have heq : {a : ℝ | ¬ 0 < a} = Set.Iic 0 := by ext x; simp [not_lt]
  rw [ae_iff, heq, P, Measure.sum_apply _ measurableSet_Iic]
  have h1 : ∀ k, μ k (Set.Iic 0) = 0 := fun k => by
    simp only [μ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Iic]
    have hempty : Set.Iic (0 : ℝ) ∩ Iblk k = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Iblk, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hle hlo _
      linarith [four_le_t k]
    rw [hempty, measure_empty, mul_zero]
  simp [h1]

private lemma P_unbounded (b : ℝ) : 0 < P (Set.Ioi b) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, b < t k := by
    refine ⟨Nat.ceil (max b 0) + 1, ?_⟩
    have h2 : ∀ n : ℕ, (n : ℝ) ≤ (4 : ℝ) ^ (2 ^ n) := fun n => by
      have hlt : n < 4 ^ (2 ^ n) := lt_trans (Nat.lt_two_pow_self) (by
        have h1 : 2 ^ n < 2 ^ (2 ^ n) := Nat.lt_two_pow_self
        have h3 : 2 ^ (2 ^ n) ≤ 4 ^ (2 ^ n) := Nat.pow_le_pow_left (by norm_num) _
        omega)
      exact_mod_cast hlt.le
    have hpow : ((Nat.ceil (max b 0) + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ (2 ^ (Nat.ceil (max b 0) + 1)) :=
      h2 (Nat.ceil (max b 0) + 1)
    have hle : b ≤ (Nat.ceil (max b 0) : ℝ) := le_trans (le_max_left b 0) (Nat.le_ceil _)
    dsimp only [t]
    push_cast at hpow
    linarith
  have hsub : Iblk k ⊆ Set.Ioi b := fun x hx => lt_of_lt_of_le hk hx.1
  have hge : μ k (Set.Ioi b) ≤ P (Set.Ioi b) := Measure.le_sum μ k (Set.Ioi b)
  have hμk : μ k (Set.Ioi b) = ENNReal.ofReal (p k) := by
    rw [← μ_univ k]
    simp only [μ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioi,
      Measure.restrict_apply_univ, Set.inter_eq_right.mpr hsub]
  rw [hμk] at hge
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (p_pos k)) hge

private lemma integral_id_μ (k : ℕ) :
    ∫ x, x ∂(μ k) = p k * (t k + 1 / 8) := by
  simp only [μ, integral_smul_measure, ENNReal.toReal_ofReal (by linarith [p_pos k] : 0 ≤ 4 * p k),
    smul_eq_mul, Iblk]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  rw [integral_id]
  ring

private lemma integrable_id_μ (k : ℕ) : Integrable (fun x : ℝ => x) (μ k) := by
  have h1 : IntegrableOn (fun x : ℝ => x) (Iblk k) volume :=
    continuousOn_id.integrableOn_Icc
  exact h1.smul_measure ENNReal.ofReal_ne_top

private lemma ae_mem_Iblk (k : ℕ) : ∀ᵐ x ∂(μ k), x ∈ Iblk k := by
  rw [ae_iff, μ, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (show MeasurableSet {a : ℝ | a ∉ Iblk k} from measurableSet_Icc.compl)]
  have hempty : {a : ℝ | a ∉ Iblk k} ∩ Iblk k = ∅ := by ext x; simp
  rw [hempty, measure_empty, mul_zero]

private lemma summable_p_mul_t_shift :
    Summable (fun k : ℕ => p k * (t k + 1 / 8)) := by
  have hle : ∀ k : ℕ, p (k + 1) * (t (k + 1) + 1 / 8) ≤ 2 * p k := fun k => by
    have h1 : t (k + 1) + 1 / 8 ≤ 2 * t (k + 1) := by linarith [four_le_t (k + 1)]
    have h2 : p (k + 1) * (t (k + 1) + 1 / 8) ≤ p (k + 1) * (2 * t (k + 1)) :=
      mul_le_mul_of_nonneg_left h1 (p_pos _).le
    linarith [p_succ_mul_t_succ k]
  have hshift : Summable (fun k : ℕ => p (k + 1) * (t (k + 1) + 1 / 8)) :=
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg (p_pos _).le (by linarith [four_le_t (k + 1)])) hle (summable_p.mul_left 2)
  exact (summable_nat_add_iff 1).mp hshift

private lemma integrable_id_P : Integrable (fun x : ℝ => x) P := by
  rw [P, MeasureTheory.integrable_sum_measure_iff]
  refine ⟨integrable_id_μ, ?_⟩
  refine summable_p_mul_t_shift.congr fun k => ?_
  rw [← integral_id_μ k]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [ae_mem_Iblk k] with x hx
  rw [Real.norm_of_nonneg (by linarith [hx.1, four_le_t k])]

private lemma integrable_rpow_P :
    Integrable (fun x : ℝ => |x| ^ ((1 : ℝ) + 1 / 2)) P := by
  rw [P, MeasureTheory.integrable_sum_measure_iff]
  have hcont : Continuous (fun x : ℝ => |x| ^ ((1 : ℝ) + 1 / 2)) := by
    refine Continuous.rpow_const continuous_abs fun _ => Or.inr (by norm_num)
  refine ⟨fun k => (hcont.continuousOn.integrableOn_Icc).smul_measure ENNReal.ofReal_ne_top, ?_⟩
  have hbound : ∀ k : ℕ, ∫ x, ‖|x| ^ ((1 : ℝ) + 1 / 2)‖ ∂(μ k) ≤ (8 / Z) * (1 / 2 : ℝ) ^ k := by
    intro k
    set u : ℝ := (2 : ℝ) ^ (2 ^ k)
    have hu_pos : 0 < u := by positivity
    have ht_eq : t k = u ^ 2 := by
      dsimp only [t, u]
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have hu_ge : (2 : ℝ) ^ k ≤ u := by
      dsimp only [u]
      exact pow_le_pow_right₀ (by norm_num) (Nat.lt_two_pow_self.le)
    have hpt : ∀ x ∈ Iblk k, ‖|x| ^ ((1 : ℝ) + 1 / 2)‖ ≤ 8 * u ^ 3 := by
      intro x hx
      have hx_pos : 0 ≤ x := by linarith [hx.1, four_le_t k]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _), abs_of_nonneg hx_pos]
      have hx_le : x ≤ (2 * u) ^ 2 := by
        have h1 : x ≤ t k + 1 / 4 := hx.2
        have h2 : t k + 1 / 4 ≤ 4 * u ^ 2 := by rw [ht_eq]; nlinarith [four_le_t k]
        linarith
      calc x ^ ((1 : ℝ) + 1 / 2)
          ≤ ((2 * u) ^ 2) ^ ((1 : ℝ) + 1 / 2) :=
            Real.rpow_le_rpow hx_pos hx_le (by norm_num)
        _ = (2 * u) ^ ((2 : ℝ) * ((1 : ℝ) + 1 / 2)) := by
            rw [← Real.rpow_natCast (2 * u) 2, ← Real.rpow_mul (by positivity)]
            norm_num
        _ = (2 * u) ^ (3 : ℕ) := by norm_num
        _ = 8 * u ^ 3 := by ring
    have hint_le : ∫ x, ‖|x| ^ ((1 : ℝ) + 1 / 2)‖ ∂(μ k) ≤
        ∫ _x, (8 * u ^ 3) ∂(μ k) := by
      have h1 : Integrable (fun x : ℝ => ‖|x| ^ ((1 : ℝ) + 1 / 2)‖) (μ k) :=
        ((hcont.continuousOn.integrableOn_Icc).smul_measure ENNReal.ofReal_ne_top).norm
      have h2 : Integrable (fun _x : ℝ => 8 * u ^ 3) (μ k) := by
        haveI : IsFiniteMeasure (μ k) := ⟨by rw [μ_univ]; exact ENNReal.ofReal_lt_top⟩
        exact integrable_const _
      refine MeasureTheory.integral_mono_ae h1 h2 ?_
      filter_upwards [ae_mem_Iblk k] with x hx
      exact hpt x hx
    have hconst : ∫ _x, (8 * u ^ 3) ∂(μ k) = p k * (8 * u ^ 3) := by
      rw [MeasureTheory.integral_const, Measure.real_def, μ_univ,
        ENNReal.toReal_ofReal (p_pos k).le, smul_eq_mul]
    rw [hconst] at hint_le
    have hpk_val : p k * (8 * u ^ 3) = (8 / Z) / u := by
      unfold p w
      rw [ht_eq]
      have hu0 : u ≠ 0 := hu_pos.ne'
      have hZ0 : Z ≠ 0 := Z_pos.ne'
      field_simp
    rw [hpk_val] at hint_le
    have hdiv_le : (8 / Z) / u ≤ (8 / Z) / (2 : ℝ) ^ k :=
      div_le_div_of_nonneg_left (div_nonneg (by norm_num) Z_pos.le) (by positivity) hu_ge
    have hpow_eq : (8 / Z) / (2 : ℝ) ^ k = (8 / Z) * (1 / 2 : ℝ) ^ k := by
      rw [one_div, inv_pow, div_eq_mul_inv]
    linarith
  refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) hbound ?_
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (8 / Z)

private lemma tail_ratio_bounds (m : ℕ) :
    t m + 1 / 4 <
      (∑' j : ℕ, p (m + j) * (t (m + j) + 1 / 8)) / (∑' j : ℕ, p (m + j)) ∧
    (∑' j : ℕ, p (m + j) * (t (m + j) + 1 / 8)) / (∑' j : ℕ, p (m + j)) <
      t (m + 1) := by
  have hs_p : Summable (fun j : ℕ => p (m + j)) := by
    simpa only [add_comm] using (summable_nat_add_iff m).mpr summable_p
  have hs_e : Summable (fun j : ℕ => p (m + j) * (t (m + j) + 1 / 8)) := by
    simpa only [add_comm] using (summable_nat_add_iff m).mpr summable_p_mul_t_shift
  set S := ∑' j : ℕ, p (m + j)
  set E := ∑' j : ℕ, p (m + j) * (t (m + j) + 1 / 8)
  have hS_ge : p m ≤ S := by
    have h := hs_p.le_tsum 0 (fun j _ => (p_pos _).le)
    simpa using h
  have hS_pos : 0 < S := lt_of_lt_of_le (p_pos m) hS_ge
  have hS_upper : S ≤ p m * (1 + 2 / (t m) ^ 2) := by
    have hsplit : S = p m + ∑' j : ℕ, p (m + 1 + j) := by
      have h := hs_p.tsum_eq_zero_add
      simpa [add_assoc, add_comm 1] using h
    have htail_le : ∑' j : ℕ, p (m + 1 + j) ≤ 2 * p (m + 1) := by
      have hs1 : Summable (fun j : ℕ => p (m + 1 + j)) := by
        simpa only [add_comm] using (summable_nat_add_iff (m + 1)).mpr summable_p
      have hgeom : Summable (fun j : ℕ => p (m + 1) * (1 / 16 : ℝ) ^ j) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have h1 : ∑' j : ℕ, p (m + 1 + j) ≤ ∑' j : ℕ, p (m + 1) * (1 / 16 : ℝ) ^ j :=
        hs1.tsum_le_tsum (fun j => p_shift_le (m + 1) j) hgeom
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h1
      have h1615 : (1 - (1 / 16 : ℝ))⁻¹ ≤ 2 := by norm_num
      nlinarith [p_pos (m + 1)]
    have hp1 : p (m + 1) = p m / (t m) ^ 2 := p_succ m
    rw [hsplit]
    calc p m + ∑' j : ℕ, p (m + 1 + j)
        ≤ p m + 2 * (p m / (t m) ^ 2) := by linarith [hp1, htail_le]
      _ = p m * (1 + 2 / (t m) ^ 2) := by ring
  have hE_lower : p m * (t m + 1) ≤ E := by
    have hsum2 : ∑ j ∈ ({0, 1} : Finset ℕ), p (m + j) * (t (m + j) + 1 / 8) ≤ E :=
      hs_e.sum_le_tsum {0, 1} (fun j _ => mul_nonneg (p_pos _).le (by linarith [four_le_t (m + j)]))
    simp only [Finset.sum_pair (show (0 : ℕ) ≠ 1 by decide), add_zero] at hsum2
    have hpm1 : p (m + 1) * t (m + 1) = p m := p_succ_mul_t_succ m
    nlinarith [p_pos m, p_pos (m + 1)]
  have hE_upper : E ≤ p m * (t m + 1 / 8) + 2 * S := by
    have hsplit : E = p m * (t m + 1 / 8) + ∑' j : ℕ, p (m + 1 + j) * (t (m + 1 + j) + 1 / 8) := by
      have h := hs_e.tsum_eq_zero_add
      simpa [E, add_assoc, add_comm 1] using h
    have htail : ∑' j : ℕ, p (m + 1 + j) * (t (m + 1 + j) + 1 / 8) ≤ 2 * S := by
      have hs1 : Summable (fun j : ℕ => p (m + 1 + j) * (t (m + 1 + j) + 1 / 8)) := by
        simpa only [add_comm] using (summable_nat_add_iff (m + 1)).mpr summable_p_mul_t_shift
      have hpt : ∀ j : ℕ, p (m + 1 + j) * (t (m + 1 + j) + 1 / 8) ≤ 2 * p (m + j) := fun j => by
        rw [show m + 1 + j = (m + j) + 1 by omega]
        have h1 : t ((m + j) + 1) + 1 / 8 ≤ 2 * t ((m + j) + 1) := by
          linarith [four_le_t ((m + j) + 1)]
        have h2 : p ((m + j) + 1) * (t ((m + j) + 1) + 1 / 8) ≤
            p ((m + j) + 1) * (2 * t ((m + j) + 1)) :=
          mul_le_mul_of_nonneg_left h1 (p_pos _).le
        linarith [p_succ_mul_t_succ (m + j)]
      calc ∑' j : ℕ, p (m + 1 + j) * (t (m + 1 + j) + 1 / 8)
          ≤ ∑' j : ℕ, 2 * p (m + j) := hs1.tsum_le_tsum hpt (hs_p.mul_left 2)
        _ = 2 * S := tsum_mul_left
    linarith
  constructor
  · rw [lt_div_iff₀ hS_pos]
    have htm : 4 ≤ t m := four_le_t m
    have hinv_le : (2 : ℝ) / (t m) ^ 2 ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hprod_lt : (t m + 1 / 4) * (1 + 2 / (t m) ^ 2) < t m + 1 := by
      have h2t : 2 / t m ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (t_pos m) (by norm_num)]; linarith
      have h12 : 1 / (2 * (t m) ^ 2) ≤ 1 / 32 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      have hexp : (t m + 1 / 4) * (1 + 2 / (t m) ^ 2) =
          t m + 1 / 4 + 2 / t m + 1 / (2 * (t m) ^ 2) := by
        have hne : t m ≠ 0 := (t_pos m).ne'
        field_simp; ring
      linarith
    have h1 : (t m + 1 / 4) * S ≤ (t m + 1 / 4) * (p m * (1 + 2 / (t m) ^ 2)) :=
      mul_le_mul_of_nonneg_left hS_upper (by linarith)
    have h2 : (t m + 1 / 4) * (p m * (1 + 2 / (t m) ^ 2)) < p m * (t m + 1) := by
      nlinarith [p_pos m]
    linarith
  · rw [div_lt_iff₀ hS_pos, t_succ]
    have htm : 4 ≤ t m := four_le_t m
    have h1 : t m + 1 / 8 + 2 < (t m) ^ 2 := by nlinarith
    have h2 : p m * (t m + 1 / 8) ≤ S * (t m + 1 / 8) :=
      mul_le_mul_of_nonneg_right hS_ge (by linarith)
    nlinarith [hE_upper, hS_pos]

private lemma tailMean_eq_and_bounds (n : ℕ) :
    t n + 1 / 4 < OMA.S_mo_489275.tailMean P n ∧
    OMA.S_mo_489275.tailMean P n < t (n + 1) := by
  induction n with
  | zero =>
    have h0 : OMA.S_mo_489275.tailMean P 0 =
        (∑' j : ℕ, p (0 + j) * (t (0 + j) + 1 / 8)) / (∑' j : ℕ, p (0 + j)) := by
      simp only [OMA.S_mo_489275.tailMean, zero_add, tsum_p, div_one]
      rw [P, MeasureTheory.integral_sum_measure integrable_id_P]
      congr 1; ext k; exact integral_id_μ k
    rw [h0]
    exact tail_ratio_bounds 0
  | succ n ih =>
    set a := OMA.S_mo_489275.tailMean P n
    have ha_lo : t n + 1 / 4 < a := ih.1
    have ha_hi : a < t (n + 1) := ih.2
    have hdisj : ∀ k ≤ n, Iblk k ∩ Set.Ici a = ∅ := fun k hk => by
      ext x
      simp only [Set.mem_inter_iff, Iblk, Set.mem_Icc, Set.mem_Ici, Set.mem_empty_iff_false,
        iff_false, not_and, not_le]
      intro ⟨_, hx2⟩
      have htk : t k ≤ t n := t_strictMono.monotone hk
      linarith
    have hsub : ∀ k, n + 1 ≤ k → Iblk k ⊆ Set.Ici a := fun k hk x hx => by
      have htk : t (n + 1) ≤ t k := t_strictMono.monotone hk
      exact le_of_lt (lt_of_lt_of_le ha_hi (le_trans htk hx.1))
    have hP_tail : (P (Set.Ici a)).toReal = ∑' j : ℕ, p (n + 1 + j) := by
      rw [P, Measure.sum_apply _ measurableSet_Ici]
      have hterm : ∀ k : ℕ, μ k (Set.Ici a) = if n + 1 ≤ k then ENNReal.ofReal (p k) else 0 := fun k => by
        split_ifs with hk
        · rw [← μ_univ k]
          simp only [μ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ici,
            Measure.restrict_apply_univ, Set.inter_eq_right.mpr (hsub k hk)]
        · simp only [μ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ici]
          rw [Set.inter_comm, hdisj k (by omega), measure_empty, mul_zero]
      simp_rw [hterm]
      have hs_ite : Summable (fun k : ℕ => if n + 1 ≤ k then p k else 0) :=
        Summable.of_nonneg_of_le
          (fun k => by split_ifs; exact (p_pos k).le; exact le_rfl)
          (fun k => by split_ifs; exact le_rfl; exact (p_pos k).le)
          summable_p
      have hof : (fun k : ℕ => if n + 1 ≤ k then ENNReal.ofReal (p k) else 0) =
          fun k : ℕ => ENNReal.ofReal (if n + 1 ≤ k then p k else 0) := by
        ext k; split_ifs <;> simp
      rw [hof, ← ENNReal.ofReal_tsum_of_nonneg
          (fun k => by split_ifs; exact (p_pos k).le; exact le_rfl) hs_ite,
        ENNReal.toReal_ofReal (tsum_nonneg fun k => by split_ifs; exact (p_pos k).le; exact le_rfl)]
      rw [← hs_ite.sum_add_tsum_nat_add (n + 1)]
      have hhead : ∑ i ∈ Finset.range (n + 1), (if n + 1 ≤ i then p i else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => if_neg (by rw [Finset.mem_range] at hi; omega)
      rw [hhead, zero_add]
      congr 1; ext j
      rw [if_pos (by omega), add_comm j (n + 1)]
    have hint_tail : ∫ x in Set.Ici a, x ∂P =
        ∑' j : ℕ, p (n + 1 + j) * (t (n + 1 + j) + 1 / 8) := by
      have hres : P.restrict (Set.Ici a) = Measure.sum (fun k => (μ k).restrict (Set.Ici a)) := by
        rw [P, Measure.restrict_sum _ measurableSet_Ici]
      have hint_res : Integrable (fun x : ℝ => x) (Measure.sum (fun k => (μ k).restrict (Set.Ici a))) := by
        rw [← hres]
        exact integrable_id_P.restrict
      rw [hres, MeasureTheory.integral_sum_measure hint_res]
      have hterm : ∀ k : ℕ, ∫ x, x ∂((μ k).restrict (Set.Ici a)) =
          if n + 1 ≤ k then p k * (t k + 1 / 8) else 0 := fun k => by
        split_ifs with hk
        · have heq : (μ k).restrict (Set.Ici a) = μ k := by
            simp only [μ, Measure.restrict_smul, Measure.restrict_restrict measurableSet_Ici,
              Set.inter_eq_right.mpr (hsub k hk)]
          rw [heq, integral_id_μ k]
        · have heq : (μ k).restrict (Set.Ici a) = 0 := by
            simp only [μ, Measure.restrict_smul, Measure.restrict_restrict measurableSet_Ici]
            rw [Set.inter_comm, hdisj k (by omega), Measure.restrict_empty, smul_zero]
          rw [heq, integral_zero_measure]
      simp_rw [hterm]
      have hs_ite : Summable (fun k : ℕ => if n + 1 ≤ k then p k * (t k + 1 / 8) else 0) := by
        refine Summable.of_nonneg_of_le
          (fun k => by split_ifs; exact mul_nonneg (p_pos k).le (by linarith [four_le_t k]); exact le_rfl)
          (fun k => by split_ifs; exact le_rfl; exact mul_nonneg (p_pos k).le (by linarith [four_le_t k]))
          summable_p_mul_t_shift
      rw [← hs_ite.sum_add_tsum_nat_add (n + 1)]
      have hhead : ∑ i ∈ Finset.range (n + 1),
          (if n + 1 ≤ i then p i * (t i + 1 / 8) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [if_neg (by omega)]
      rw [hhead, zero_add]
      congr 1; ext j
      rw [if_pos (by omega), add_comm j (n + 1)]
    have hstep : OMA.S_mo_489275.tailMean P (n + 1) =
        (∑' j : ℕ, p (n + 1 + j) * (t (n + 1 + j) + 1 / 8)) / (∑' j : ℕ, p (n + 1 + j)) := by
      simp only [OMA.S_mo_489275.tailMean]
      change (∫ x in Set.Ici a, x ∂P) / (P (Set.Ici a)).toReal = _
      rw [hint_tail, hP_tail]
    rw [hstep]
    exact tail_ratio_bounds (n + 1)

private lemma sq_le_two_pow (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h2k : 2 * k + 1 ≤ k ^ 2 := by nlinarith
    calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
      _ ≤ k ^ 2 + k ^ 2 := by omega
      _ = 2 * k ^ 2 := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by ring

end OMA_mo_489275

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_489275.main) := by
  intro hmain
  haveI : IsProbabilityMeasure OMA_mo_489275.P := OMA_mo_489275.P_isProbability
  haveI : NullSingletonClass OMA_mo_489275.P := OMA_mo_489275.P_nullSingleton
  obtain ⟨C, hC⟩ := hmain OMA_mo_489275.P OMA_mo_489275.P_ae_pos OMA_mo_489275.P_unbounded
    OMA_mo_489275.integrable_id_P ⟨1 / 2, by norm_num, OMA_mo_489275.integrable_rpow_P⟩
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let n : ℕ := max 4 (Nat.ceil (C / Real.log 4) + 1)
  have hn_ge4 : 4 ≤ n := le_max_left _ _
  have hn_pos : 0 < n := by omega
  have h1 := hC n hn_pos
  have h2 : OMA_mo_489275.t n < OMA.S_mo_489275.tailMean OMA_mo_489275.P n := by
    linarith [(OMA_mo_489275.tailMean_eq_and_bounds n).1]
  have hlog_lt : Real.log (OMA_mo_489275.t n) < Real.log (OMA.S_mo_489275.tailMean OMA_mo_489275.P n) :=
    Real.log_lt_log (OMA_mo_489275.t_pos n) h2
  have hlog_t : Real.log (OMA_mo_489275.t n) = ((2 ^ n : ℕ) : ℝ) * Real.log 4 := by
    simp only [OMA_mo_489275.t, Real.log_pow]
  have hsq : ((n : ℝ) ^ 2) ≤ ((2 ^ n : ℕ) : ℝ) := by
    exact_mod_cast OMA_mo_489275.sq_le_two_pow n hn_ge4
  have hCn : (n : ℝ) * Real.log 4 > C := by
    have hceil : C / Real.log 4 < (n : ℝ) := by
      have hle : C / Real.log 4 ≤ (Nat.ceil (C / Real.log 4) : ℝ) := Nat.le_ceil _
      have hle2 : (Nat.ceil (C / Real.log 4) + 1 : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_max_right 4 (Nat.ceil (C / Real.log 4) + 1)
      linarith
    exact (div_lt_iff₀ hlog4).mp hceil
  have hmul : C * (n : ℝ) < (n : ℝ) ^ 2 * Real.log 4 := by
    have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    nlinarith
  have hge : (n : ℝ) ^ 2 * Real.log 4 ≤ ((2 ^ n : ℕ) : ℝ) * Real.log 4 :=
    mul_le_mul_of_nonneg_right hsq hlog4.le
  linarith
