import OMAStatements.S_mo_309455
import Mathlib

namespace OMA.P_mo_309455

open MeasureTheory Set Filter Topology

/-- heights: the point 0 is the limit point, the point n+1 has height exp(-4^n) -/
noncomputable def a : ℕ → ℝ
  | 0 => 0
  | (n + 1) => Real.exp (-(4 : ℝ) ^ n)

lemma a_zero : a 0 = 0 := rfl

lemma a_succ (n : ℕ) : a (n + 1) = Real.exp (-(4 : ℝ) ^ n) := rfl

lemma a_succ_pos (n : ℕ) : 0 < a (n + 1) := Real.exp_pos _

lemma a_nonneg : ∀ n, 0 ≤ a n
  | 0 => le_refl _
  | (n + 1) => (a_succ_pos n).le

lemma a_eq_zero {n : ℕ} (h : a n = 0) : n = 0 := by
  rcases n with _ | n
  · rfl
  · exact absurd h (a_succ_pos n).ne'

lemma a_anti {m n : ℕ} (h : m ≤ n) : a (n + 1) ≤ a (m + 1) :=
  Real.exp_le_exp.2 (neg_le_neg (pow_le_pow_right₀ (by norm_num) h))

lemma a_half (n : ℕ) : a (n + 2) ≤ a (n + 1) / 2 := by
  have h1 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have h3 : Real.exp (-(4 : ℝ) ^ (n + 1)) * Real.exp 1 ≤ Real.exp (-(4 : ℝ) ^ n) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    rw [pow_succ]
    linarith
  have h4 : 0 < Real.exp (-(4 : ℝ) ^ (n + 1)) := Real.exp_pos _
  show Real.exp (-(4 : ℝ) ^ (n + 1)) ≤ Real.exp (-(4 : ℝ) ^ n) / 2
  nlinarith

lemma a_tendsto : Tendsto (fun n : ℕ => a (n + 1)) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4))

lemma a_small {r : ℝ} (hr : 0 < r) : ∃ n : ℕ, a (n + 1) < r :=
  (a_tendsto.eventually_lt_const hr).exists

/-- the underlying countable set -/
structure X where
  val : ℕ
  deriving DecidableEq

instance : Countable X :=
  Function.Injective.countable (f := X.val) (fun x y h => by cases x; cases y; simp_all)

noncomputable instance : MetricSpace X where
  dist x y := if x = y then 0 else max (a x.val) (a y.val)
  dist_self x := by simp
  dist_comm x y := by
    by_cases h : x = y
    · simp [h]
    · have h' : ¬ y = x := fun e => h e.symm
      simp [h, h', max_comm]
  dist_triangle x y z := by
    have hx := a_nonneg x.val
    have hy := a_nonneg y.val
    have hz := a_nonneg z.val
    by_cases h1 : x = z
    · simp only [h1, if_true]
      split_ifs <;> positivity
    · by_cases h2 : x = y
      · subst h2
        simp
      · by_cases h3 : y = z
        · subst h3
          simp
        · simp only [h1, h2, h3, if_false]
          have e1 := le_max_left (a x.val) (a y.val)
          have e2 := le_max_right (a y.val) (a z.val)
          have e3 := le_max_right (a x.val) (a y.val)
          have e4 := le_max_left (a y.val) (a z.val)
          apply max_le <;> linarith
  eq_of_dist_eq_zero := by
    rintro ⟨m⟩ ⟨n⟩ h
    by_contra hne
    simp only [hne, if_false] at h
    have h1 : a m = 0 :=
      le_antisymm (h ▸ le_max_left _ _) (a_nonneg _)
    have h2 : a n = 0 :=
      le_antisymm (h ▸ le_max_right _ _) (a_nonneg _)
    apply hne
    rw [a_eq_zero h1, a_eq_zero h2]

lemma dist_mk (m n : ℕ) : dist (X.mk m) (X.mk n) = if m = n then 0 else max (a m) (a n) := by
  show (if X.mk m = X.mk n then 0 else max (a m) (a n)) = _
  simp

lemma mem_ball_of {m n : ℕ} {r : ℝ} (hr : 0 < r) (h1 : a n < r) (h2 : a m < r) :
    X.mk n ∈ Metric.ball (X.mk m) r := by
  rw [Metric.mem_ball, dist_mk]
  split_ifs
  · exact hr
  · exact max_lt h1 h2

lemma lt_of_mem_ball {m n : ℕ} {r : ℝ} (h : X.mk n ∈ Metric.ball (X.mk m) r) (hm : a m < r) :
    a n < r := by
  rw [Metric.mem_ball, dist_mk] at h
  split_ifs at h with e
  · rw [e]; exact hm
  · exact (max_lt_iff.1 h).1

lemma eq_of_mem_ball {m n : ℕ} {r : ℝ} (h : X.mk n ∈ Metric.ball (X.mk m) r) (hm : r ≤ a m) :
    n = m := by
  rw [Metric.mem_ball, dist_mk] at h
  split_ifs at h with e
  · exact e
  · exact absurd (max_lt_iff.1 h).2 (not_lt.2 hm)

noncomputable instance : MeasurableSpace X := borel X

instance : BorelSpace X := ⟨rfl⟩

/-- mass 2^(-n) at the point n+1, no mass at the limit point -/
noncomputable def μ : Measure X :=
  Measure.sum (fun n : ℕ => ((2 : ENNReal)⁻¹ ^ n) • Measure.dirac (X.mk (n + 1)))

lemma mu_apply (S : Set X) :
    μ S = ∑' n : ℕ, (2 : ENNReal)⁻¹ ^ n * S.indicator 1 (X.mk (n + 1)) := by
  have hS : MeasurableSet S := S.to_countable.measurableSet
  rw [μ, Measure.sum_apply _ hS]
  refine tsum_congr fun n => ?_
  rw [Measure.smul_apply, Measure.dirac_apply, smul_eq_mul]

lemma mu_ge (S : Set X) (n : ℕ) (h : X.mk (n + 1) ∈ S) : (2 : ENNReal)⁻¹ ^ n ≤ μ S := by
  rw [mu_apply]
  refine le_trans ?_ (ENNReal.le_tsum n)
  simp [h]

lemma mu_tail (S : Set X) (k : ℕ) (h : ∀ n, X.mk (n + 1) ∈ S → k ≤ n) :
    μ S ≤ 2 * (2 : ENNReal)⁻¹ ^ k := by
  rw [mu_apply]
  calc ∑' n : ℕ, (2 : ENNReal)⁻¹ ^ n * S.indicator 1 (X.mk (n + 1))
      ≤ ∑' n : ℕ, (if k ≤ n then (2 : ENNReal)⁻¹ ^ n else 0) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        by_cases hn : X.mk (n + 1) ∈ S
        · simp [hn, h n hn]
        · simp [hn]
    _ = (∑ i ∈ Finset.range k, (if k ≤ i then (2 : ENNReal)⁻¹ ^ i else 0))
          + ∑' i : ℕ, (if k ≤ i + k then (2 : ENNReal)⁻¹ ^ (i + k) else 0) :=
        (Summable.sum_add_tsum_nat_add' ENNReal.summable).symm
    _ = ∑' i : ℕ, (2 : ENNReal)⁻¹ ^ k * (2 : ENNReal)⁻¹ ^ i := by
        rw [Finset.sum_eq_zero, zero_add]
        · refine tsum_congr fun i => ?_
          simp [pow_add, mul_comm]
        · intro i hi
          have : ¬ k ≤ i := not_le.2 (Finset.mem_range.1 hi)
          simp [this]
    _ = 2 * (2 : ENNReal)⁻¹ ^ k := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
          mul_comm]

lemma mu_univ_le : μ Set.univ ≤ 2 := by
  have := mu_tail Set.univ 0 (fun n _ => Nat.zero_le n)
  simpa using this

lemma lint (f : X → ENNReal) : ∫⁻ x, f x ∂μ = ∑' n : ℕ, (2 : ENNReal)⁻¹ ^ n * f (X.mk (n + 1)) := by
  rw [μ, lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

lemma ball_pos (x : X) (r : ℝ) (hr : 0 < r) : 0 < μ (Metric.ball x r) := by
  obtain ⟨m⟩ := x
  rcases m with _ | m
  · obtain ⟨n, hn⟩ := a_small hr
    exact lt_of_lt_of_le (ENNReal.pow_pos (by simp) n)
      (mu_ge _ n (mem_ball_of hr hn (by rw [a_zero]; exact hr)))
  · exact lt_of_lt_of_le (ENNReal.pow_pos (by simp) m)
      (mu_ge _ m (Metric.mem_ball_self hr))

lemma doubling (x : X) (r : ℝ) :
    μ (Metric.ball x (2 * r)) ≤ ((4 : NNReal) : ENNReal) * μ (Metric.ball x r) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [Metric.ball_eq_empty.2 (by linarith : 2 * r ≤ 0)]
    simp
  obtain ⟨m⟩ := x
  have h4 : μ (Metric.ball (X.mk m) r) ≤ ((4 : NNReal) : ENNReal) * μ (Metric.ball (X.mk m) r) := by
    conv_lhs => rw [← one_mul (μ (Metric.ball (X.mk m) r))]
    gcongr
    norm_num
  by_cases h : a m < 2 * r
  · have hex : ∃ n : ℕ, a (n + 1) < 2 * r := a_small (by linarith)
    have hk := Nat.find_spec hex
    have hmin : ∀ n, a (n + 1) < 2 * r → Nat.find hex ≤ n := fun n hn => Nat.find_min' hex hn
    generalize Nat.find hex = k at hk hmin
    have up : μ (Metric.ball (X.mk m) (2 * r)) ≤ 2 * (2 : ENNReal)⁻¹ ^ k :=
      mu_tail _ k (fun n hn => hmin n (lt_of_mem_ball hn h))
    have low : (2 : ENNReal)⁻¹ ^ (k + 1) ≤ μ (Metric.ball (X.mk m) r) := by
      by_cases h2 : a m < r
      · have h5 : a (k + 2) < r := by
          have := a_half k
          linarith
        exact mu_ge _ (k + 1) (mem_ball_of hr h5 h2)
      · have h2' : r ≤ a m := not_lt.1 h2
        rcases m with _ | j
        · rw [a_zero] at h2'
          exact absurd hr (not_lt.2 h2')
        · have hj : j ≤ k + 1 := by
            by_contra hc
            have h6 : a (j + 1) ≤ a (k + 1 + 1) := a_anti (by omega)
            have := a_half k
            linarith
          exact le_trans (pow_le_pow_right_of_le_one' (by simp) hj)
            (mu_ge _ j (Metric.mem_ball_self hr))
    calc μ (Metric.ball (X.mk m) (2 * r)) ≤ 2 * (2 : ENNReal)⁻¹ ^ k := up
      _ = ((4 : NNReal) : ENNReal) * (2 : ENNReal)⁻¹ ^ (k + 1) := by
          rw [pow_succ]
          have e : ((4 : NNReal) : ENNReal) = 2 * 2 := by norm_num
          rw [e]
          calc (2 : ENNReal) * (2 : ENNReal)⁻¹ ^ k
              = 2 * (2 * (2 : ENNReal)⁻¹) * (2 : ENNReal)⁻¹ ^ k := by
                rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
            _ = 2 * 2 * ((2 : ENNReal)⁻¹ ^ k * (2 : ENNReal)⁻¹) := by ring
      _ ≤ ((4 : NNReal) : ENNReal) * μ (Metric.ball (X.mk m) r) := by gcongr
  · have hsub : Metric.ball (X.mk m) (2 * r) ⊆ Metric.ball (X.mk m) r := by
      rintro ⟨n⟩ hn
      rw [eq_of_mem_ball hn (not_lt.1 h)]
      exact Metric.mem_ball_self hr
    exact le_trans (measure_mono hsub) h4

lemma compact_univ : IsCompact (Set.univ : Set X) := by
  have ht : Tendsto (fun n : ℕ => X.mk (n + 1)) atTop (𝓝 (X.mk 0)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have e : (fun n : ℕ => dist (X.mk (n + 1)) (X.mk 0)) = fun n : ℕ => a (n + 1) := by
      funext n
      rw [dist_mk, a_zero]
      simp [(a_succ_pos n).le]
    rw [e]
    exact a_tendsto
  have hc := ht.isCompact_insert_range
  have e : insert (X.mk 0) (Set.range fun n : ℕ => X.mk (n + 1)) = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro ⟨m⟩
    rcases m with _ | m
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨m, rfl⟩
  rwa [e] at hc

lemma nat_ineq (n : ℕ) : 2 ^ n * 2 ^ (n + 1) * n ≤ 4 ^ n * 4 ^ n := by
  have h : n < 2 ^ n := Nat.lt_two_pow_self
  have e : (4 : ℕ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  rw [e, pow_succ]
  generalize 2 ^ n = t at h
  have h2 : 2 * n ≤ t * t := by nlinarith
  calc t * (t * 2) * n = t * t * (2 * n) := by ring
    _ ≤ t * t * (t * t) := Nat.mul_le_mul_left _ h2

lemma log_sq (n : ℕ) :
    Real.log (dist (X.mk (n + 1)) (X.mk (n + 2))) ^ 2 = ((4 ^ n * 4 ^ n : ℕ) : ℝ) := by
  have h : a (n + 2) ≤ a (n + 1) := a_anti (Nat.le_succ n)
  rw [dist_mk, if_neg (by omega), max_eq_left h, a_succ, Real.log_exp]
  push_cast
  ring

lemma energy_ge (n : ℕ) :
    (n : ENNReal) ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.log (dist x y) ^ 2) ∂μ ∂μ := by
  rw [lint]
  refine le_trans ?_ (ENNReal.le_tsum n)
  rw [lint]
  have step : (2 : ENNReal)⁻¹ ^ (n + 1)
      * ENNReal.ofReal (Real.log (dist (X.mk (n + 1)) (X.mk (n + 1 + 1))) ^ 2)
      ≤ ∑' m : ℕ, (2 : ENNReal)⁻¹ ^ m
        * ENNReal.ofReal (Real.log (dist (X.mk (n + 1)) (X.mk (m + 1))) ^ 2) :=
    ENNReal.le_tsum (n + 1)
  refine le_trans ?_ (mul_le_mul' le_rfl step)
  rw [log_sq, ENNReal.ofReal_natCast]
  have h1 : (2 : ENNReal)⁻¹ ^ n * 2 ^ n = 1 := by
    rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
  have h2 : (2 : ENNReal)⁻¹ ^ (n + 1) * 2 ^ (n + 1) = 1 := by
    rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
  have h3 : ((2 ^ n * 2 ^ (n + 1) * n : ℕ) : ENNReal) ≤ ((4 ^ n * 4 ^ n : ℕ) : ENNReal) :=
    Nat.cast_le.2 (nat_ineq n)
  calc (n : ENNReal)
      = ((2 : ENNReal)⁻¹ ^ n * 2 ^ n) * ((2 : ENNReal)⁻¹ ^ (n + 1) * 2 ^ (n + 1)) * n := by
        rw [h1, h2, one_mul, one_mul]
    _ = (2 : ENNReal)⁻¹ ^ n * ((2 : ENNReal)⁻¹ ^ (n + 1) * ((2 ^ n * 2 ^ (n + 1) * n : ℕ) : ENNReal)) := by
        push_cast
        ring
    _ ≤ (2 : ENNReal)⁻¹ ^ n * ((2 : ENNReal)⁻¹ ^ (n + 1) * ((4 ^ n * 4 ^ n : ℕ) : ENNReal)) := by
        gcongr

end OMA.P_mo_309455

open OMA.P_mo_309455 in
theorem OMA.solution : type_of% @OMA.S_mo_309455.main := by
  refine ⟨X, inferInstance, inferInstance, inferInstance, μ, ?_, ⟨4, doubling⟩, Set.univ, ?_, ?_⟩
  · intro x r hr
    exact ⟨ball_pos x r hr,
      lt_of_le_of_lt (le_trans (MeasureTheory.measure_mono (Set.subset_univ _)) mu_univ_le)
        (by norm_num)⟩
  · rw [closure_univ]
    exact compact_univ
  · simp only [MeasureTheory.Measure.restrict_univ]
    by_contra h
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt h
    exact absurd (energy_ge n) (not_le.2 hn)
