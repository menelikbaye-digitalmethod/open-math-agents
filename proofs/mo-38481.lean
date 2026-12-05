import OMAStatements.S_mo_38481

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators Topology
namespace OMA.S_mo_38481

def lastTime : Time := ⟨1, by constructor <;> norm_num⟩

def endpoint (w : SamplePath) := w lastTime

def tube (K : ℕ) : Set SamplePath := {w | ∀ t : Time, |w t - (t : ℝ) * endpoint w| ≤ K}

theorem eval_meas (t : Time) : Measurable (fun w : SamplePath => w t) :=
  (continuous_eval_const t : Continuous (fun w : SamplePath => w t)).measurable

theorem tube_meas (K : ℕ) : MeasurableSet (tube K) := by
  apply IsClosed.measurableSet
  change IsClosed {w : SamplePath | ∀ t : Time, |w t - (t : ℝ) * w lastTime| ≤ K}
  rw [show {w : SamplePath | ∀ t : Time, |w t - (t : ℝ) * w lastTime| ≤ K} =
      ⋂ t : Time, {w : SamplePath | |w t - (t : ℝ) * w lastTime| ≤ K} by ext; simp]
  apply isClosed_iInter
  intro t
  exact isClosed_le (by fun_prop) continuous_const

theorem some_tube (μ : Measure SamplePath) [IsProbabilityMeasure μ] : ∃ K, 0 < μ.real (tube K) := by
  have allT : ⋃ K : ℕ, tube K = univ := by
    apply Set.eq_univ_of_forall
    intro w
    obtain ⟨K,hK⟩ := exists_nat_ge (‖w‖ + |endpoint w|)
    refine mem_iUnion.mpr ⟨K,fun t => le_trans (abs_sub _ _) ?_⟩
    rw [abs_mul, abs_of_nonneg t.property.1]
    exact le_trans (add_le_add (w.norm_coe_le_norm t)
      (mul_le_of_le_one_left (abs_nonneg _) t.property.2)) hK
  by_contra! h
  have h0 (K : ℕ) : μ (tube K) = 0 := by
    have hz := le_antisymm (h K) (measureReal_nonneg)
    simpa [measureReal_def, ENNReal.toReal_eq_zero_iff, measure_ne_top] using hz
  have h1 := measure_iUnion_null h0
  simpa [allT] using h1

theorem bridge_event (μ : Measure SamplePath) [IsProbabilityMeasure μ] (h : wienerLaw μ)
    (K : ℕ) (S : Set ℝ) (mS : MeasurableSet S) :
    μ.real (tube K ∩ endpoint ⁻¹' S) = μ.real (tube K) * (gaussianReal 0 1).real S := by
  classical
  obtain ⟨g,hm,hc⟩ := h
  let seq := TopologicalSpace.denseSeq Time
  let X (j : ℕ) (w : SamplePath) := w (seq j) - (seq j : ℝ) * endpoint w
  let Y (_ : Unit) (w : SamplePath) := endpoint w
  have hi : IndepFun (fun w j => X j w) (fun w j => Y j w) μ := by
    apply IsGaussianProcess.indepFun_of_covariance_eq_zero
    · apply g.of_isGaussianProcess
      rintro (j|j)
      · exact ⟨{seq j,lastTime}, (ContinuousLinearMap.proj ⟨seq j,by simp⟩) -
            (seq j : ℝ) • (ContinuousLinearMap.proj ⟨lastTime,by simp⟩),fun w => rfl⟩
      · exact ⟨{lastTime}, .proj ⟨lastTime,by simp⟩,fun w => rfl⟩
    · intro j
      exact ((eval_meas _).sub (measurable_const.mul (eval_meas _))).aemeasurable
    · intro _
      exact (eval_meas _).aemeasurable
    · intro j _
      change covariance (fun w : SamplePath => w (seq j) - (seq j : ℝ) * w lastTime)
        (fun w => w lastTime) μ = 0
      rw [covariance_fun_sub_left, covariance_const_mul_left, hc, hc, min_self]
      · simp [lastTime, min_eq_left (seq j).property.2]
      · exact (g.hasGaussianLaw_eval _).memLp_two
      · exact ((g.hasGaussianLaw_eval lastTime).memLp_two).const_mul _
      · exact (g.hasGaussianLaw_eval _).memLp_two
  let H : Set (ℕ → ℝ) := {x | ∀ i, |x i| ≤ K}
  have mH : MeasurableSet H := by
    change MeasurableSet {x : ℕ → ℝ | ∀ i, |x i| ≤ K}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) measurable_const
  have pH : (fun w j => X j w) ⁻¹' H = tube K := by
    ext w
    constructor
    · intro hw t
      exact (TopologicalSpace.denseRange_denseSeq Time).induction_on t
        (isClosed_le (show Continuous (fun t : Time => |w t - (t : ℝ)*endpoint w|) by fun_prop)
          continuous_const) hw
    · intro hw i
      exact hw (seq i)
  have he := hi.measure_inter_preimage_eq_mul H ((fun y : Unit → ℝ => y ()) ⁻¹' S) mH
    (mS.preimage (measurable_pi_apply _))
  rw [pH] at he
  change μ (tube K ∩ endpoint ⁻¹' S) = μ (tube K) * μ (endpoint ⁻¹' S) at he
  have law : μ.map endpoint = gaussianReal 0 1 := by
    have v := covariance_self (g.aemeasurable lastTime)
    have v1 := hc lastTime lastTime
    rw [v] at v1
    change μ.map (fun w : SamplePath => w lastTime) = _
    rw [(g.hasGaussianLaw_eval _).map_eq_gaussianReal, hm, v1]
    simp [lastTime]
  rw [← law, map_measureReal_apply (show Measurable endpoint from eval_meas lastTime) mS]
  exact (congrArg ENNReal.toReal he).trans ENNReal.toReal_mul

theorem gaussian_lower (k : ℕ) (hk : 6 ≤ k) :
    (Real.sqrt (2*Real.pi))⁻¹ * ((3 : ℝ)^52)⁻¹ ^ (k^2) ≤
    (gaussianReal 0 1).real (Icc (10*(k : ℝ)) (10*k+1)) := by
  let s := Icc (10*(k : ℝ)) (10*k+1)
  let c := (Real.sqrt (2*Real.pi))⁻¹ * (((3 : ℝ)^52)⁻¹ ^ (k^2))
  have h (x : ℝ) (hx : x ∈ s) : c ≤ gaussianPDFReal 0 1 x := by
    have hk' : (6 : ℝ) ≤ k := by exact_mod_cast hk
    have hx0 : 0 ≤ x := le_trans (by positivity) hx.1
    have hx2 := sq_le_sq' (by linarith [hx.1] : -(10*(k:ℝ)+1) ≤ x) hx.2
    have hb : -(52*(k:ℝ)^2) ≤ -(x^2)/2 := by nlinarith [mul_nonneg (show 0 ≤ (k:ℝ)-6 by linarith) (show 0 ≤ (k:ℝ) by positivity)]
    have hb2 : ((3 : ℝ)^52)⁻¹ ^ (k^2) ≤ Real.exp (-(52*(k:ℝ)^2)) := by
      rw [Real.exp_neg, show 52*(k:ℝ)^2 = (↑(52*(k^2) : ℕ) : ℝ) by push_cast; ring,
        ← Real.exp_one_pow]
      rw [inv_pow, ← pow_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _)
    simpa [c, gaussianPDFReal] using
      mul_le_mul_of_nonneg_left (hb2.trans (Real.exp_le_exp.mpr hb)) (inv_nonneg.mpr (Real.sqrt_nonneg (2*Real.pi)))
  have hm : volume s ≠ ⊤ := by exact isCompact_Icc.measure_ne_top
  have hv : volume.real s = 1 := by simp [s, measureReal_def, Real.volume_Icc]
  have hI := setIntegral_mono_on (μ := volume) (integrableOn_const hm)
      (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc h
  rw [setIntegral_const, hv, one_smul] at hI
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 (by norm_num)]
  exact le_trans hI (le_of_eq (ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
    (fun x _ => gaussianPDFReal_nonneg _ _ x))).symm)


def downs {n : ℕ} (a : Word n) : ℕ := ∑ i, if a i = true then 0 else 1

def few (n l : ℕ) : Finset (Word n) := Finset.univ.filter fun a => downs a ≤ l

theorem few_count (n l : ℕ) : ((few n l).card : ℝ) ≤ 16^l*(17/16 : ℝ)^n := by
  classical
  have hw (a : Word n) : (1/16 : ℝ)^downs a =
      ∏ i, ((1/16 : ℝ)^(if a i = true then 0 else 1 : ℕ)) := by rw [downs, Finset.prod_pow_eq_pow_sum]
  have ht : ∑ a : Word n, (1/16 : ℝ)^downs a = (17/16 : ℝ)^n := by
    simp_rw [hw]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => (1/16 : ℝ)^(if b = true then 0 else 1 : ℕ))]
    norm_num [Fintype.sum_bool, div_pow]
  have h0 : (↑(few n l).card : ℝ)*(1/16 : ℝ)^l ≤ (17/16 : ℝ)^n := by
    rw [← ht]
    calc
      _ = ∑ _a ∈ few n l, (1/16 : ℝ)^l := by simp
      _ ≤ ∑ a ∈ few n l, (1/16 : ℝ)^downs a := sum_le_sum fun a ha =>
        pow_le_pow_of_le_one (by norm_num) (by norm_num) ((mem_filter.mp ha).2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h0
  linarith

theorem win_iff {n} (a : Word n) (w : SamplePath) :
    a ∈ winners n w ↔ ∀ b : Word n, dist w (walk a) ≤ dist w (walk b) := by
  classical simp [winners]

theorem winners_nonempty (n : ℕ) (w : SamplePath) : (winners n w).Nonempty := by
  classical
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image (Finset.univ : Finset (Word n))
    (fun a => dist w (walk a)) Finset.univ_nonempty
  exact ⟨a,(win_iff a w).2 (fun b => ha b (mem_univ b))⟩

noncomputable def share {n} (a : Word n) (w : SamplePath) : ℝ := by
  classical
  exact if a ∈ winners n w then ((winners n w).card : ℝ)⁻¹ else 0

theorem share_int (μ : Measure SamplePath) [IsProbabilityMeasure μ] {n} (a : Word n) :
    Integrable (share a) μ := by
  classical
  have hm (b : Word n) : MeasurableSet {w : SamplePath | b ∈ winners n w} := by
    simp only [win_iff, Set.ofPred_forall]
    exact MeasurableSet.iInter fun c => measurableSet_le (by fun_prop) (by fun_prop)
  have hc : Measurable (fun w => ((winners n w).card : ℝ)) := by
    have he (w : SamplePath) : ((winners n w).card : ℝ) =
        ∑ b : Word n, if b ∈ winners n w then (1 : ℝ) else 0 := by simp
    simp_rw [he]
    exact Finset.measurable_sum _ (fun b _ => measurable_const.ite (hm b) measurable_const)
  have m : Measurable (share a) := hc.inv.ite (hm a) measurable_const
  apply (integrable_const (μ := μ) (1 : ℝ)).mono' m.aestronglyMeasurable
  apply ae_of_all
  intro w
  have hp : (1 : ℝ) ≤ (winners n w).card := by exact_mod_cast (winners_nonempty n w).card_pos
  simp only [share]
  split_ifs <;> simp [inv_le_one_of_one_le₀ hp]

theorem mass_covers (μ : Measure SamplePath) [IsProbabilityMeasure μ] {n}
    (s : Finset (Word n)) (E : Set SamplePath) (hE : MeasurableSet E)
    (h : ∀ w ∈ E, winners n w ⊆ s) : μ.real E ≤ ∑ a ∈ s, mass μ a := by
  classical
  have eqm (a : Word n) : mass μ a = ∫ w, share a w ∂μ := rfl
  simp_rw [eqm]
  rw [← integral_finsetSum _ (fun a _ => share_int μ a)]
  have lhs : μ.real E = ∫ w, E.indicator (fun _ => (1 : ℝ)) w ∂μ := by simp [integral_indicator hE]
  rw [lhs]
  apply integral_mono ((integrable_const _).indicator hE) (integrable_finsetSum _ fun a _ => share_int μ a)
  intro w
  by_cases hw : w ∈ E
  · rw [indicator_of_mem hw]
    have hn : (winners n w).card ≠ 0 := (winners_nonempty n w).card_pos.ne'
    simp only [share, ← Finset.sum_filter]
    have he : s.filter (fun a => a ∈ winners n w) = winners n w := by
      ext a
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun ha => h w hw ha
    simp [he, hn]
  · rw [indicator_of_notMem hw]
    exact sum_nonneg fun a _ => by unfold share; split_ifs <;> positivity

theorem at_endpoint {n} (a : Word n) :
    walk a lastTime = Real.sqrt n - (2 / Real.sqrt n) * downs a := by
  have hi (i : Fin n) : (1 : ℝ) ≤ n - i.val := by
    have : (i.val : ℝ)+1 ≤ n := by exact_mod_cast i.isLt
    linarith
  simp [walk, lastTime, downs, min_eq_left (hi _), Nat.cast_sum, Nat.cast_ite]

theorem win_few (k K : ℕ) (hk : 0 < k) (hk' : 5*(K+1) ≤ k) (w : SamplePath)
    (hw : w ∈ tube K ∩ endpoint ⁻¹' Icc (10*(k : ℝ)) (10*k+1)) :
    winners (100*k^2) w ⊆ few (100*k^2) (k^2) := by
  classical
  let n := 100*k^2
  have hs : Real.sqrt (n : ℝ) = 10*k := by
    have hn : (n : ℝ) = (10*(k : ℝ))^2 := by simp [n]; ring
    rw [hn,Real.sqrt_sq (by positivity)]
  have hnear : dist w (walk (fun _ : Fin n => true)) ≤ K+1 := by
    apply ContinuousMap.dist_le_iff_of_nonempty.mpr
    intro t
    simp only [walk, if_true, zero_mul, sum_const_zero, mul_zero, sub_zero,
      ContinuousMap.coe_mk, Real.dist_eq, hs]
    obtain ⟨h1,h2⟩ := abs_le.mp (hw.1 t)
    have h3 := hw.2.1
    have h4 := hw.2.2
    change 10*(k:ℝ) ≤ endpoint w at h3
    change endpoint w ≤ 10*(k:ℝ)+1 at h4
    apply abs_le.mpr
    constructor <;> nlinarith [t.property.1,t.property.2,
      mul_nonneg t.property.1 (sub_nonneg.mpr h3),
      mul_nonneg t.property.1 (sub_nonneg.mpr h4)]
  intro a ha
  have hdist := ((win_iff a w).mp ha (fun _ => true)).trans hnear
  have he := (ContinuousMap.dist_apply_le_dist lastTime (f := w) (g := walk a)).trans hdist
  rw [Real.dist_eq, at_endpoint, hs] at he
  have hle := (abs_le.mp he).2
  change endpoint w - _ ≤ _ at hle
  have hg : 10*(k:ℝ) ≤ endpoint w := hw.2.1
  have hK : 5*((K:ℝ)+1) ≤ k := by exact_mod_cast hk'
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hd : (2 / (10*(k:ℝ)))*(downs a) ≤ (K:ℝ)+1 := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hd
  exact mem_filter.mpr ⟨mem_univ _, by exact_mod_cast (show (downs a : ℝ) ≤ (k:ℝ)^2 by
    nlinarith [mul_nonneg (sub_nonneg.mpr hK) hk0.le])⟩


end OMA.S_mo_38481

open OMA.S_mo_38481 in
theorem OMA.solution : type_of% @OMA.S_mo_38481.main := by
  classical
  intro μ _ law ht
  obtain ⟨K,hK⟩ := some_tube μ
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1))
  let c := μ.real (tube K) * (Real.sqrt (2*Real.pi))⁻¹
  have hc : 0 < c := mul_pos hK (by positivity)
  let r : ℝ := 16 * ((17/16 : ℝ)^100 * ((2:ℝ)^100)⁻¹) * (3:ℝ)^52
  have hr : r < 1 := by norm_num [r]
  have small := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ r by dsimp [r]; positivity) hr).eventually_lt_const
    (show 0 < c/2 by positivity)
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.1 small
  let k := max (max k₀ N.val) (max 6 (5*(K+1)))
  have hk : 6 ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have hk' : 5*(K+1) ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
  have hkn : N.val ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
  have hk0 : k₀ ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  let n := 100*k^2
  have hkpos : 0 < k := by omega
  have hpos : 0 < n := Nat.mul_pos (by decide) (pow_pos hkpos _)
  have hsub : N ≤ (⟨n,hpos⟩ : ℕ+) := by
    change N.val ≤ 100*k^2
    nlinarith [Nat.mul_self_le_mul_self hkn, Nat.one_le_pow 2 k (by omega : 0 < k)]
  have hu (a : Word n) : mass μ a ≤ 2 * ((2:ℝ)^n)⁻¹ := by
    have hu0 := hN ⟨n,hpos⟩ hsub
    have hh := Finset.le_sup' (s := (Finset.univ : Finset (Word n)))
      (f := fun b => |mass μ b - ((2 : ℝ)^n)⁻¹|) (Finset.mem_univ a)
    have h := (mul_le_mul_of_nonneg_right hh (show 0 ≤ (2:ℝ)^n by positivity)).trans_lt hu0
    rw [← lt_div_iff₀ (by positivity)] at h
    have := (abs_lt.mp h).2
    simp only [one_div] at this
    linarith
  let E := tube K ∩ endpoint ⁻¹' Icc (10*(k:ℝ)) (10*k+1)
  have hE : MeasurableSet E := (tube_meas K).inter (measurableSet_Icc.preimage (eval_meas _))
  have hm := mass_covers μ (few n (k^2)) E hE
    (fun w hw => win_few k K (by omega) hk' w hw)
  have hh := bridge_event μ law K (Icc (10*(k:ℝ)) (10*k+1)) measurableSet_Icc
  change μ.real E = _ at hh
  have hl : c * (((3:ℝ)^52)⁻¹)^(k^2) ≤ μ.real E := by
    rw [hh]
    dsimp only [c]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (gaussian_lower k hk) hK.le
  have hrhs : ∑ a ∈ few n (k^2), mass μ a ≤ (16:ℝ)^(k^2)*(17/16 : ℝ)^n*(2*((2:ℝ)^n)⁻¹) := by
    calc
      _ ≤ ∑ _a ∈ few n (k^2), 2*((2:ℝ)^n)⁻¹ := sum_le_sum fun a _ => hu a
      _ = ((few n (k^2)).card : ℝ) * (2*((2:ℝ)^n)⁻¹) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (few_count n _) (by positivity)
  have hh2 := (hl.trans hm).trans hrhs
  have hdv : c / ((3:ℝ)^52)^(k^2) ≤ (16:ℝ)^(k^2)*(17/16 : ℝ)^n*(2*((2:ℝ)^n)⁻¹) := by
    simpa only [div_eq_mul_inv, inv_pow] using hh2
  rw [div_le_iff₀ (by positivity)] at hdv
  have conv : (16:ℝ)^(k^2)*(17/16 : ℝ)^n*(2*((2:ℝ)^n)⁻¹)*((3:ℝ)^52)^(k^2) = 2*r^(k^2) := by
    simp only [r,n,pow_mul,mul_pow,inv_pow]; ring
  rw [conv] at hdv
  have hkbig : k₀ ≤ k^2 := by nlinarith [Nat.mul_self_le_mul_self hk0]
  exact (not_lt_of_ge hdv) ((mul_lt_mul_of_pos_left (hk₀ (k^2) hkbig) (by norm_num : (0 : ℝ) < 2)).trans_eq (by ring))

