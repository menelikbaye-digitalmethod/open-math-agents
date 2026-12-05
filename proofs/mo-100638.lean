import OMAStatements.S_mo_100638

open OMA.S_mo_100638 MeasureTheory Set Filter
open scoped BigOperators Interval

namespace FairAllocationProof

private theorem weighted_constants {Ω Agent : Type*} [MeasurableSpace Ω] [Fintype Agent]
    {μ : Measure Ω} [IsFiniteMeasure μ] (c : Agent → ℝ)
    {a : Ω → Agent} (ha : measurablePieces a) :
    Integrable (fun x => c (a x)) μ ∧
      (∫ x, c (a x) ∂μ) = ∑ i, population μ a i * c i := by
  classical
  let part (i : Agent) := (piece a i).indicator (fun _ => c i)
  have hpart (i : Agent) : Integrable (part i) μ := (integrable_const _).indicator (ha i)
  have hsum : (fun x => c (a x)) = fun x => ∑ i, part i x := by
    funext x
    symm
    rw [Finset.sum_eq_single (a x)]
    · simp [part, piece]
    · intro i _ hi
      simp [part, piece, Ne.symm hi]
    · simp
  rw [hsum]
  refine ⟨integrable_finsetSum _ (fun i _ => hpart i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hpart i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [show part i = (piece a i).indicator (fun _ => c i) from rfl,
    integral_indicator_const _ (ha i)]
  rfl

private theorem log_certificate {Ω Agent : Type*} [MeasurableSpace Ω] [Fintype Agent]
    (μ : Measure Ω) [IsFiniteMeasure μ] (u : Agent → Ω → ℝ) (weights : Agent → ℝ)
    (a b : Ω → Agent) (ha : measurablePieces a) (hb : measurablePieces b)
    (hw : ∀ i, 0 < weights i) (hu : ∀ᵐ x ∂μ, ∀ i, 0 < u i x)
    (hmax : ∀ᵐ x ∂μ, ∀ i, weights i * u i x ≤ weights (a x) * u (a x) x)
    (hq : ∀ i, population μ a i = population μ b i)
    (ha_int : Integrable (fun x => Real.log (u (a x) x)) μ)
    (hb_int : Integrable (fun x => Real.log (u (b x) x)) μ) :
    logScore μ u b ≤ logScore μ u a ∧
      (logScore μ u b = logScore μ u a ↔
        (fun x => weights (b x) * u (b x) x) =ᵐ[μ] (fun x => weights (a x) * u (a x) x)) := by
  obtain ⟨hwa, hwa_eq⟩ := weighted_constants (μ := μ) (fun i => Real.log (weights i)) ha
  obtain ⟨hwb, hwb_eq⟩ := weighted_constants (μ := μ) (fun i => Real.log (weights i)) hb
  have hweights : (∫ x, Real.log (weights (a x)) ∂μ) = ∫ x, Real.log (weights (b x)) ∂μ := by
    rw [hwa_eq, hwb_eq]
    simp only [hq]
  let F := fun x => Real.log (u (a x) x) + Real.log (weights (a x))
  let G := fun x => Real.log (u (b x) x) + Real.log (weights (b x))
  have hF : Integrable F μ := ha_int.add hwa
  have hG : Integrable G μ := hb_int.add hwb
  have hF_log : F =ᵐ[μ] fun x => Real.log (weights (a x) * u (a x) x) := by
    filter_upwards [hu] with x hx
    simp [F, Real.log_mul (hw _).ne' (hx _).ne', add_comm]
  have hG_log : G =ᵐ[μ] fun x => Real.log (weights (b x) * u (b x) x) := by
    filter_upwards [hu] with x hx
    simp [G, Real.log_mul (hw _).ne' (hx _).ne', add_comm]
  have hgap : ∀ᵐ x ∂μ, 0 ≤ F x - G x := by
    filter_upwards [hF_log, hG_log, hu, hmax] with x hxF hxG hxpos hxmax
    rw [hxF, hxG]
    exact sub_nonneg.mpr
      (Real.log_le_log (mul_pos (hw _) (hxpos _)) (hxmax (b x)))
  have hInt : Integrable (fun x => F x - G x) μ := hF.sub hG
  have hIntegral : (∫ x, F x - G x ∂μ) = logScore μ u a - logScore μ u b := by
    unfold logScore
    rw [integral_sub hF hG]
    change (∫ x, Real.log (u (a x) x) + Real.log (weights (a x)) ∂μ) -
      (∫ x, Real.log (u (b x) x) + Real.log (weights (b x)) ∂μ) = _
    rw [integral_add ha_int hwa, integral_add hb_int hwb, hweights]
    ring
  refine ⟨?_, ?_⟩
  · exact sub_nonneg.mp (hIntegral ▸ integral_nonneg_of_ae hgap)
  · constructor
    · intro ht
      have hz : (∫ x, F x - G x ∂μ) = 0 := hIntegral.trans (sub_eq_zero.mpr ht.symm)
      have hae := (integral_eq_zero_iff_of_nonneg_ae hgap hInt).mp hz
      filter_upwards [hae, hF_log, hG_log, hu] with x hx hxF hxG hpos
      have heq : F x = G x := sub_eq_zero.mp hx
      rw [hxF, hxG] at heq
      exact le_antisymm
        ((Real.log_le_log_iff (mul_pos (hw _) (hpos _)) (mul_pos (hw _) (hpos _))).mp heq.symm.le)
        ((Real.log_le_log_iff (mul_pos (hw _) (hpos _)) (mul_pos (hw _) (hpos _))).mp heq.le)
    · intro heq
      have hgap_eq : (fun x => F x - G x) =ᵐ[μ] 0 := by
        filter_upwards [heq, hF_log, hG_log] with x hx hxF hxG
        change F x - G x = 0
        rw [hxF, hxG, hx, sub_self]
      have hzero := (integral_eq_zero_iff_of_nonneg_ae hgap hInt).mpr hgap_eq
      rw [hIntegral] at hzero
      exact (sub_eq_zero.mp hzero).symm

private theorem left_true (c : ℝ) : piece (leftCut c) true = Iic c := by
  ext x
  by_cases hx : x ≤ c <;> simp [piece, leftCut, hx]

private theorem left_false (c : ℝ) : piece (leftCut c) false = Ioi c := by
  ext x
  by_cases hx : x ≤ c
  · simp [piece, leftCut, not_lt_of_ge hx]
  · simp [piece, leftCut, lt_of_not_ge hx]

private theorem right_true (c : ℝ) : piece (rightCut c) true = Ioi c := by
  ext x
  by_cases hx : x ≤ c
  · simp [piece, rightCut, not_lt_of_ge hx]
  · simp [piece, rightCut, lt_of_not_ge hx]

private theorem right_false (c : ℝ) : piece (rightCut c) false = Iic c := by
  ext x
  by_cases hx : x ≤ c <;> simp [piece, rightCut, hx]

private theorem left_slice {c : ℝ} (hc : c ≤ 1) : Iic c ∩ Ioc 0 1 = Ioc 0 c := by
  ext x
  constructor
  · exact fun h => ⟨h.2.1, h.1⟩
  · exact fun h => ⟨h.2, h.1, h.2.trans hc⟩

private theorem right_slice {c : ℝ} (hc : 0 ≤ c) : Ioi c ∩ Ioc 0 1 = Ioc c 1 := by
  ext x
  constructor
  · exact fun h => ⟨h.1, h.2.2⟩
  · exact fun h => ⟨h.1, hc.trans_lt h.1, h.2⟩

private theorem density_cont (i : Bool) : Continuous (density i) :=
  continuous_const.add (continuous_const.mul continuous_id)

private theorem density_int (i : Bool) (l r : ℝ) :
    (∫ x in l..r, density i x) = (r - l) + 3 * (r ^ 2 - l ^ 2) := by
  have hconst : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume l r :=
    continuous_const.intervalIntegrable l r
  have hlin : IntervalIntegrable (fun x : ℝ => (6 : ℝ) * x) volume l r :=
    (continuous_const.mul continuous_id).intervalIntegrable l r
  unfold density
  rw [intervalIntegral.integral_add hconst hlin, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]
  ring

private theorem piece_values (a : ℝ → Bool) (i : Bool) (s : Set ℝ)
    (hs : MeasurableSet s) (ha : piece a i = s)
    {l r : ℝ} (hcut : s ∩ Ioc (0 : ℝ) 1 = Ioc l r) (hlr : l ≤ r) :
    population resource a i = r - l ∧
      payoff a i = (r - l) + 3 * (r ^ 2 - l ^ 2) := by
  constructor
  · rw [population, measureReal_def, resource, ha, Measure.restrict_apply hs, hcut,
      Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hlr)]
  · rw [payoff, resource, ha, Measure.restrict_restrict hs, hcut,
      ← intervalIntegral.integral_of_le hlr]
    exact density_int i l r

private theorem payoff_sum (a : ℝ → Bool) (ha : measurablePieces a) :
    payoff a true + payoff a false = 4 := by
  have hu (i : Bool) : Integrable (density i) resource :=
    ((density_cont i).intervalIntegrable 0 1).1
  have h₁ := (hu true).indicator (ha true)
  have h₂ := (hu false).indicator (ha false)
  unfold payoff
  rw [← integral_indicator (ha true), ← integral_indicator (ha false), ← integral_add h₁ h₂]
  have hsum : (fun x =>
      (piece a true).indicator (density true) x + (piece a false).indicator (density false) x) =
      density true := by
    funext x
    cases h : a x <;> simp [piece, h, density]
  rw [hsum]
  change (∫ x in Ioc (0 : ℝ) 1, density true x) = 4
  rw [← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num), density_int]
  norm_num

private theorem density_log_int : Integrable (fun x => Real.log (density true x)) resource := by
  have hc : ContinuousOn (fun x => Real.log (density true x)) (Icc (0 : ℝ) 1) := by
    apply (density_cont true).continuousOn.log
    intro x hx
    unfold density
    linarith only [hx.1]
  exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

private theorem interval_counterexample :
    let a := leftCut (2 / 3)
    let b := rightCut (1 / 3)
    measurablePieces a ∧ measurablePieces b ∧
    (∀ i, Continuous (density i) ∧ ∀ x ∈ Ioc (0 : ℝ) 1, 0 < density i x) ∧
    (∀ i, population resource a i = population resource b i) ∧
    payoff a true = 2 ∧ payoff a false = 2 ∧
    payoff b true = 10 / 3 ∧ payoff b false = 2 / 3 ∧
    (∀ c : ℝ → Bool, measurablePieces c → minimumPayoff c ≤ minimumPayoff a) ∧
    (∀ c : ℝ → Bool, Integrable (fun x => Real.log (density (c x) x)) resource ∧
      logScore resource density c = logScore resource density b) ∧
    minimumPayoff b < minimumPayoff a := by
  let a := leftCut (2 / 3)
  let b := rightCut (1 / 3)
  have ha1 := piece_values a true _ measurableSet_Iic (left_true (2 / 3))
    (left_slice (by norm_num)) (by norm_num)
  have ha0 := piece_values a false _ measurableSet_Ioi (left_false (2 / 3))
    (right_slice (by norm_num)) (by norm_num)
  have hb1 := piece_values b true _ measurableSet_Ioi (right_true (1 / 3))
    (right_slice (by norm_num)) (by norm_num)
  have hb0 := piece_values b false _ measurableSet_Iic (right_false (1 / 3))
    (left_slice (by norm_num)) (by norm_num)
  have ha : measurablePieces a := by
    intro i
    cases i
    · rw [left_false]
      exact measurableSet_Ioi
    · rw [left_true]
      exact measurableSet_Iic
  have hb : measurablePieces b := by
    intro i
    cases i
    · rw [right_false]
      exact measurableSet_Iic
    · rw [right_true]
      exact measurableSet_Ioi
  have heqa1 : payoff a true = 2 := ha1.2.trans (by norm_num)
  have heqa0 : payoff a false = 2 := ha0.2.trans (by norm_num)
  have heqb1 : payoff b true = 10 / 3 := hb1.2.trans (by norm_num)
  have heqb0 : payoff b false = 2 / 3 := hb0.2.trans (by norm_num)
  have hpop (i : Bool) : population resource a i = population resource b i := by
    cases i
    · rw [ha0.1, hb0.1]
      norm_num
    · rw [ha1.1, hb1.1]
      norm_num
  have hmin : minimumPayoff a = 2 := by simp only [minimumPayoff, heqa1, heqa0, min_self]
  refine ⟨ha, hb, fun i => ⟨density_cont i, ?_⟩, hpop, heqa1, heqa0, heqb1, heqb0, ?_, ?_, ?_⟩
  · intro x hx
    unfold density
    linarith only [hx.1]
  · intro c hc
    have hsum := payoff_sum c hc
    have lo := min_le_left (payoff c true) (payoff c false)
    have hi := min_le_right (payoff c true) (payoff c false)
    rw [hmin]
    unfold minimumPayoff
    linarith only [hsum, lo, hi]
  · intro c
    exact ⟨density_log_int, rfl⟩
  · rw [minimumPayoff, heqb1, heqb0, hmin]
    norm_num

end FairAllocationProof

theorem OMA.solution : type_of% @OMA.S_mo_100638.main :=
  ⟨by intro Ω Agent _ _; exact FairAllocationProof.log_certificate,
    FairAllocationProof.interval_counterexample⟩
