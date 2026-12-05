import OMAStatements.S_oeis_a342070
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# A342070 via an explicit Chebyshev bound

Partial summation controls the difference of the two adjacent prime counts.
The remaining finite comparison stops just before the analytic cutoff.
-/

namespace OMA.R_oeis_a342070_R2

open Real MeasureTheory

/-- An explicit bound for Chebyshev's first function on the analytic range. -/
def H1 : Prop :=
  ∀ t : ℝ, 758711 ≤ t → |Chebyshev.theta t - t| ≤ 0.024 * t / Real.log t

/-- The last reversal and the absence of later reversals below the analytic cutoff. -/
def H2 : Prop :=
  (2 * (2 * 1323 : ℕ).primeCounting < (1323 : ℕ).primeCounting + (3 * 1323 : ℕ).primeCounting) ∧
  ∀ k : ℕ, 1323 < k → k < 758711 →
    (3*k).primeCounting - (2*k).primeCounting ≤ (2*k).primeCounting - k.primeCounting

theorem invLog_integrable {u v : ℝ} (hu : 1 < u) (huv : u ≤ v) :
    IntervalIntegrable (fun t => 1/log t) volume u v := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  rw [Set.uIcc_of_le huv] at ht
  have hp : 1 < t := hu.trans_le ht.1
  have hpos := (Real.log_pos hp).ne'
  exact ContinuousAt.continuousWithinAt
    (continuousAt_const.div (Real.continuousAt_log (by linarith)) hpos)

private theorem invLogSq_integrable {u v : ℝ} (hu : 1 < u) (huv : u ≤ v) :
    IntervalIntegrable (fun t => 1/(log t)^2) volume u v := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  rw [Set.uIcc_of_le huv] at ht
  have hp : 1 < t := hu.trans_le ht.1
  have hpos := (Real.log_pos hp).ne'
  exact ContinuousAt.continuousWithinAt
    (continuousAt_const.div ((Real.continuousAt_log (by linarith)).pow 2) (pow_ne_zero _ hpos))

private theorem theta_integrable {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v) :
    IntervalIntegrable (fun t => Chebyshev.theta t/(t*(log t)^2)) volume u v := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr
  exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq v).mono_set
    (Set.Icc_subset_Icc_left hu)

private theorem error_integral {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v) :
    IntervalIntegrable (fun t => (Chebyshev.theta t - t) / (t * (log t)^2)) volume u v ∧
    (∫ t in u..v, ((Chebyshev.theta t - t) / (t * (log t)^2))) =
      (∫ t in u..v, Chebyshev.theta t/(t*(log t)^2)) - (∫ t in u..v, 1/(log t)^2) := by
  have he (t : ℝ) (ht : t ∈ Set.uIcc u v) :
      ((Chebyshev.theta t - t) / (t * (log t)^2)) = Chebyshev.theta t/(t*(log t)^2) - 1/(log t)^2 := by
    rw [Set.uIcc_of_le huv] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hl := Real.log_pos (by linarith [ht.1] : 1 < t)
    field_simp
  have hθ := theta_integrable hu huv
  have hq := invLogSq_integrable (by linarith) huv
  refine ⟨(hθ.sub hq).congr (fun t ht => (he t (Set.uIoc_subset_uIcc ht)).symm), ?_⟩
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_sub hθ hq]

private theorem primitive_integral {u v : ℝ} (hu : 1 < u) (huv : u ≤ v) :
    (∫ t in u..v, 1/log t - 1/(log t)^2) = v/log v - u/log u := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    rw [Set.uIcc_of_le huv] at ht
    have ht' := hu.trans_le ht.1
    have ht0 : t ≠ 0 := by linarith
    have hl := Real.log_pos ht'
    apply (((hasDerivAt_id t).fun_div (Real.hasDerivAt_log ht0) hl.ne')).congr_deriv
    dsimp
    field_simp
  · exact (invLog_integrable hu huv).sub (invLogSq_integrable hu huv)

private theorem interval_identity {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (b.primeCounting:ℝ) - a.primeCounting =
      (∫ t in (a:ℝ)..b, 1/log t) +
      ((Chebyshev.theta b - b)/log b - (Chebyshev.theta a - a)/log a) + ∫ t in (a:ℝ)..b, ((Chebyshev.theta t - t) / (t * (log t)^2)) := by
  have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hb' := ha'.trans hab'
  have hA := Chebyshev.primeCounting_eq_theta_div_log_add_integral ha'
  have hB := Chebyshev.primeCounting_eq_theta_div_log_add_integral hb'
  rw [Nat.floor_natCast] at hA hB
  have hS := intervalIntegral.integral_add_adjacent_intervals
      (theta_integrable (u := 2) (v := a) le_rfl ha') (theta_integrable ha' hab')
  have hP := primitive_integral (by linarith : (1:ℝ) < a) hab'
  rw [intervalIntegral.integral_sub (invLog_integrable (by linarith) hab')
      (invLogSq_integrable (by linarith) hab')] at hP
  have hE := (error_integral ha' hab').2
  rw [sub_div (Chebyshev.theta (b : ℝ)) (b : ℝ) (log b),
    sub_div (Chebyshev.theta (a : ℝ)) (a : ℝ) (log a)]
  linarith only [hA,hB,hP,hS,hE]

/-- An error bound with a shared lower logarithm L on both endpoints. -/
theorem countInterval_error (H : H1) {a b : ℕ}
    (ha : 758711 ≤ a) (hab : a ≤ b) {L : ℝ} (hL : 0 < L) (hl : L ≤ log a) :
    let central := ∫ t in (a:ℝ)..b, 1/log t
    let radius := 0.024*((a:ℝ)+b)/L^2 + 0.024*((b:ℝ)-a)/L^3
    central-radius ≤ (b.primeCounting:ℝ) - a.primeCounting ∧
      (b.primeCounting:ℝ) - a.primeCounting ≤ central+radius := by
  have ha' : (758711:ℝ) ≤ a := by exact_mod_cast ha
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hll {t : ℝ} (ht : (a:ℝ) ≤ t) : L ≤ log t :=
    hl.trans (Real.log_le_log (by linarith) ht)
  have he {t : ℝ} (ht : (a:ℝ) ≤ t) : |(Chebyshev.theta t - t)| ≤ 0.024*t/log t := by
    exact H t (ha'.trans ht)
  have hend {t : ℝ} (ht : (a:ℝ) ≤ t) : |(Chebyshev.theta t - t)/log t| ≤ 0.024*t/L^2 := by
    have hp := hL.trans_le (hll ht)
    rw [abs_div, abs_of_pos hp]
    calc
      _ ≤ (0.024*t/log t)/log t := div_le_div_of_nonneg_right (he ht) hp.le
      _ = 0.024*t/(log t)^2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by linarith [ha'.trans ht]) (by positivity)
        (pow_le_pow_left₀ hL.le (hll ht) _)
  have hdensity {t : ℝ} (ht : (a:ℝ) ≤ t) : |((Chebyshev.theta t - t) / (t * (log t)^2))| ≤ 0.024/L^3 := by
    have ht0 : 0 < t := by linarith
    have hp := hL.trans_le (hll ht)
    rw [abs_div, abs_of_pos (show 0 < t*(log t)^2 by positivity)]
    calc
      _ ≤ (0.024*t/log t)/(t*(log t)^2) := div_le_div_of_nonneg_right (he ht) (by positivity)
      _ = 0.024/(log t)^3 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ hL.le (hll ht) _)
  have hi := (error_integral (by linarith : (2:ℝ) ≤ a) hab').1
  have hc (c : ℝ) : IntervalIntegrable (fun _ => c) volume (a:ℝ) b := intervalIntegrable_const
  have hiU := intervalIntegral.integral_mono_on hab' hi (hc (0.024/L^3))
    (fun t ht => (abs_le.mp (hdensity ht.1)).2)
  have hiL := intervalIntegral.integral_mono_on hab' (hc (-(0.024/L^3))) hi
    (fun t ht => (abs_le.mp (hdensity ht.1)).1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hiU hiL
  have hEndsA := abs_le.mp (hend (t := a) le_rfl)
  have hEndsB := abs_le.mp (hend (t := b) hab')
  have h := interval_identity (by omega : 2 ≤ a) hab
  obtain ⟨hAL,hAU⟩ := hEndsA
  obtain ⟨hBL,hBU⟩ := hEndsB
  constructor <;> ring_nf at h hiU hiL hAL hAU hBL hBU ⊢ <;>
    linarith only [h,hiU,hiL,hAL,hAU,hBL,hBU]

private theorem difference_integrals {x : ℝ} (hx : 1 < x) (hL : 13 ≤ log x) :
    (0.4:ℝ) * x / ((6/5)*log x)^2 ≤
      (∫ t in x..2*x, 1/log t) - ∫ t in 2*x..3*x, 1/log t := by
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < log x := by linarith
  have hmainLog : (0.4:ℝ) ≤ log 3 - log 2 := by
    linarith [Real.log_three_gt_d9,Real.log_two_lt_d9]
  have hlog3 : log (3:ℝ) < 2 := by linarith [Real.log_three_lt_d9]
  have hcond (t : ℝ) (ht : t ∈ Set.Icc x (2*x)) :
      (0.4:ℝ) / ((6/5)*log x)^2 ≤ 1/log t - 1/log (t+x) := by
    have ht0 : 0 < t := hx0.trans_le ht.1
    have htx0 : 0 < t+x := by positivity
    have L₁ := Real.log_pos (hx.trans_le ht.1)
    have L₂ := Real.log_pos (by linarith [ht.1] : 1 < t+x)
    have hu₂ : log (t+x) ≤ (6/5)*log x := by
      have hm := Real.log_le_log htx0 (show t+x ≤ 3*x by linarith [ht.2])
      rw [Real.log_mul (by norm_num : (3:ℝ) ≠ 0) hx0.ne'] at hm
      linarith
    have hu₁ : log t ≤ (6/5)*log x := (Real.log_le_log ht0 (by linarith)).trans hu₂
    have hd : (0.4:ℝ) ≤ log (t+x)-log t := by
      have hrat : (3:ℝ)/2 ≤ (t+x)/t := (le_div_iff₀ ht0).mpr (by linarith [ht.2])
      have hlog := Real.log_le_log (by positivity : (0:ℝ)<3/2) hrat
      rw [Real.log_div (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0),
        Real.log_div htx0.ne' ht0.ne'] at hlog
      exact hmainLog.trans hlog
    calc
      _ ≤ (0.4:ℝ)/(log t*log (t+x)) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        simpa [pow_two] using mul_le_mul hu₁ hu₂ L₂.le (by positivity : 0 ≤ (6/5)*log x)
      _ ≤ (log (t+x)-log t)/(log t*log (t+x)) := div_le_div_of_nonneg_right hd (by positivity)
      _ = _ := by field_simp [L₁.ne', L₂.ne'] <;> ring
  have hleft : IntervalIntegrable (fun t : ℝ => 1/log t) volume x (2*x) := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le (by linarith : x ≤ 2*x)] at ht
    have h : 1 < t := hx.trans_le ht.1
    exact ContinuousAt.continuousWithinAt
      (continuousAt_const.div (Real.continuousAt_log (by linarith)) (Real.log_pos h).ne')
  have hright : IntervalIntegrable (fun t : ℝ => 1/log (t+x)) volume x (2*x) := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le (by linarith : x ≤ 2*x)] at ht
    have h : 1 < t+x := by linarith [ht.1]
    have hs : ContinuousAt (fun u : ℝ => u+x) t := continuousAt_id.add continuousAt_const
    have hl : ContinuousAt (fun u : ℝ => log (u+x)) t :=
      (Real.continuousAt_log (x := t+x) (by linarith)).comp' (f := fun u : ℝ => u+x) (x := t) hs
    exact ContinuousAt.continuousWithinAt (continuousAt_const.div hl (Real.log_pos h).ne')
  have hInt := intervalIntegral.integral_mono_on (by linarith : x ≤ 2*x)
    (intervalIntegrable_const (c := (0.4:ℝ)/((6/5)*log x)^2))
    (hleft.sub hright) hcond
  have hchange := intervalIntegral.integral_comp_add_right (a := x) (b := 2*x)
    (f := fun t : ℝ => 1/log t) x
  rw [intervalIntegral.integral_sub hleft hright, hchange,
    intervalIntegral.integral_const, smul_eq_mul,
    show x+x = 2*x by ring, show 2*x+x = 3*x by ring,
    show 2*x-x=x by ring] at hInt
  have he : x*(0.4/((6/5)*log x)^2) = 0.4*x/((6/5)*log x)^2 := by ring
  simpa only [he] using hInt

theorem no_reversal_tail (H : H1) {k : ℕ} (hk : 758711 ≤ k) :
    (3*k).primeCounting - (2*k).primeCounting ≤ (2*k).primeCounting - k.primeCounting := by
  have hkR : (758711:ℝ) ≤ k := by exact_mod_cast hk
  have hx : (1:ℝ) < k := by linarith
  let L := log (k:ℝ)
  have hL : 13 ≤ L := by
    have h0 := Real.log_le_log (show (0:ℝ) < 2^19 by positivity)
      (show (2:ℝ)^19 ≤ k by linarith)
    rw [Real.log_pow] at h0
    norm_num at h0
    dsimp [L]
    linarith [Real.log_two_gt_d9]
  have hpos : 0 < L := by linarith
  have l1 := (countInterval_error H hk (by omega : k ≤ 2*k) hpos (le_refl L)).1
  have h2 : L ≤ log ((2*k : ℕ):ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast (show k ≤ 2*k by omega))
  have r2 := (countInterval_error H (by omega : 758711 ≤ 2*k) (by omega : 2*k ≤ 3*k) hpos h2).2
  have hMain := difference_integrals hx hL
  change 0.4*(k:ℝ)/((6/5)*L)^2 ≤
    (∫ t in (k:ℝ)..2*k, 1/log t) - ∫ t in (2:ℝ)*k..3*k, 1/log t at hMain
  have hSlack :
      (0.024:ℝ)*(8*k)/L^2 + 0.024*(2*k)/L^3 ≤ 0.4*k/((6/5)*L)^2 := by
    apply sub_nonneg.mp
    have e : 0.4*(k:ℝ)/((6/5)*L)^2 -
        (0.024*(8*k)/L^2 + 0.024*(2*k)/L^3) =
        k*((0.4/(6/5)^2-0.192)*L-0.048)/L^3 := by
      field_simp [hpos.ne'] <;> ring
    rw [e]
    refine div_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) (by positivity)
    norm_num
    linarith
  push_cast at l1 r2
  have hR : ((3*k).primeCounting:ℝ) - (2*k).primeCounting ≤
      ((2*k).primeCounting:ℝ) - k.primeCounting := by
    ring_nf at l1 r2 hMain hSlack ⊢
    linarith only [l1,r2,hMain,hSlack]
  have hNat : (3*k).primeCounting + k.primeCounting ≤ 2*(2*k).primeCounting := by
    exact_mod_cast (show ((3*k).primeCounting:ℝ) + k.primeCounting ≤
      2*((2*k).primeCounting:ℝ) by linarith)
  omega

/-- Same prime-count translation as the accepted A342070 reduction. -/
theorem primesIn_eq {a b : ℕ} (h : a ≤ b) :
    OMA.S_oeis_a342070.primesIn (a+1) b = b.primeCounting - a.primeCounting := by
  have hsub : a.primesLE ⊆ b.primesLE := Nat.primesLE_mono h
  have hs : (Finset.Icc (a+1) b).filter Nat.Prime = b.primesLE \ a.primesLE := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hlo,hup⟩,hp⟩
      exact ⟨⟨hup,hp⟩,fun h => (not_le.mpr hlo) h.1⟩
    · rintro ⟨⟨hup,hp⟩,hn⟩
      exact ⟨⟨Nat.lt_of_not_ge (fun h => hn ⟨h,hp⟩),hup⟩,hp⟩
  unfold OMA.S_oeis_a342070.primesIn
  rw [hs, Finset.card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a342070.main := by
  intro analytic finite
  refine ⟨?_, ?_⟩
  · change OMA.S_oeis_a342070.primesIn (1323+1) (2*1323) <
      OMA.S_oeis_a342070.primesIn (2*1323+1) (3*1323)
    rw [primesIn_eq (by decide : 1323 ≤ 2*1323), primesIn_eq (by decide : 2*1323 ≤ 3*1323)]
    have hl := Nat.monotone_primeCounting (show 1323 ≤ 2*1323 by decide)
    have hu := Nat.monotone_primeCounting (show 2*1323 ≤ 3*1323 by decide)
    have h := finite.1
    omega
  intro k hrev
  change k ≤ 1323
  by_contra! hlast
  change OMA.S_oeis_a342070.primesIn (k+1) (2*k) <
    OMA.S_oeis_a342070.primesIn (2*k+1) (3*k) at hrev
  rw [primesIn_eq (by omega : k ≤ 2*k), primesIn_eq (by omega : 2*k ≤ 3*k)] at hrev
  by_cases hk : k < 758711
  · exact (not_lt_of_ge (finite.2 k hlast hk)) hrev
  · exact (not_lt_of_ge (no_reversal_tail analytic (by omega))) hrev

end OMA.R_oeis_a342070_R2
