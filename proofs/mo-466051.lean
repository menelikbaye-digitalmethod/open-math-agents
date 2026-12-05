import OMAStatements.S_mo_466051
import Mathlib

open MeasureTheory Set Filter Topology

namespace OMA.P_mo_466051

open OMA.S_mo_466051

noncomputable def aT (n : ℕ) (u : ℝ) : ℝ :=
  (2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u)
      - 3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u))
      * Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u)))

lemma Phi_eq (u : ℝ) : Phi u = ∑' n : ℕ, aT n u := rfl

noncomputable def KK (lam : ℝ) : ℝ := 120 * Real.pi ^ 2 * Real.exp (|lam| ^ 3 + Real.pi + 2)

lemma KK_nonneg (lam : ℝ) : 0 ≤ KK lam := by unfold KK; positivity

lemma core (lam m u : ℝ) (hm1 : 1 ≤ m) (hu : 0 ≤ u) :
    Real.exp (lam * u ^ 2) *
      |(2 * Real.pi ^ 2 * m ^ 4 * Real.exp (9 * u) - 3 * Real.pi * m ^ 2 * Real.exp (5 * u))
        * Real.exp (-(Real.pi * m ^ 2 * Real.exp (4 * u)))| ≤
      120 * Real.pi ^ 2 * Real.exp (|lam| ^ 3 + Real.pi + 2) * Real.exp (-m)
        * Real.exp (-(Real.exp (4 * u) / 2)) := by
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have h4u : 4 * u + 1 ≤ Real.exp (4 * u) := Real.add_one_le_exp (4 * u)
  have hu3 : u ^ 3 ≤ 3 / 32 * Real.exp (4 * u) := by
    have h := Real.pow_div_factorial_le_exp (4 * u) (by linarith) 3
    norm_num [Nat.factorial] at h
    nlinarith [h]
  obtain ⟨t, ht⟩ : ∃ t, t = Real.exp (4 * u) := ⟨_, rfl⟩
  rw [← ht] at h4u hu3 ⊢
  have ht1 : 1 ≤ t := by linarith
  have h1 : |2 * Real.pi ^ 2 * m ^ 4 * Real.exp (9 * u) - 3 * Real.pi * m ^ 2 * Real.exp (5 * u)|
      ≤ 5 * Real.pi ^ 2 * m ^ 4 * Real.exp (9 * u) := by
    have hX : 0 ≤ Real.pi ^ 2 * m ^ 4 * Real.exp (9 * u) := by positivity
    have hq0 : 0 ≤ 3 * Real.pi * m ^ 2 * Real.exp (5 * u) := by positivity
    have a1 : Real.pi ≤ Real.pi ^ 2 := by nlinarith
    have a2 : m ^ 2 ≤ m ^ 4 := pow_le_pow_right₀ hm1 (by norm_num)
    have a3 : Real.exp (5 * u) ≤ Real.exp (9 * u) := Real.exp_le_exp.mpr (by linarith)
    have hq : 3 * Real.pi * m ^ 2 * Real.exp (5 * u) ≤ 3 * Real.pi ^ 2 * m ^ 4 * Real.exp (9 * u) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left a1 (by norm_num)) a2 (by positivity)
        (by positivity)) a3 (by positivity) (by positivity)
    rw [abs_le]; constructor <;> nlinarith
  have hlam : lam * u ^ 2 ≤ |lam| ^ 3 + 3 / 32 * t := by
    have e1 : lam * u ^ 2 ≤ |lam| * u ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self lam) (by positivity)
    have e2 : |lam| * u ^ 2 ≤ |lam| ^ 3 + u ^ 3 := by
      have hl := abs_nonneg lam
      rcases le_total |lam| u with h | h
      · nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg u), pow_nonneg hl 3]
      · nlinarith [mul_le_mul h h hu hl, pow_nonneg hu 3,
          mul_le_mul_of_nonneg_left (mul_le_mul h h hu hl) hl]
    linarith
  have h3 : Real.exp (9 * u) ≤ Real.exp (9 / 4 * t) := Real.exp_le_exp.mpr (by linarith)
  have h4 : m ^ 4 ≤ 24 * Real.exp m := by
    have h := Real.pow_div_factorial_le_exp m (by linarith) 4
    norm_num [Nat.factorial] at h
    linarith
  have hexpo : |lam| ^ 3 + 3 / 32 * t + m + 9 / 4 * t + -(Real.pi * m ^ 2 * t)
      ≤ |lam| ^ 3 + Real.pi + 2 + -m + -(t / 2) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hpi3.le) (by linarith : (0:ℝ) ≤ t),
      mul_nonneg hpi0.le (mul_nonneg (by nlinarith : (0:ℝ) ≤ m ^ 2 - 1)
        (by linarith : (0:ℝ) ≤ t - 1)),
      mul_nonneg (sub_nonneg.2 hpi3.le) (sq_nonneg m),
      mul_nonneg (by linarith : (0:ℝ) ≤ m - 1) (by linarith : (0:ℝ) ≤ m)]
  have hB : |2 * Real.pi ^ 2 * m ^ 4 * Real.exp (9 * u) - 3 * Real.pi * m ^ 2 * Real.exp (5 * u)|
      ≤ 5 * Real.pi ^ 2 * (24 * Real.exp m) * Real.exp (9 / 4 * t) :=
    h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h4 (by positivity)) h3 (by positivity)
      (by positivity))
  have hA : Real.exp (lam * u ^ 2) ≤ Real.exp (|lam| ^ 3 + 3 / 32 * t) := Real.exp_le_exp.mpr hlam
  calc _ = Real.exp (lam * u ^ 2) *
        |2 * Real.pi ^ 2 * m ^ 4 * Real.exp (9 * u) - 3 * Real.pi * m ^ 2 * Real.exp (5 * u)|
        * Real.exp (-(Real.pi * m ^ 2 * t)) := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]; ring
    _ ≤ Real.exp (|lam| ^ 3 + 3 / 32 * t) * (5 * Real.pi ^ 2 * (24 * Real.exp m)
          * Real.exp (9 / 4 * t)) * Real.exp (-(Real.pi * m ^ 2 * t)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hA hB (abs_nonneg _) (Real.exp_pos _).le)
          (Real.exp_pos _).le
    _ = 120 * Real.pi ^ 2 *
          Real.exp (|lam| ^ 3 + 3 / 32 * t + m + 9 / 4 * t + -(Real.pi * m ^ 2 * t)) := by
        simp only [Real.exp_add]; ring
    _ ≤ 120 * Real.pi ^ 2 * Real.exp (|lam| ^ 3 + Real.pi + 2 + -m + -(t / 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexpo) (by positivity)
    _ = _ := by simp only [Real.exp_add]; ring

lemma aT_bound (lam : ℝ) (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (lam * u ^ 2) * |aT n u| ≤
      KK lam * Real.exp (-(n : ℝ)) * Real.exp (-(Real.exp (4 * u) / 2)) := by
  have h := core lam ((n : ℝ) + 1) u (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]) hu
  refine h.trans ?_
  unfold KK
  have : Real.exp (-((n : ℝ) + 1)) ≤ Real.exp (-(n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity))
    (Real.exp_pos _).le

lemma aT_abs_le (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |aT n u| ≤ KK 0 * Real.exp (-(n : ℝ)) * Real.exp (-(Real.exp (4 * u) / 2)) := by
  have h := aT_bound 0 n hu
  rwa [zero_mul, Real.exp_zero, one_mul] at h

noncomputable def SS : ℝ := ∑' n : ℕ, Real.exp (-(n : ℝ))

noncomputable def BB (lam : ℝ) : ℝ := KK lam * SS

lemma BB_nonneg (lam : ℝ) : 0 ≤ BB lam :=
  mul_nonneg (KK_nonneg lam) (tsum_nonneg fun _ => (Real.exp_pos _).le)

lemma g_bound (lam : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    |Real.exp (lam * u ^ 2) * Phi u| ≤ BB lam * Real.exp (-(Real.exp (4 * u) / 2)) := by
  rw [Phi_eq, ← tsum_mul_left, ← Real.norm_eq_abs]
  have hS : HasSum (fun n : ℕ => KK lam * Real.exp (-(n : ℝ)) * Real.exp (-(Real.exp (4 * u) / 2)))
      (BB lam * Real.exp (-(Real.exp (4 * u) / 2))) := by
    unfold BB SS
    exact (Real.summable_exp_neg_nat.hasSum.mul_left (KK lam)).mul_right _
  refine tsum_of_norm_bounded hS (fun n => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact aT_bound lam n hu

lemma aT_summable {u : ℝ} (hu : 0 ≤ u) : Summable (fun n => aT n u) := by
  refine Summable.of_norm_bounded ((Real.summable_exp_neg_nat.mul_left (KK 0)).mul_right
    (Real.exp (-(Real.exp (4 * u) / 2)))) (fun n => ?_)
  rw [Real.norm_eq_abs]
  exact aT_abs_le n hu

lemma aT_pos (n : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 < aT n u := by
  unfold aT
  refine mul_pos ?_ (Real.exp_pos _)
  have hm : (1:ℝ) ≤ (n:ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have h95 : Real.exp (5 * u) ≤ Real.exp (9 * u) := Real.exp_le_exp.mpr (by linarith)
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have e5 : 0 < Real.exp (5 * u) := Real.exp_pos _
  have a1 : 3 * Real.pi < 2 * Real.pi ^ 2 := by nlinarith
  have a2 : ((n:ℝ) + 1) ^ 2 ≤ ((n:ℝ) + 1) ^ 4 := pow_le_pow_right₀ hm (by norm_num)
  have k1 : 3 * Real.pi * ((n:ℝ) + 1) ^ 2 * Real.exp (5 * u)
      < 2 * Real.pi ^ 2 * ((n:ℝ) + 1) ^ 2 * Real.exp (5 * u) :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right a1 (by positivity)) e5
  have k2 : 2 * Real.pi ^ 2 * ((n:ℝ) + 1) ^ 2 * Real.exp (5 * u)
      ≤ 2 * Real.pi ^ 2 * ((n:ℝ) + 1) ^ 4 * Real.exp (9 * u) :=
    mul_le_mul (mul_le_mul_of_nonneg_left a2 (by positivity)) h95 e5.le (by positivity)
  linarith

lemma Phi_pos {u : ℝ} (hu : 0 ≤ u) : 0 < Phi u := by
  rw [Phi_eq]
  exact (aT_summable hu).tsum_pos (fun n => (aT_pos n hu).le) 0 (aT_pos 0 hu)

lemma Phi_contOn : ContinuousOn Phi (Ioi 0) := by
  have : ContinuousOn (fun u => ∑' n : ℕ, aT n u) (Ioi 0) := by
    refine continuousOn_tsum (u := fun n : ℕ => KK 0 * Real.exp (-(n : ℝ))) (fun n => ?_) ?_ ?_
    · have hc : Continuous (aT n) := by unfold aT; fun_prop
      exact hc.continuousOn
    · exact Real.summable_exp_neg_nat.mul_left _
    · intro n u hu
      rw [Real.norm_eq_abs]
      refine (aT_abs_le n (le_of_lt hu)).trans ?_
      have h1 : Real.exp (-(Real.exp (4 * u) / 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by have := Real.exp_pos (4 * u); linarith)
      have h0 : 0 ≤ KK 0 * Real.exp (-(n : ℝ)) := mul_nonneg (KK_nonneg 0) (Real.exp_pos _).le
      nlinarith
  exact this

noncomputable def gg (lam : ℝ) (u : ℝ) : ℝ := Real.exp (lam * u ^ 2) * Phi u

noncomputable def ff (lam : ℝ) (z : ℂ) (u : ℝ) : ℂ :=
  ((gg lam u : ℝ) : ℂ) * (Complex.sin (z * u) / u)

lemma XiInv_eq (lam : ℝ) (z : ℂ) : XiInv lam z = 2 * ∫ u in Ioi (0:ℝ), ff lam z u := rfl

lemma gg_pos (lam : ℝ) {u : ℝ} (hu : 0 ≤ u) : 0 < gg lam u :=
  mul_pos (Real.exp_pos _) (Phi_pos hu)

lemma gg_contOn (lam : ℝ) : ContinuousOn (gg lam) (Ioi 0) :=
  ((by fun_prop : Continuous fun u : ℝ => Real.exp (lam * u ^ 2)).continuousOn).mul Phi_contOn

lemma gg_bound (lam : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    ‖((gg lam u : ℝ) : ℂ)‖ ≤ BB lam * Real.exp (-(Real.exp (4 * u) / 2)) := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact g_bound lam hu

lemma norm_cos_le (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp ‖w‖ := by
  have h2 : 2 * Complex.cos w = Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I) :=
    Complex.two_cos w
  have e1 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp ‖w‖ := by
    refine (Complex.norm_exp_le_exp_norm _).trans ?_
    simp [Complex.norm_I]
  have e2 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp ‖w‖ := by
    refine (Complex.norm_exp_le_exp_norm _).trans ?_
    simp [Complex.norm_I]
  have h3 : ‖2 * Complex.cos w‖ ≤ 2 * Real.exp ‖w‖ := by
    rw [h2]; exact (norm_add_le _ _).trans (by linarith)
  have h2n : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [norm_mul, h2n] at h3
  linarith

lemma norm_sin_le (w : ℂ) : ‖Complex.sin w‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
  have hd : ∀ x ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun t : ℝ => Complex.sin (t * w))
      (Complex.cos (x * w) * w) (Icc (0:ℝ) 1) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℂ => Complex.sin (y * w)) (Complex.cos (x * w) * w) (x : ℂ) :=
      (hasDerivAt_mul_const w).csin
    exact h1.comp_ofReal.hasDerivWithinAt
  have hb : ∀ x ∈ Ico (0:ℝ) 1, ‖Complex.cos (x * w) * w‖ ≤ Real.exp ‖w‖ * ‖w‖ := by
    intro x hx
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ((norm_cos_le _).trans (Real.exp_le_exp.mpr ?_))
      (norm_nonneg _)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
    nlinarith [mul_le_mul_of_nonneg_right hx.2.le (norm_nonneg w)]
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hd hb
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.sin_zero,
    sub_zero] at h
  linarith

lemma sin_div_bound (z : ℂ) {u : ℝ} (hu : 0 < u) :
    ‖Complex.sin (z * u) / u‖ ≤ ‖z‖ * Real.exp (‖z‖ * u) := by
  have hn : ‖z * (u : ℂ)‖ = ‖z‖ * u := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu, div_le_iff₀ hu]
  have h := norm_sin_le (z * u)
  rw [hn] at h
  linarith

noncomputable def CC (r : ℝ) : ℝ := ((r + 1) / 2 * Real.log ((r + 1) / 2) - (r + 1) / 2) / 2

lemma fenchel {a : ℝ} (ha : 0 < a) (s : ℝ) : a * s ≤ Real.exp s + a * Real.log a - a := by
  have h := Real.add_one_le_exp (s - Real.log a)
  rw [Real.exp_sub, Real.exp_log ha, le_div_iff₀ ha] at h
  nlinarith [h]

lemma decay_le (r : ℝ) (hr : 0 ≤ r) (u : ℝ) :
    Real.exp (-(Real.exp (4 * u) / 2)) * Real.exp (r * u) ≤
      Real.exp (CC r) * Real.exp (-u) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have := fenchel (a := (r + 1) / 2) (by linarith) (4 * u)
  unfold CC
  nlinarith [this]

lemma decay_integrable (r : ℝ) (hr : 0 ≤ r) :
    IntegrableOn (fun u => Real.exp (-(Real.exp (4 * u) / 2)) * Real.exp (r * u)) (Ioi 0) := by
  have hi : IntegrableOn (fun u : ℝ => Real.exp (CC r) * Real.exp (-u)) (Ioi 0) :=
    Integrable.const_mul (integrableOn_exp_neg_Ioi 0) _
  refine Integrable.mono' hi ?_ ?_
  · exact (by fun_prop : Continuous fun u : ℝ =>
      Real.exp (-(Real.exp (4 * u) / 2)) * Real.exp (r * u)).aestronglyMeasurable
  · refine Eventually.of_forall fun u => ?_
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact decay_le r hr u

lemma ff_contOn (lam : ℝ) (z : ℂ) : ContinuousOn (ff lam z) (Ioi 0) := by
  have h1 : ContinuousOn (fun u : ℝ => ((gg lam u : ℝ) : ℂ)) (Ioi 0) :=
    Complex.continuous_ofReal.comp_continuousOn (gg_contOn lam)
  have h2 : ContinuousOn (fun u : ℝ => Complex.sin (z * u) / u) (Ioi 0) := by
    apply ContinuousOn.div
    · exact (by fun_prop : Continuous fun u : ℝ => Complex.sin (z * u)).continuousOn
    · exact Complex.continuous_ofReal.continuousOn
    · intro u hu
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Set.mem_Ioi.mp hu))
  exact h1.mul h2

lemma ff_bound (lam : ℝ) (z : ℂ) {u : ℝ} (hu : 0 < u) :
    ‖ff lam z u‖ ≤ BB lam * ‖z‖ * (Real.exp (-(Real.exp (4 * u) / 2)) * Real.exp (‖z‖ * u)) := by
  unfold ff
  rw [norm_mul]
  calc _ ≤ (BB lam * Real.exp (-(Real.exp (4 * u) / 2))) * (‖z‖ * Real.exp (‖z‖ * u)) :=
        mul_le_mul (gg_bound lam hu.le) (sin_div_bound z hu) (norm_nonneg _)
          (mul_nonneg (BB_nonneg lam) (Real.exp_pos _).le)
    _ = _ := by ring

lemma ff_integrable (lam : ℝ) (z : ℂ) : IntegrableOn (ff lam z) (Ioi 0) := by
  have hi := Integrable.const_mul (decay_integrable ‖z‖ (norm_nonneg z)) (BB lam * ‖z‖)
  refine Integrable.mono' hi ((ff_contOn lam z).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
  exact ff_bound lam z hu

lemma hasDeriv (lam : ℝ) (z₀ : ℂ) :
    HasDerivAt (fun z => ∫ u in Ioi (0:ℝ), ff lam z u)
      (∫ u in Ioi (0:ℝ), ((gg lam u : ℝ) : ℂ) * Complex.cos (z₀ * u)) z₀ := by
  have hb := Integrable.const_mul (decay_integrable (‖z₀‖ + 1) (by positivity)) (BB lam)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball z₀ 1)
    (F' := fun z u => ((gg lam u : ℝ) : ℂ) * Complex.cos (z * u))
    (bound := fun u => BB lam * (Real.exp (-(Real.exp (4 * u) / 2)) * Real.exp ((‖z₀‖ + 1) * u)))
    (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z => Integrable.aestronglyMeasurable (ff_integrable lam z))
    (ff_integrable lam z₀) ?_ ?_ hb ?_).2
  · have h1 : ContinuousOn (fun u : ℝ => ((gg lam u : ℝ) : ℂ) * Complex.cos (z₀ * u)) (Ioi 0) :=
      (Complex.continuous_ofReal.comp_continuousOn (gg_contOn lam)).mul
        (by fun_prop : Continuous fun u : ℝ => Complex.cos (z₀ * u)).continuousOn
    exact h1.aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu z hz => ?_)
    have hu' : 0 < u := hu
    rw [norm_mul]
    have hz' : ‖z‖ ≤ ‖z₀‖ + 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have := norm_sub_norm_le z z₀
      linarith
    have hcos : ‖Complex.cos (z * u)‖ ≤ Real.exp ((‖z₀‖ + 1) * u) := by
      refine (norm_cos_le _).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu']
      exact mul_le_mul_of_nonneg_right hz' hu'.le
    calc _ ≤ (BB lam * Real.exp (-(Real.exp (4 * u) / 2))) * Real.exp ((‖z₀‖ + 1) * u) :=
          mul_le_mul (gg_bound lam hu'.le) hcos (norm_nonneg _)
            (mul_nonneg (BB_nonneg lam) (Real.exp_pos _).le)
      _ = _ := by ring
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu z _ => ?_)
    have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Set.mem_Ioi.mp hu))
    have h : HasDerivAt (fun x : ℂ => ((gg lam u : ℝ) : ℂ) * (Complex.sin (x * u) / u))
        (((gg lam u : ℝ) : ℂ) * (Complex.cos (z * u) * u / u)) z :=
      ((hasDerivAt_mul_const (u : ℂ)).csin.div_const (u : ℂ)).const_mul ((gg lam u : ℝ) : ℂ)
    rw [mul_div_assoc, div_self hu', mul_one] at h
    exact h

lemma diff (lam : ℝ) : Differentiable ℂ (XiInv lam) := fun z₀ =>
  ((hasDeriv lam z₀).const_mul 2).differentiableAt

lemma upper (lam : ℝ) (z : ℂ) :
    ‖XiInv lam z‖ ≤ 2 * (BB lam * ‖z‖) * Real.exp (CC ‖z‖) := by
  rw [XiInv_eq, norm_mul]
  have h2 : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [h2]
  have hint := decay_integrable ‖z‖ (norm_nonneg z)
  have h1 : ‖∫ u in Ioi (0:ℝ), ff lam z u‖ ≤
      ∫ u in Ioi (0:ℝ), BB lam * ‖z‖ * (Real.exp (-(Real.exp (4 * u) / 2)) * Real.exp (‖z‖ * u)) := by
    refine norm_integral_le_of_norm_le (Integrable.const_mul hint _) ?_
    exact (ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun u hu => ff_bound lam z hu)
  have h3 : ∫ u in Ioi (0:ℝ), BB lam * ‖z‖ * (Real.exp (-(Real.exp (4 * u) / 2)) * Real.exp (‖z‖ * u))
      ≤ ∫ u in Ioi (0:ℝ), BB lam * ‖z‖ * (Real.exp (CC ‖z‖) * Real.exp (-u)) := by
    refine setIntegral_mono_on (Integrable.const_mul hint _)
      (Integrable.const_mul (Integrable.const_mul (integrableOn_exp_neg_Ioi 0) _) _)
      measurableSet_Ioi ?_
    intro u _
    exact mul_le_mul_of_nonneg_left (decay_le _ (norm_nonneg z) u)
      (mul_nonneg (BB_nonneg lam) (norm_nonneg z))
  have h4 : ∫ u in Ioi (0:ℝ), BB lam * ‖z‖ * (Real.exp (CC ‖z‖) * Real.exp (-u))
      = BB lam * ‖z‖ * Real.exp (CC ‖z‖) := by
    rw [integral_const_mul, integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  linarith

lemma asym (B : ℝ) (hB : 0 ≤ B) (ε : ℝ) (hε : 0 < ε) : ∃ R : ℝ, ∀ r : ℝ, R ≤ r →
    2 * (B * r) * Real.exp (CC r) ≤ Real.exp (r ^ (1 + ε)) := by
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 2 / ε := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * B + q + 1 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; linarith
  refine ⟨max 1 (M ^ (2 / ε)), fun r hr => ?_⟩
  have hr1 : 1 ≤ r := le_trans (le_max_left _ _) hr
  have hr0 : 0 < r := by linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = r ^ (ε / 2) := ⟨_, rfl⟩
  have hXM : M ≤ X := by
    have h1 : M ^ (2 / ε) ≤ r := le_trans (le_max_right _ _) hr
    rw [hX]
    have e : 2 / ε * (ε / 2) = 1 := by
      rw [div_mul_div_comm, mul_comm 2 ε, div_self (mul_pos hε two_pos).ne']
    calc M = (M ^ (2 / ε)) ^ (ε / 2) := by rw [← Real.rpow_mul hM0, e, Real.rpow_one]
      _ ≤ r ^ (ε / 2) := Real.rpow_le_rpow (Real.rpow_nonneg hM0 _) h1 hε2.le
  have hX1 : 1 ≤ X := by rw [hM] at hXM; linarith
  have hlog : Real.log r ≤ q * X := by
    have h := Real.log_le_rpow_div hr0.le hε2
    have e : r ^ (ε / 2) / (ε / 2) = 2 / ε * r ^ (ε / 2) := by rw [div_div_eq_mul_div]; ring
    rw [e, ← hq, ← hX] at h
    exact h
  have hpow : r ^ (1 + ε) = r * (X * X) := by
    rw [hX, ← Real.rpow_add hr0, show ε / 2 + ε / 2 = ε by ring, Real.rpow_add hr0,
      Real.rpow_one]
  have hCC : CC r ≤ r * Real.log r / 2 := by
    unfold CC
    have ha : 0 < (r + 1) / 2 := by linarith
    have ha' : (r + 1) / 2 ≤ r := by linarith
    have hlog' : Real.log ((r + 1) / 2) ≤ Real.log r := Real.log_le_log ha ha'
    have hlr : 0 ≤ Real.log r := Real.log_nonneg hr1
    nlinarith [mul_le_mul_of_nonneg_left hlog' ha.le, mul_le_mul_of_nonneg_right ha' hlr]
  have hexp : 2 * (B * r) ≤ Real.exp (2 * (B * r)) := by
    linarith [Real.add_one_le_exp (2 * (B * r))]
  calc 2 * (B * r) * Real.exp (CC r) ≤ Real.exp (2 * (B * r)) * Real.exp (CC r) :=
        mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
    _ = Real.exp (2 * (B * r) + CC r) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (r ^ (1 + ε)) := by
        apply Real.exp_le_exp.mpr
        rw [hpow]
        have k1 : r * Real.log r ≤ r * (q * X) := mul_le_mul_of_nonneg_left hlog hr0.le
        have k2 : r * X * M ≤ r * X * X :=
          mul_le_mul_of_nonneg_left hXM (mul_nonneg hr0.le (by linarith))
        have k3 : 0 ≤ B * r * (X - 1) := mul_nonneg (mul_nonneg hB hr0.le) (by linarith)
        have k4 : 0 ≤ r * X := mul_nonneg hr0.le (by linarith)
        have k5 : 0 ≤ r * q * X := mul_nonneg (mul_nonneg hr0.le hq0) (by linarith)
        rw [hM] at k2
        nlinarith [k1, k2, k3, k4, k5, hCC]

noncomputable def hh (lam y u : ℝ) : ℝ := gg lam u * (Real.sinh (y * u) / u)

lemma gg_cont12 (lam : ℝ) : ContinuousOn (gg lam) (uIcc 1 2) := by
  rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)]
  exact (gg_contOn lam).mono (fun u hu => lt_of_lt_of_le one_pos hu.1)

lemma lower (lam : ℝ) {y : ℝ} (hy : 1 ≤ y) :
    (∫ u in (1:ℝ)..2, gg lam u) * Real.sinh y ≤ ‖XiInv lam ((y : ℂ) * Complex.I)‖ := by
  have hpt : ∀ u : ℝ, ff lam ((y : ℂ) * Complex.I) u = ((hh lam y u : ℝ) : ℂ) * Complex.I := by
    intro u
    unfold ff hh
    rw [show (y : ℂ) * Complex.I * (u : ℂ) = ((y * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.sin_mul_I]
    push_cast
    ring
  have hint : IntegrableOn (hh lam y) (Ioi 0) := by
    have h0 := ff_integrable lam ((y : ℂ) * Complex.I)
    have h2 : IntegrableOn (fun u => (ff lam ((y : ℂ) * Complex.I) u * (-Complex.I)).re) (Ioi 0) :=
      Integrable.re (Integrable.mul_const h0 _)
    refine h2.congr_fun (fun u _ => ?_) measurableSet_Ioi
    show (ff lam ((y : ℂ) * Complex.I) u * (-Complex.I)).re = hh lam y u
    rw [hpt u, mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, mul_one, Complex.ofReal_re]
  have hI : ∫ u in Ioi (0:ℝ), ff lam ((y : ℂ) * Complex.I) u
      = ∫ u in Ioi (0:ℝ), ((hh lam y u : ℝ) : ℂ) * Complex.I :=
    integral_congr_ae (Eventually.of_forall hpt)
  have hI2 : ∫ u in Ioi (0:ℝ), ((hh lam y u : ℝ) : ℂ) * Complex.I
      = ((∫ u in Ioi (0:ℝ), hh lam y u : ℝ) : ℂ) * Complex.I := by
    rw [integral_mul_const, integral_complex_ofReal]
  have h2n : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [XiInv_eq, hI, hI2, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, h2n]
  have hpos_on : ∀ u ∈ Ioi (0:ℝ), 0 ≤ hh lam y u := fun u hu => by
    have hu' : 0 < u := hu
    unfold hh
    exact mul_nonneg (gg_pos lam hu'.le).le
      (div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg (by linarith) hu'.le)) hu'.le)
  have hsub : Ioc (1:ℝ) 2 ⊆ Ioi 0 := Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi zero_le_one)
  have hmono : ∫ u in Ioc (1:ℝ) 2, hh lam y u ≤ ∫ u in Ioi (0:ℝ), hh lam y u := by
    refine setIntegral_mono_set hint ?_ hsub.eventuallyLE
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact hpos_on u hu
  have hgint : IntegrableOn (gg lam) (Ioc 1 2) := (gg_cont12 lam).intervalIntegrable.1
  have hcmp : ∫ u in Ioc (1:ℝ) 2, gg lam u * (Real.sinh y / 2) ≤ ∫ u in Ioc (1:ℝ) 2, hh lam y u := by
    refine setIntegral_mono_on (Integrable.mul_const hgint _) (hint.mono_set hsub)
      measurableSet_Ioc ?_
    intro u hu
    unfold hh
    have hu1 : 1 < u := hu.1
    have hu2 : u ≤ 2 := hu.2
    have hgpos := (gg_pos lam (by linarith : (0:ℝ) ≤ u)).le
    apply mul_le_mul_of_nonneg_left _ hgpos
    have hs : Real.sinh y ≤ Real.sinh (y * u) := Real.sinh_le_sinh.mpr (by nlinarith)
    have hs0 : 0 ≤ Real.sinh (y * u) := Real.sinh_nonneg_iff.mpr (by nlinarith)
    have hs2 : Real.sinh (y * u) / 2 ≤ Real.sinh (y * u) / u := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hu2 hs0]
    linarith
  have heq : ∫ u in Ioc (1:ℝ) 2, gg lam u * (Real.sinh y / 2)
      = (∫ u in (1:ℝ)..2, gg lam u) * (Real.sinh y / 2) := by
    rw [integral_mul_const, intervalIntegral.integral_of_le (by norm_num)]
  have habs := le_abs_self (∫ u in Ioi (0:ℝ), hh lam y u)
  linarith

end OMA.P_mo_466051

open OMA.P_mo_466051 in
theorem OMA.solution : type_of% @OMA.S_mo_466051.main := by
  intro lam
  refine ⟨diff lam, ?_, ?_⟩
  · intro ε hε
    obtain ⟨R, hR⟩ := asym (BB lam) (BB_nonneg lam) ε hε
    exact ⟨R, fun z hz => (upper lam z).trans (hR ‖z‖ hz)⟩
  · intro ε hε R
    have hc : 0 < ∫ u in (1:ℝ)..2, gg lam u := by
      apply intervalIntegral.intervalIntegral_pos_of_pos_on (gg_cont12 lam).intervalIntegrable
      · intro u hu
        exact gg_pos lam (by linarith [hu.1])
      · norm_num
    obtain ⟨c, hcdef⟩ : ∃ c, c = ∫ u in (1:ℝ)..2, gg lam u := ⟨_, rfl⟩
    rw [← hcdef] at hc
    obtain ⟨y, hydef⟩ : ∃ y : ℝ, y = max (max R 1) (max (2 ^ (1 / ε)) (8 / c)) := ⟨_, rfl⟩
    have hy1 : 1 ≤ y := by rw [hydef]; exact le_max_of_le_left (le_max_right R 1)
    have hyR : R ≤ y := by rw [hydef]; exact le_max_of_le_left (le_max_left R 1)
    have hy2 : 2 ^ (1 / ε) ≤ y := by rw [hydef]; exact le_max_of_le_right (le_max_left _ _)
    have hy8 : 8 / c ≤ y := by rw [hydef]; exact le_max_of_le_right (le_max_right _ _)
    have hy0 : 0 < y := by linarith
    have hnorm : ‖(y : ℂ) * Complex.I‖ = y := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0]
    refine ⟨(y : ℂ) * Complex.I, by rw [hnorm]; exact hyR, ?_⟩
    have hlow := lower lam hy1
    rw [← hcdef] at hlow
    refine lt_of_lt_of_le ?_ hlow
    rw [hnorm]
    have hyeps : y ^ (1 - ε) ≤ y / 2 := by
      have h2 : 2 ≤ y ^ ε := by
        calc (2:ℝ) = (2 ^ (1 / ε)) ^ ε := by
              rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one]
          _ ≤ y ^ ε := Real.rpow_le_rpow (by positivity) hy2 hε.le
      rw [Real.rpow_sub hy0, Real.rpow_one, div_le_div_iff₀ (Real.rpow_pos_of_pos hy0 ε)
        (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_left h2 hy0.le]
    have hsinh : Real.exp y / 4 ≤ Real.sinh y := by
      rw [Real.sinh_eq]
      have h1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h2 : 2 ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
      linarith
    have hE : 0 < Real.exp (y / 2) := Real.exp_pos _
    have h4 : 4 < c * Real.exp (y / 2) := by
      have h5 : y / 2 + 1 ≤ Real.exp (y / 2) := Real.add_one_le_exp (y / 2)
      have h6 : c * (8 / c) = 8 := by field_simp
      have h7 : 8 ≤ c * y := by
        have := mul_le_mul_of_nonneg_left hy8 hc.le
        linarith
      nlinarith
    have hsq : Real.exp y = Real.exp (y / 2) * Real.exp (y / 2) := by
      rw [← Real.exp_add, add_halves]
    calc Real.exp (y ^ (1 - ε)) ≤ Real.exp (y / 2) := Real.exp_le_exp.mpr hyeps
      _ < c * (Real.exp y / 4) := by
          rw [hsq]
          nlinarith [mul_lt_mul_of_pos_left h4 hE]
      _ ≤ c * Real.sinh y := mul_le_mul_of_nonneg_left hsinh hc.le
