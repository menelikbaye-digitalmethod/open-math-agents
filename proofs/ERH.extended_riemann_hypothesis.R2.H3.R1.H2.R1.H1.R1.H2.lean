import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H2_R1_H1_R1

/-
Copyright 2026 Anthropic, PBC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Adapted from lsernau/grh-lean, grh-compact, commit 72fead102f663d5c7a407964a13dc0cf9d977207.
Original proof by Levent Alpöge with Claude, shortened by Luke Sernau and colleagues.
Parent reduction by @deepqntm. The Laplace integral helpers follow the verified sibling port.
-/

/-!
# A good point for two Laplace transforms

Analytic continuation past the closed disc of radius 3 centered at 4 bounds the
exponentially weighted moments of each function. The moment of order ⌈t²/9⌉
then gives a point in the window for any coefficient between zero and exp(t).
-/

noncomputable section

namespace LaplaceWindow

open scoped Classical
open Complex Filter MeasureTheory Metric Nat ProbabilityTheory Real Set Topology

def Regular (E : ℝ → ℝ) : Prop :=
  Measurable E ∧ ∃ (C : ℝ) (Φ : ℂ → ℂ),
    (∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v) ∧
    (∀ s : ℂ, 2 < s.re → Φ s = ∫ v : ℝ in Ioi 0, E v * Complex.exp ((1 - s) * v)) ∧
    AnalyticOnNhd ℂ (fun s ↦ (s - 1) * Φ s) {s | 1 ≤ s.re}

variable {E : ℝ → ℝ} {s : ℂ}

/-- If `E` is measurable and `|E v| ≤ C e^v` for `v ≥ 0`, the transform
`∫₀^∞ E(v) e^{(1-s)v} dv` converges for `re s > 2`. -/
lemma integrableOn_laplace_of_abs_le {C : ℝ} (hE : Measurable E)
    (hE_growth : ∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v) (hs : 2 < s.re) :
    IntegrableOn (fun v : ℝ ↦ E v * Complex.exp ((1 - s) * v)) (Ioi 0) := by
  -- The integrand is bounded by `C * exp ((2 - re s) * v)`, whose exponent is negative.
  refine ((integrableOn_exp_mul_Ioi (sub_neg.2 hs) 0).const_mul C).mono' (by fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ ?_)
  calc
    ‖E v * cexp ((1 - s) * v)‖ = |E v| * ((1 - s.re) * v).exp := by simp [norm_exp]
    _ ≤ C * v.exp * ((1 - s.re) * v).exp := by grw [hE_growth v hv.le]
    _ = C * ((2 - s.re) * v).exp := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf

/-- For `re s > 0`, the Laplace transform of `t ^ k` at `s` is `k! / s ^ (k + 1)`. -/
lemma laplace_pow {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ∫ t : ℝ in Ioi 0, t ^ k * Complex.exp (-s * t) = k ! / s ^ (k + 1) := by
  -- Differentiate `∫₀^∞ exp (z t) dt = -1 / z` (for `re z < 0`) `k` times under the integral sign,
  -- reading the integral as a moment generating function, and put `z = -s`.
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hs_neg : (-s).re < 0 := neg_neg_of_pos hs
  have h_int : (-s).re ∈ interior (integrableExpSet id μ) :=
    interior_maximal (fun a ha ↦ integrableOn_exp_mul_Ioi ha 0) isOpen_Iio hs_neg
  have h_eq : EqOn (complexMGF id μ) (fun z ↦ -z⁻¹) {z | z.re < 0} :=
    fun z hz ↦ (integral_exp_mul_complex_Ioi hz 0).trans (by simp [neg_div])
  rw [show ∫ t : ℝ in Ioi 0, t ^ k * Complex.exp (-s * t) = iteratedDeriv k (complexMGF id μ) (-s)
      from (iteratedDeriv_complexMGF h_int k).symm,
    h_eq.iteratedDeriv_of_isOpen (isOpen_re_lt 0) k hs_neg]
  simp [iteratedDeriv_eq_iterate, zpow_sub₀ (neg_ne_zero.2 (ne_zero_of_re_pos hs)), neg_pow s,
    field, pow_succ]

/-- Removable singularity: if s ↦ (s − a)Ψ(s), with value 0 at a, is analytic on the disc of
radius ε about z, a ≠ z, and a, σ lie in that disc, then the Taylor series of Ψ at z
converges at σ. -/
lemma summable_taylor_of_removable {Ψ ε} {a z : ℂ} σ (D :
  AnalyticOnNhd ℂ (fun z ↦ (z - a) * Ψ z) (ball z ε)) (u : z ≠ a ∧ a ∈ ball z ε ∧ σ ∈ ball z ε) :
  Summable fun k ↦ (k ! : ℂ)⁻¹ • (σ - z) ^ k • iteratedDeriv k Ψ z := (hasSum_taylorSeries_on_ball
  ((differentiableOn_dslope (isOpen_ball.mem_nhds u.2.1)).2 D.differentiableOn) u.2.2
  ).summable.congr (by erw [(eqOn_dslope_sub_smul ..).iteratedDeriv_of_isOpen isOpen_ne · u.1])

/-- Differentiating the Laplace integral k times inserts the factor (-v)^k. -/
lemma iteratedDeriv_laplace {C : ℝ} {Φ : ℂ → ℂ} (hmeas : Measurable E)
    (hgrowth : ∀ v ≥ (0 : ℝ), |E v| ≤ C * v.exp)
    (htransform : ∀ s : ℂ, 2 < s.re →
      Φ s = ∫ v : ℝ in Ioi 0, E v * Complex.exp ((1 - s) * v)) (k : ℕ) :
    ∀ s : ℂ, 2 < s.re →
      let F (v : ℝ) := (-(v : ℂ)) ^ k * E v * Complex.exp ((1 - s) * v)
      IntegrableOn F (Ioi 0) ∧ iteratedDeriv k Φ s = ∫ v in Ioi 0, F v := by
  induction' k with k ih <;> intro s hs
  · simp [integrableOn_laplace_of_abs_le hmeas hgrowth, htransform s hs, hs]
  -- Use the kth moment at 2 + δ to dominate the derivative for Re z > 2 + 2δ.
  obtain ⟨δ, hδ, hδs⟩ := exists_pos_mul_lt (sub_pos.2 hs) 2
  have hright := (isOpen_re_gt _).mem_nhds hs
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    ((isOpen_re_gt _).mem_nhds (lt_tsub_iff_right.1 hδs))
    (.mono hright fun z hz ↦ (ih z hz).1.1) (ih s hs).1 (by fun_prop)
    (.mono (self_mem_ae_restrict (by simp)) fun v hv z hz ↦ ?_)
    ((ih (δ + 2) (by simpa)).1.norm.div_const δ)
    (.of_forall fun v z _ ↦ ((hasDerivAt_mul_const _).cexp.const_mul _).comp_const_sub ..)
  · simpa [iteratedDeriv_succ, pow_succ, ← mul_assoc, mul_right_comm] using! hdiff.imp id
      (fun hd ↦ (hd.congr_of_eventuallyEq (.mono hright fun z hz ↦ (ih z hz).2)).deriv)
  simp [abs_of_pos, le_div_iff₀, mul_assoc, norm_exp, *]
  grw [← hz.out, lt_add_one (v * δ), add_one_le_exp, ← Real.exp_add]
  bound

/-- At every radius just above 3, a single constant bounds all normalized moments. -/
lemma Regular.eventually_moment_le (h : Regular E) :
    ∀ᶠ R in 𝓝[>] 3, ∀ᶠ t in atTop, (∀ v ≥ 0, |E v| ≤ t * v.exp) ∧
      ∀ k : ℕ, let F (v : ℝ) := v ^ k * (-3 * v).exp * E v
        IntegrableOn F (Ioi 0) ∧ |∫ v in Ioi 0, F v| ≤ k ! * t / R ^ k := by
  obtain ⟨hmeas, C, Φ, hgrowth, htransform, hanalytic⟩ := h
  -- Compactness enlarges the entire disc of radius 3 into the open set of analyticity.
  obtain ⟨ε, hε, hdisc⟩ := (isCompact_closedBall (1 + 3) 3).exists_thickening_subset_open
    (isOpen_analyticAt ..) (hanalytic · <| by simpa using (re_le_norm _).trans ·)
  simp [hε] at hdisc
  filter_upwards [Ioo_mem_nhdsGT (by linarith : 3 < ε + 3)] with R ⟨hR, hRε⟩
  have hRpos : 0 < R := by linarith
  have hseries := summable_taylor_of_removable (1 + 3 + R) hdisc (by simp; grind)
  filter_upwards [mem_atTop C, mem_atTop (tsum _)] with t htC htSum
  refine ⟨fun v hv ↦ (hgrowth v hv).trans (by gcongr), fun k ↦ ?_⟩
  obtain ⟨hint, hderiv⟩ := iteratedDeriv_laplace hmeas hgrowth htransform k 4 (by norm_num)
  -- Bound the kth Taylor coefficient by the sum of the absolute values of all coefficients.
  dsimp only
  grw [← htSum, ← hseries.norm.le_tsum k (by bound)]
  norm_num [hderiv, neg_pow (ofReal _), mul_assoc, integrable_const_mul_iff, IntegrableOn,
    mul_comm (ofReal _)] at hint ⊢
  refine ⟨mod_cast hint.re, ?_⟩
  exact_mod_cast (by
    simp [field]
    rw [integral_const_mul, abs_mul, abs_pow, abs_of_pos hRpos]
    simp [mul_comm] : _)

/-- For every sufficiently large t, each coefficient in [0, exp t] has a good point in [t,t²]. -/
lemma Regular.exists_window_sub_mul_le {E F : ℝ → ℝ} (hE : Regular E) (hF : Regular F) :
    ∀ᶠ t in atTop, ∀ X ∈ Icc 0 t.exp,
      ∃ u ∈ Icc t (t ^ 2), E u - X * F u ≤ (-t).exp := by
  obtain ⟨R, hER, hFR, hR₃, hR₄⟩ := (hE.eventually_moment_le.and
    (hF.eventually_moment_le.and (Ioo_mem_nhdsGT (lt_add_one _)))).exists
  simp_rw [IntegrableOn, abs_le, forall_and] at hER hFR
  filter_upwards [hER, hFR, mem_atTop (99 / (R.log - .log 3)), mem_atTop 9]
    with t ⟨hEgrowth, hEint, hEmoment⟩ ⟨hFgrowth, hFint, hFmoment⟩ hthreshold ht X ⟨hX, hXt⟩
  let k := ⌈t ^ 2 / 9⌉₊
  have hRpos := three_pos.trans hR₃
  have hpower (r : ℝ) (hr : 0 < r) :
      ∫ v : ℝ in Ioi 0, v ^ k * (-r * v).exp = k ! / r ^ (k + 1) := by
    exact_mod_cast laplace_pow (s := (r : ℂ)) (by simpa) k
  have hpowerInt r hr := Integrable.of_integral_ne_zero ((hpower r hr).trans_ne (by simp; grind))
  have hcost : t + t * X + 1 ≤ t.exp * t.exp := by nlinarith [t.add_one_le_exp]
  by_contra! hbad
  -- The two positive exponentials cover the tails v < t and v > t² respectively.
  have hnonneg : 0 ≤ ∫ v in Ioi 0, v ^ k *
      ((-R * v).exp * (7 * t).exp + (-1 * v).exp * (2 * t - t ^ 2).exp +
        (-3 * v).exp * (E v - F v * X - (-t).exp)) := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro v (hv : 0 < v)
    apply mul_nonneg (pow_nonneg hv.le k)
    by_cases hwindow : v ∈ Icc t (t ^ 2)
    · have hdiff : 0 ≤ E v - F v * X - (-t).exp := by
        linarith [show (-t).exp < E v - F v * X by simpa [mul_comm] using hbad v hwindow]
      positivity
    grw [← neg_le_iff_add_nonneg, ← hEgrowth.1, hFgrowth.2, (by grind : -t ≤ v),
      (by ring : -_ = (-3 * v).exp * v.exp * (t + t * X + 1)), hcost, ← max_le_add_of_nonneg] <;>
      simp [← Real.exp_add, exp_nonneg, hv.le]
    contrapose! hwindow
    constructor <;> nlinarith
  -- Integrate the two tails explicitly and bound the signed part by the two kth moments.
  simp (disch := first | fun_prop (disch := simp [hRpos]) | simp [*]) [mul_add, mul_sub,
    ← mul_assoc, integral_add, integral_sub, integral_mul_const, hpower, -neg_mul] at hnonneg
  grw [hEmoment.2, ← hFmoment.1, (by ring : _ - _ * X = k ! * (t + t * X) / R ^ k),
    lt_add_one (t + _), hcost, add_sub, sub_pos] at hnonneg
  have hgap : 0 < R.log - Real.log 3 := sub_pos.mpr (Real.log_lt_log (by norm_num) hR₃)
  have ht0 : 0 ≤ t := by linarith
  have hk : t ^ 2 / 9 ≤ (k : ℝ) := Nat.le_ceil _
  have hk' : (k : ℝ) ≤ t ^ 2 / 9 + 1 := by
    linarith [(abs_le.mp (abs_sub_ceil_le (by positivity : 0 ≤ t ^ 2 / 9))).1]
  have hdecay : 11 * t ≤ (k : ℝ) * (R.log - Real.log 3) := by
    have h₁ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hgap).1 hthreshold) ht0
    have h₂ := mul_le_mul_of_nonneg_right hk hgap.le
    nlinarith only [h₁, h₂]
  have hlog : (k : ℝ) * Real.log 3 ≤ (k : ℝ) * 2 :=
    mul_le_mul_of_nonneg_left (by linarith [log_three_lt_d9]) k.cast_nonneg
  have ht_sq := mul_le_mul_of_nonneg_right ht ht0
  -- Each of the three positive terms is at most one third of the negative term in modulus.
  apply hnonneg.not_ge ((add_le_add_three ..).trans_eq (add_thirds _)) <;>
    simp (disch := positivity) [← log_le_log_iff, Real.log_mul, Real.log_div, Real.log_pow] <;>
    nlinarith only [hdecay, hk', hlog, ht_sq, ht, hgap, log_three_lt_d9]

end LaplaceWindow

end

theorem OMA.solution : OMA.R_ERH_extended_riemann_hypothesis_R2_H3_R1_H2_R1_H1_R1.H2 := by
  intro E F hE hF
  exact LaplaceWindow.Regular.exists_window_sub_mul_le (E := E) (F := F) hE hF
