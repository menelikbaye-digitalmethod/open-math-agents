import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H2.R1.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H2.R1.H2
-- Credit: @hafidh561

/-!
Separate the arithmetic input (the functional equation of the completed Hasse--Weil L-function, in the
log-derivative form `(log G)' z + (log G)' (2 - z) = -a` near the centre `s = 1`) from the calculus.

The functional equation `Λ(s) = ε · exp(a (1 - s)) · Λ(2 - s)` of the completed L-function, written for the
regularized unit part `G` (the local unit of `F` at the zero of order `n` at `s = 1`), gives
`logDeriv G z + logDeriv G (2 - z) = -a` near `z = 1`. This is the Hasse--Weil functional equation: for
`K = ℚ` it is a theorem (modularity, Wiles--Taylor--Wiles--Breuil--Conrad--Diamond--Taylor), and for a general
number field it is the expected but still open functional equation of the L-function of `E` over `K`. That
arithmetic input is the two hypotheses below, split by `Module.finrank ℚ K = 1` (the modular case) and
`Module.finrank ℚ K ≠ 1` (the general case).

The step proved here is the purely analytic consequence, valid for every `K`: differentiating the constant sum
once gives `(log G)''(z) = (log G)''(2 - z)` near `1`, hence frequently in the punctured neighbourhood of `1`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1_H2_R1

open Filter Set
open scoped Topology

private lemma reflect_tendsto : Tendsto (fun z : ℂ => 2-z) (𝓝 (1 : ℂ)) (𝓝 (1 : ℂ)) := by
  have h : ContinuousAt (fun z : ℂ => 2-z) 1 := by fun_prop
  convert h.tendsto using 2
  norm_num

private lemma reflect_deriv (z : ℂ) : HasDerivAt (fun w : ℂ => 2-w) (-1) z :=
  (hasDerivAt_id z).const_sub (2 : ℂ)

/-- One differentiation of the constant-sum identity: the second logarithmic derivative of `G` is symmetric
about the centre `1`, frequently in every punctured neighbourhood of `1`. -/
private lemma symmetry_of_const_logDeriv {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 1) (h0 : G 1 ≠ 0)
    {a : ℝ} (h : ∀ᶠ z in 𝓝 (1 : ℂ), logDeriv G z + logDeriv G (2-z) = -(a:ℂ)) :
    ∃ᶠ z in 𝓝[≠] (1 : ℂ), deriv (logDeriv G) z = deriv (logDeriv G) (2-z) := by
  let q := logDeriv G
  let A : ℂ → ℂ := fun z => q z + q (2-z) + (a:ℂ)
  have hq : AnalyticAt ℂ q 1 := hG.deriv.div hG h0
  have hA0 : A =ᶠ[𝓝 (1 : ℂ)] fun _ => 0 := by
    filter_upwards [h] with z hz
    have hz' : q z + q (2-z) = -(a:ℂ) := hz
    simp only [A, hz']
    ring
  have hAd : deriv A =ᶠ[𝓝 (1 : ℂ)] fun _ => 0 := by
    filter_upwards [hA0.deriv] with z hz
    simpa using hz
  have hd : ∀ᶠ z in 𝓝 (1 : ℂ), HasDerivAt A (deriv q z - deriv q (2-z)) z := by
    have ev : ∀ᶠ z in 𝓝 (1 : ℂ), DifferentiableAt ℂ q z :=
      hq.eventually_analyticAt.mono fun _ h => h.differentiableAt
    filter_upwards [ev, reflect_tendsto.eventually ev] with z hz hr
    have hr' : HasDerivAt (fun w : ℂ => q (2-w)) (-deriv q (2-z)) z := by
      simpa only [mul_neg, mul_one, Function.comp_def] using hr.hasDerivAt.comp z (reflect_deriv z)
    have hsum : HasDerivAt (fun w : ℂ => q w + q (2-w)) (deriv q z + -deriv q (2-z)) z :=
      hz.hasDerivAt.add hr'
    have hconst : HasDerivAt (fun _ : ℂ => (a:ℂ)) 0 z := hasDerivAt_const z _
    have hfin : HasDerivAt A (deriv q z + -deriv q (2-z) + 0) z := hsum.add hconst
    simpa only [add_zero, sub_eq_add_neg] using hfin
  have hev : ∀ᶠ z in 𝓝 (1 : ℂ), deriv q z = deriv q (2-z) := by
    filter_upwards [hd, hAd] with z hz hz0
    rw [hz.deriv] at hz0
    exact sub_eq_zero.mp hz0
  exact (hev.filter_mono nhdsWithin_le_nhds).frequently

/-- The functional equation of the completed L-function in logarithmic form, for the regularized unit part
`G`, in the case `Module.finrank ℚ K = 1` (where it is a theorem: modularity of elliptic curves over `ℚ`). -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (F G : ℂ → ℂ) (n : ℕ),
    Module.finrank ℚ K = 1 →
    AnalyticOnNhd ℂ F {s | 1 / 2 < s.re} →
    (∀ s : ℂ, 3 / 2 < s.re → F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s) →
    AnalyticAt ℂ G 1 → G 1 ≠ 0 → (F =ᶠ[𝓝 (1 : ℂ)] fun z => (z-1)^n * G z) →
    ∃ a : ℝ, ∀ᶠ z in 𝓝 (1 : ℂ), logDeriv G z + logDeriv G (2-z) = -(a:ℂ)

/-- The same logarithmic functional equation for the regularized unit part `G` when
`Module.finrank ℚ K ≠ 1`: the functional equation of the L-function of `E` over a general number field. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (F G : ℂ → ℂ) (n : ℕ),
    Module.finrank ℚ K ≠ 1 →
    AnalyticOnNhd ℂ F {s | 1 / 2 < s.re} →
    (∀ s : ℂ, 3 / 2 < s.re → F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s) →
    AnalyticAt ℂ G 1 → G 1 ≠ 0 → (F =ᶠ[𝓝 (1 : ℂ)] fun z => (z-1)^n * G z) →
    ∃ a : ℝ, ∀ᶠ z in 𝓝 (1 : ℂ), logDeriv G z + logDeriv G (2-z) = -(a:ℂ)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1.H2 := by
  intro h1 h2 K _ _ _ E _ F G n hF hser hG hG1 hFG
  by_cases hk : Module.finrank ℚ K = 1
  · obtain ⟨a, ha⟩ := h1 K E F G n hk hF hser hG hG1 hFG
    exact symmetry_of_const_logDeriv hG hG1 ha
  · obtain ⟨a, ha⟩ := h2 K E F G n hk hF hser hG hG1 hFG
    exact symmetry_of_const_logDeriv hG hG1 ha

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1_H2_R1
