import OMAStatements.S_mo_336461
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
Proof of `OMA.S_mo_336461.main` (MathOverflow 336461 — Non-existence of a parametrically
compatible metric to a complete geodesible vector field on `ℝ² \ {p, q}`).

Given distinct punctures `p ≠ q` in `ℝ²`, let `M = ℝ² \ {p, q}` and define
  `ρ(x) = (x.1 - q.1)² + (x.2 - q.2)²`,
  `X(x) = (ρ(x) * (-(x.2 - p.2)), ρ(x) * (x.1 - p.1))`.

1. **Completeness on `M`**: `X` is tangent to circles centered at `p` of radius `r₀ = ‖x₀ - p‖ > 0`.
   * If `r₀ ≠ L := ‖q - p‖`, then `ρ` is uniformly bounded above and below on the circle `r = r₀`,
     so `Φ(φ) = ∫_{φ₀}^φ dψ / ρ(p + r₀ e^{iψ})` is a global diffeomorphism `ℝ → ℝ`, whose inverse
     `θ(t) = Φ⁻¹(t)` yields a global integral curve `γ(t) = p + r₀ e^{i θ(t)}` in `M`.
   * If `r₀ = L`, then `ρ(p + L e^{iθ}) = 4 L² sin²((θ - θ_q)/2)`, and the explicit global curve
     `θ(t) = θ_q + π + 2 arctan(2 L² t + c₀)` stays strictly in `(θ_q, θ_q + 2π)` for all `t ∈ ℝ`,
     never hitting `q`.
2. **Geodesible foliation**: Rescaling `X` by `λ(x) = 1 / ρ(x) > 0` yields the rotation field
   `Y(x) = (-(x.2 - p.2), x.1 - p.1)`, which is a unit-speed geodesic vector field on `M` for the
   flat cylinder metric `g₀(x) = (1 / ‖x - p‖²) (dx² + dy²)`.
3. **No parametrically compatible metric**: Suppose `g` is a smooth Riemannian metric on `M`
   making all trajectories of `X` unit-speed geodesics. Then the dual 1-form `ω = g(X, ·)` satisfies
   `ω(X) = 1` and, from the Euler–Lagrange geodesic equations plus `∂_i(ω(X)) = 0`, is closed
   (`∂_x ω₂ - ∂_y ω₁ = 0`) everywhere on `M`. By Fubini and FTC on the annulus `[L/10, 9L/10] × [0, 2π]`,
   the circulation `I(r) = ∫_0^{2π} dθ / (r² + L² - 2 r L cos(θ - θ_q))` must be equal at
   `r₁ = L/10` and `r₂ = 9L/10`. Yet `I(L/10) ≤ 200π / (81 L²) < 10 / L² ≤ I(9L/10)`, contradiction.
-/

namespace OMA.P_mo_336461

open OMA.S_mo_336461 MeasureTheory Filter
open scoped ContDiff Topology

private def sqDist (a x : ℝ × ℝ) : ℝ :=
  (x.1 - a.1) ^ 2 + (x.2 - a.2) ^ 2

private lemma sqDist_pos_of_ne {a x : ℝ × ℝ} (h : x ≠ a) : 0 < sqDist a x := by
  unfold sqDist
  by_contra hle
  push Not at hle
  have h1 : x.1 - a.1 = 0 := by nlinarith
  have h2 : x.2 - a.2 = 0 := by nlinarith
  apply h
  ext <;> linarith

private lemma sqDist_ne_zero_of_ne {a x : ℝ × ℝ} (h : x ≠ a) : sqDist a x ≠ 0 :=
  (sqDist_pos_of_ne h).ne'

private def Xvf (p q x : ℝ × ℝ) : ℝ × ℝ :=
  (sqDist q x * (-(x.2 - p.2)), sqDist q x * (x.1 - p.1))

private def Yvf (p x : ℝ × ℝ) : ℝ × ℝ :=
  (-(x.2 - p.2), x.1 - p.1)

private noncomputable def lamFun (q x : ℝ × ℝ) : ℝ :=
  (sqDist q x)⁻¹

private noncomputable def g0 (p : ℝ × ℝ) : MetricField where
  g11 := fun x => (sqDist p x)⁻¹
  g12 := fun _ => 0
  g22 := fun x => (sqDist p x)⁻¹

private lemma isOpen_puncturedPlane (p q : ℝ × ℝ) : IsOpen (puncturedPlane p q) := by
  have h : puncturedPlane p q = ({p} : Set (ℝ × ℝ))ᶜ ∩ ({q} : Set (ℝ × ℝ))ᶜ := by
    ext x; simp [puncturedPlane]
  rw [h]
  exact isClosed_singleton.isOpen_compl.inter isClosed_singleton.isOpen_compl

private lemma contDiff_sqDist (a : ℝ × ℝ) : ContDiff ℝ ∞ (sqDist a) := by
  unfold sqDist
  exact ((contDiff_fst.sub contDiff_const).pow 2).add ((contDiff_snd.sub contDiff_const).pow 2)

private lemma contDiff_Xvf (p q : ℝ × ℝ) : ContDiff ℝ ∞ (Xvf p q) := by
  unfold Xvf
  exact ((contDiff_sqDist q).mul (contDiff_snd.sub contDiff_const).neg).prodMk
    ((contDiff_sqDist q).mul (contDiff_fst.sub contDiff_const))

private lemma Xvf_ne_zero {p q x : ℝ × ℝ} (hx : x ∈ puncturedPlane p q) : Xvf p q x ≠ 0 := by
  intro h0
  have h1 := congr_arg Prod.fst h0
  have h2 := congr_arg Prod.snd h0
  simp only [Xvf, Prod.fst_zero, Prod.snd_zero, mul_eq_zero] at h1 h2
  have hq : sqDist q x ≠ 0 := sqDist_ne_zero_of_ne hx.2
  have hx2 : x.2 = p.2 := by
    rcases h1 with h | h
    · exact absurd h hq
    · linarith
  have hx1 : x.1 = p.1 := by
    rcases h2 with h | h
    · exact absurd h hq
    · linarith
  exact hx.1 (Prod.ext hx1 hx2)

-- Polar representation of any nonzero vector `v = (v.1, v.2) ≠ (0, 0)` in `ℝ × ℝ`.
private lemma exists_polar {v : ℝ × ℝ} (hv : v ≠ 0) :
    ∃ (r θ : ℝ), 0 < r ∧ r ^ 2 = v.1 ^ 2 + v.2 ^ 2 ∧
      v.1 = r * Real.cos θ ∧ v.2 = r * Real.sin θ := by
  let z : ℂ := ⟨v.1, v.2⟩
  have hz : z ≠ 0 := by
    intro h0; apply hv
    ext
    · simpa [z] using congr_arg Complex.re h0
    · simpa [z] using congr_arg Complex.im h0
  refine ⟨‖z‖, Complex.arg z, norm_pos_iff.mpr hz, ?_, ?_, ?_⟩
  · rw [Complex.sq_norm, Complex.normSq_apply]; simp [z, sq]
  · have h := Complex.cos_arg hz
    have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    field_simp [hn] at h
    exact h.symm.trans (mul_comm _ _)
  · have h := Complex.sin_arg z
    have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    field_simp [hn] at h
    exact h.symm.trans (mul_comm _ _)

private lemma sqDist_polar (p q : ℝ × ℝ) {L θq : ℝ}
    (hq1 : q.1 - p.1 = L * Real.cos θq) (hq2 : q.2 - p.2 = L * Real.sin θq)
    (r θ : ℝ) :
    sqDist q (p.1 + r * Real.cos θ, p.2 + r * Real.sin θ) =
      r ^ 2 + L ^ 2 - 2 * r * L * Real.cos (θ - θq) := by
  unfold sqDist
  have h1 : p.1 + r * Real.cos θ - q.1 = r * Real.cos θ - L * Real.cos θq := by linarith
  have h2 : p.2 + r * Real.sin θ - q.2 = r * Real.sin θ - L * Real.sin θq := by linarith
  rw [h1, h2, Real.cos_sub]
  have hc1 := Real.sin_sq_add_cos_sq θ
  have hc2 := Real.sin_sq_add_cos_sq θq
  nlinarith

-- Part 1: Completeness of `Xvf p q` on `puncturedPlane p q`.
private lemma complete_case_ne {L θq r0 φ0 : ℝ}
    (hL : 0 < L) (hr0 : 0 < r0) (hne : r0 ≠ L) :
    ∃ θ : ℝ → ℝ, θ 0 = φ0 ∧
      ∀ t : ℝ, HasDerivAt θ (r0 ^ 2 + L ^ 2 - 2 * r0 * L * Real.cos (θ t - θq)) t := by
  let w : ℝ → ℝ := fun s => r0 ^ 2 + L ^ 2 - 2 * r0 * L * Real.cos (s - θq)
  have hw_cont : Continuous w :=
    continuous_const.sub (continuous_const.mul (Real.continuous_cos.comp (continuous_id.sub continuous_const)))
  have hw_lo : ∀ s : ℝ, (r0 - L) ^ 2 ≤ w s := fun s => by
    have hle : Real.cos (s - θq) ≤ 1 := Real.cos_le_one _
    unfold w; nlinarith [mul_pos hr0 hL]
  have hw_hi : ∀ s : ℝ, w s ≤ (r0 + L) ^ 2 := fun s => by
    have hge : -1 ≤ Real.cos (s - θq) := Real.neg_one_le_cos _
    unfold w; nlinarith [mul_pos hr0 hL]
  have hw_pos : ∀ s : ℝ, 0 < w s := fun s =>
    lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (hw_lo s)
  have hc_pos : 0 < ((r0 + L) ^ 2)⁻¹ := inv_pos.mpr (by positivity)
  have hinv_cont : Continuous (fun s => (w s)⁻¹) :=
    hw_cont.inv₀ (fun s => (hw_pos s).ne')
  let Φ : ℝ → ℝ := fun φ => ∫ s in φ0..φ, (w s)⁻¹
  have hΦ_deriv : ∀ φ : ℝ, HasDerivAt Φ (w φ)⁻¹ φ := fun φ =>
    intervalIntegral.integral_hasDerivAt_right (hinv_cont.intervalIntegrable φ0 φ)
      (hinv_cont.stronglyMeasurableAtFilter _ _) hinv_cont.continuousAt
  have hΦ_diff : Differentiable ℝ Φ := fun φ => (hΦ_deriv φ).differentiableAt
  have hΦ_strictMono : StrictMono Φ :=
    strictMono_of_deriv_pos (fun φ => by rw [(hΦ_deriv φ).deriv]; exact inv_pos.mpr (hw_pos φ))
  have hΦ_ge : ∀ φ : ℝ, φ0 ≤ φ → ((r0 + L) ^ 2)⁻¹ * (φ - φ0) ≤ Φ φ := by
    intro φ hφ
    have hstep : ∫ _ in φ0..φ, ((r0 + L) ^ 2)⁻¹ ≤ ∫ s in φ0..φ, (w s)⁻¹ := by
      refine intervalIntegral.integral_mono_on hφ intervalIntegrable_const
        (hinv_cont.intervalIntegrable φ0 φ) (fun s _ => ?_)
      exact inv_anti₀ (hw_pos s) (hw_hi s)
    simpa [Φ, intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hstep
  have hΦ_le : ∀ φ : ℝ, φ ≤ φ0 → Φ φ ≤ ((r0 + L) ^ 2)⁻¹ * (φ - φ0) := by
    intro φ hφ
    have hstep : ∫ _ in φ..φ0, ((r0 + L) ^ 2)⁻¹ ≤ ∫ s in φ..φ0, (w s)⁻¹ := by
      refine intervalIntegral.integral_mono_on hφ intervalIntegrable_const
        (hinv_cont.intervalIntegrable φ φ0) (fun s _ => ?_)
      exact inv_anti₀ (hw_pos s) (hw_hi s)
    have hswap : Φ φ = - ∫ s in φ..φ0, (w s)⁻¹ := by
      unfold Φ; exact intervalIntegral.integral_symm φ φ0
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hstep
    linarith
  have hΦ_surj : Function.Surjective Φ := by
    intro y
    let M : ℝ := |y| * (r0 + L) ^ 2 + 1
    have hM_pos : 0 < M := by positivity
    have ha : Φ (φ0 - M) ≤ y := by
      have h1 := hΦ_le (φ0 - M) (by linarith)
      have h2 : ((r0 + L) ^ 2)⁻¹ * (φ0 - M - φ0) = -(|y| + ((r0 + L) ^ 2)⁻¹) := by
        dsimp only [M]
        have hp : (r0 + L) ^ 2 ≠ 0 := by positivity
        field_simp [hp]
        ring
      linarith [neg_abs_le y]
    have hb : y ≤ Φ (φ0 + M) := by
      have h1 := hΦ_ge (φ0 + M) (by linarith)
      have h2 : ((r0 + L) ^ 2)⁻¹ * (φ0 + M - φ0) = |y| + ((r0 + L) ^ 2)⁻¹ := by
        dsimp only [M]
        have hp : (r0 + L) ^ 2 ≠ 0 := by positivity
        field_simp [hp]
        ring
      linarith [le_abs_self y]
    have hmem : y ∈ Set.Icc (Φ (φ0 - M)) (Φ (φ0 + M)) := ⟨ha, hb⟩
    rcases intermediate_value_Icc (by linarith : φ0 - M ≤ φ0 + M) hΦ_diff.continuous.continuousOn hmem
      with ⟨φ, _, hφy⟩
    exact ⟨φ, hφy⟩
  let e := hΦ_strictMono.orderIsoOfSurjective Φ hΦ_surj
  let θ : ℝ → ℝ := e.symm
  have hθ_cont : Continuous θ := e.symm.continuous
  have hθ_right : ∀ t : ℝ, Φ (θ t) = t := fun t => e.apply_symm_apply t
  have hθ_left : ∀ φ : ℝ, θ (Φ φ) = φ := fun φ => e.symm_apply_apply φ
  have hθ0 : θ 0 = φ0 := by
    have h0 : Φ φ0 = 0 := by simp [Φ]
    rw [← h0, hθ_left]
  refine ⟨θ, hθ0, fun t => ?_⟩
  have hinv_deriv := (hΦ_deriv (θ t)).of_local_left_inverse
    (hθ_cont.continuousAt)
    (inv_ne_zero (hw_pos (θ t)).ne')
    (Filter.Eventually.of_forall hθ_right)
  simpa [w, inv_inv] using hinv_deriv

private lemma complete_case_eq {L θq φ0 : ℝ}
    (hL : 0 < L) (hsin_ne : Real.sin ((φ0 - θq) / 2) ≠ 0) :
    ∃ θ : ℝ → ℝ, (Real.cos (θ 0) = Real.cos φ0 ∧ Real.sin (θ 0) = Real.sin φ0) ∧
      (∀ t : ℝ, Real.cos (θ t - θq) < 1) ∧
      ∀ t : ℝ, HasDerivAt θ (L ^ 2 + L ^ 2 - 2 * L * L * Real.cos (θ t - θq)) t := by
  let c0 : ℝ := -(Real.cos ((φ0 - θq) / 2) / Real.sin ((φ0 - θq) / 2))
  let θ : ℝ → ℝ := fun t => θq + Real.pi + 2 * Real.arctan (2 * L ^ 2 * t + c0)
  have hcos2_arctan : ∀ u : ℝ, Real.cos (2 * Real.arctan u) = (1 - u ^ 2) / (1 + u ^ 2) := by
    intro u
    rw [Real.cos_two_mul, Real.cos_arctan]
    have hp : 0 < 1 + u ^ 2 := by positivity
    rw [div_pow, one_pow, Real.sq_sqrt hp.le]
    field_simp [hp.ne']
    ring
  have hcos_sub : ∀ t : ℝ, Real.cos (θ t - θq) = -(Real.cos (2 * Real.arctan (2 * L ^ 2 * t + c0))) := by
    intro t
    have h1 : θ t - θq = 2 * Real.arctan (2 * L ^ 2 * t + c0) + Real.pi := by dsimp [θ]; ring
    rw [h1, Real.cos_add_pi]
  have hcos_lt : ∀ t : ℝ, Real.cos (θ t - θq) < 1 := by
    intro t
    rw [hcos_sub t, hcos2_arctan]
    set u : ℝ := 2 * L ^ 2 * t + c0
    have hp : 0 < 1 + u ^ 2 := by positivity
    rw [← neg_div, div_lt_one hp]
    nlinarith
  have hderiv : ∀ t : ℝ, HasDerivAt θ (L ^ 2 + L ^ 2 - 2 * L * L * Real.cos (θ t - θq)) t := by
    intro t
    set u : ℝ := 2 * L ^ 2 * t + c0
    have hlin : HasDerivAt (fun s : ℝ => 2 * L ^ 2 * s + c0) (2 * L ^ 2) t := by
      simpa using ((hasDerivAt_id' t).const_mul (2 * L ^ 2)).add_const c0
    have hatan : HasDerivAt (fun s : ℝ => Real.arctan (2 * L ^ 2 * s + c0))
        ((1 + u ^ 2)⁻¹ * (2 * L ^ 2)) t := by
      have h := (Real.hasDerivAt_arctan u).comp t hlin
      rwa [one_div] at h
    have hfull : HasDerivAt θ (2 * ((1 + u ^ 2)⁻¹ * (2 * L ^ 2))) t := by
      simpa [θ] using (hatan.const_mul 2).const_add (θq + Real.pi)
    have hval : 2 * ((1 + u ^ 2)⁻¹ * (2 * L ^ 2)) =
        L ^ 2 + L ^ 2 - 2 * L * L * Real.cos (θ t - θq) := by
      rw [hcos_sub t, hcos2_arctan]
      have hp : 0 < 1 + u ^ 2 := by positivity
      field_simp [hp.ne']
      ring
    rwa [hval] at hfull
  have h0_trig : Real.cos (θ 0) = Real.cos φ0 ∧ Real.sin (θ 0) = Real.sin φ0 := by
    set α : ℝ := (φ0 - θq) / 2
    have hθ0_eq : θ 0 = θq + (2 * Real.arctan c0 + Real.pi) := by dsimp [θ]; ring
    have hφ0_eq : φ0 = θq + 2 * α := by dsimp [α]; ring
    have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
    have hc0_eq : c0 = -(Real.cos α / Real.sin α) := rfl
    have hc0_sq : c0 ^ 2 = Real.cos α ^ 2 / Real.sin α ^ 2 := by
      rw [hc0_eq, neg_sq, div_pow]
    have h1c : 1 + c0 ^ 2 = 1 / Real.sin α ^ 2 := by
      rw [hc0_sq]
      field_simp [hsin_ne]
      linarith
    have hcos_2at : Real.cos (2 * Real.arctan c0 + Real.pi) = Real.cos (2 * α) := by
      rw [Real.cos_add_pi, hcos2_arctan, Real.cos_two_mul, h1c, hc0_sq]
      field_simp [hsin_ne]
      linarith
    have hsin_2at : Real.sin (2 * Real.arctan c0 + Real.pi) = Real.sin (2 * α) := by
      rw [Real.sin_add_pi, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan, Real.sin_two_mul]
      have hp : 0 < 1 + c0 ^ 2 := by positivity
      have hsqrt_sq : Real.sqrt (1 + c0 ^ 2) * Real.sqrt (1 + c0 ^ 2) = 1 + c0 ^ 2 :=
        Real.mul_self_sqrt hp.le
      have hprod : (c0 / Real.sqrt (1 + c0 ^ 2)) * (1 / Real.sqrt (1 + c0 ^ 2)) = c0 / (1 + c0 ^ 2) := by
        rw [div_mul_div_comm, mul_one, hsqrt_sq]
      rw [show 2 * (c0 / Real.sqrt (1 + c0 ^ 2)) * (1 / Real.sqrt (1 + c0 ^ 2)) =
          2 * ((c0 / Real.sqrt (1 + c0 ^ 2)) * (1 / Real.sqrt (1 + c0 ^ 2))) by ring, hprod, h1c, hc0_eq]
      field_simp [hsin_ne]
    exact ⟨by rw [hθ0_eq, hφ0_eq, Real.cos_add θq, Real.cos_add θq, hcos_2at, hsin_2at],
      by rw [hθ0_eq, hφ0_eq, Real.sin_add θq, Real.sin_add θq, hcos_2at, hsin_2at]⟩
  exact ⟨θ, h0_trig, hcos_lt, hderiv⟩

private lemma isCompleteVFOn_Xvf {p q : ℝ × ℝ} (hpq : p ≠ q) :
    IsCompleteVFOn (puncturedPlane p q) (Xvf p q) := by
  refine ⟨(contDiff_Xvf p q).contDiffOn, fun x hx => Xvf_ne_zero hx, ?_⟩
  have hqp : (q.1 - p.1, q.2 - p.2) ≠ (0 : ℝ × ℝ) := by
    intro h0; apply hpq
    have h1 : q.1 - p.1 = 0 := congr_arg Prod.fst h0
    have h2 : q.2 - p.2 = 0 := congr_arg Prod.snd h0
    ext <;> linarith
  rcases exists_polar hqp with ⟨L, θq, hL, hLsq, hq1, hq2⟩
  dsimp only at hLsq hq1 hq2
  intro x0 hx0
  have hx0p : (x0.1 - p.1, x0.2 - p.2) ≠ (0 : ℝ × ℝ) := by
    intro h0; apply hx0.1
    have h1 : x0.1 - p.1 = 0 := congr_arg Prod.fst h0
    have h2 : x0.2 - p.2 = 0 := congr_arg Prod.snd h0
    ext <;> linarith
  rcases exists_polar hx0p with ⟨r0, φ0, hr0, hr0sq, hx01, hx02⟩
  dsimp only at hr0sq hx01 hx02
  by_cases hreq : r0 = L
  · subst hreq
    have hsin_ne : Real.sin ((φ0 - θq) / 2) ≠ 0 := by
      intro hsin0
      have hcos1 : Real.cos (φ0 - θq) = 1 := by
        have h := Real.cos_two_mul ((φ0 - θq) / 2)
        have hsc := Real.sin_sq_add_cos_sq ((φ0 - θq) / 2)
        have h2 : 2 * ((φ0 - θq) / 2) = φ0 - θq := by ring
        rw [h2] at h
        nlinarith
      have hd0 : sqDist q x0 = 0 := by
        have hx0_eq : x0 = (p.1 + r0 * Real.cos φ0, p.2 + r0 * Real.sin φ0) := by
          ext <;> linarith
        rw [hx0_eq, sqDist_polar p q hq1 hq2 r0 φ0, hcos1]
        ring
      exact sqDist_ne_zero_of_ne hx0.2 hd0
    rcases complete_case_eq hr0 hsin_ne with ⟨θ, ⟨hc0, hs0⟩, hcos_lt, hθ_deriv⟩
    refine ⟨fun t => (p.1 + r0 * Real.cos (θ t), p.2 + r0 * Real.sin (θ t)), ?_, ?_, ?_⟩
    · exact Prod.ext (by dsimp only; rw [hc0]; linarith) (by dsimp only; rw [hs0]; linarith)
    · intro t
      refine ⟨?_, ?_⟩
      · intro hp_eq
        dsimp only at hp_eq
        have h1 : r0 * Real.cos (θ t) = 0 := by linarith [congr_arg Prod.fst hp_eq]
        have h2 : r0 * Real.sin (θ t) = 0 := by linarith [congr_arg Prod.snd hp_eq]
        have hsq : r0 ^ 2 = (r0 * Real.cos (θ t)) ^ 2 + (r0 * Real.sin (θ t)) ^ 2 := by
          nlinarith [Real.sin_sq_add_cos_sq (θ t)]
        nlinarith [sq_pos_of_pos hr0]
      · intro hq_eq
        dsimp only at hq_eq
        have hd0 : sqDist q (p.1 + r0 * Real.cos (θ t), p.2 + r0 * Real.sin (θ t)) = 0 := by
          rw [hq_eq]; simp [sqDist]
        rw [sqDist_polar p q hq1 hq2 r0 (θ t)] at hd0
        have hpos : 0 < 2 * r0 ^ 2 * (1 - Real.cos (θ t - θq)) :=
          mul_pos (by positivity) (sub_pos.mpr (hcos_lt t))
        linarith
    · intro t
      have hcos_d : HasDerivAt (fun s => p.1 + r0 * Real.cos (θ s))
          (r0 * (-Real.sin (θ t) * (r0 ^ 2 + r0 ^ 2 - 2 * r0 * r0 * Real.cos (θ t - θq)))) t := by
        have hc := (Real.hasDerivAt_cos (θ t)).comp t (hθ_deriv t)
        simpa using (hc.const_mul r0).const_add p.1
      have hsin_d : HasDerivAt (fun s => p.2 + r0 * Real.sin (θ s))
          (r0 * (Real.cos (θ t) * (r0 ^ 2 + r0 ^ 2 - 2 * r0 * r0 * Real.cos (θ t - θq)))) t := by
        have hs := (Real.hasDerivAt_sin (θ t)).comp t (hθ_deriv t)
        simpa using (hs.const_mul r0).const_add p.2
      have hprod : HasDerivAt (fun s => (p.1 + r0 * Real.cos (θ s), p.2 + r0 * Real.sin (θ s)))
          (r0 * (-Real.sin (θ t) * (r0 ^ 2 + r0 ^ 2 - 2 * r0 * r0 * Real.cos (θ t - θq))),
           r0 * (Real.cos (θ t) * (r0 ^ 2 + r0 ^ 2 - 2 * r0 * r0 * Real.cos (θ t - θq)))) t :=
        hcos_d.prodMk hsin_d
      have hX_eq : (r0 * (-Real.sin (θ t) * (r0 ^ 2 + r0 ^ 2 - 2 * r0 * r0 * Real.cos (θ t - θq))),
          r0 * (Real.cos (θ t) * (r0 ^ 2 + r0 ^ 2 - 2 * r0 * r0 * Real.cos (θ t - θq)))) =
          Xvf p q (p.1 + r0 * Real.cos (θ t), p.2 + r0 * Real.sin (θ t)) := by
        unfold Xvf
        rw [sqDist_polar p q hq1 hq2 r0 (θ t)]
        ext <;> dsimp <;> ring
      rwa [hX_eq] at hprod
  · rcases complete_case_ne (θq := θq) (φ0 := φ0) hL hr0 hreq with ⟨θ, hθ0, hθ_deriv⟩
    refine ⟨fun t => (p.1 + r0 * Real.cos (θ t), p.2 + r0 * Real.sin (θ t)), ?_, ?_, ?_⟩
    · exact Prod.ext (by dsimp only; rw [hθ0]; linarith) (by dsimp only; rw [hθ0]; linarith)
    · intro t
      refine ⟨?_, ?_⟩
      · intro hp_eq
        dsimp only at hp_eq
        have h1 : r0 * Real.cos (θ t) = 0 := by linarith [congr_arg Prod.fst hp_eq]
        have h2 : r0 * Real.sin (θ t) = 0 := by linarith [congr_arg Prod.snd hp_eq]
        have hsq : r0 ^ 2 = (r0 * Real.cos (θ t)) ^ 2 + (r0 * Real.sin (θ t)) ^ 2 := by
          nlinarith [Real.sin_sq_add_cos_sq (θ t)]
        nlinarith [sq_pos_of_pos hr0]
      · intro hq_eq
        dsimp only at hq_eq
        have hd0 : sqDist q (p.1 + r0 * Real.cos (θ t), p.2 + r0 * Real.sin (θ t)) = 0 := by
          rw [hq_eq]; simp [sqDist]
        rw [sqDist_polar p q hq1 hq2 r0 (θ t)] at hd0
        have hle : Real.cos (θ t - θq) ≤ 1 := Real.cos_le_one _
        have hpos : 0 < (r0 - L) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hreq)
        nlinarith [mul_pos hr0 hL]
    · intro t
      have hcos_d : HasDerivAt (fun s => p.1 + r0 * Real.cos (θ s))
          (r0 * (-Real.sin (θ t) * (r0 ^ 2 + L ^ 2 - 2 * r0 * L * Real.cos (θ t - θq)))) t := by
        have hc := (Real.hasDerivAt_cos (θ t)).comp t (hθ_deriv t)
        simpa using (hc.const_mul r0).const_add p.1
      have hsin_d : HasDerivAt (fun s => p.2 + r0 * Real.sin (θ s))
          (r0 * (Real.cos (θ t) * (r0 ^ 2 + L ^ 2 - 2 * r0 * L * Real.cos (θ t - θq)))) t := by
        have hs := (Real.hasDerivAt_sin (θ t)).comp t (hθ_deriv t)
        simpa using (hs.const_mul r0).const_add p.2
      have hprod : HasDerivAt (fun s => (p.1 + r0 * Real.cos (θ s), p.2 + r0 * Real.sin (θ s)))
          (r0 * (-Real.sin (θ t) * (r0 ^ 2 + L ^ 2 - 2 * r0 * L * Real.cos (θ t - θq))),
           r0 * (Real.cos (θ t) * (r0 ^ 2 + L ^ 2 - 2 * r0 * L * Real.cos (θ t - θq)))) t :=
        hcos_d.prodMk hsin_d
      have hX_eq : (r0 * (-Real.sin (θ t) * (r0 ^ 2 + L ^ 2 - 2 * r0 * L * Real.cos (θ t - θq))),
          r0 * (Real.cos (θ t) * (r0 ^ 2 + L ^ 2 - 2 * r0 * L * Real.cos (θ t - θq)))) =
          Xvf p q (p.1 + r0 * Real.cos (θ t), p.2 + r0 * Real.sin (θ t)) := by
        unfold Xvf
        rw [sqDist_polar p q hq1 hq2 r0 (θ t)]
        ext <;> dsimp <;> ring
      rwa [hX_eq] at hprod

-- Part 2: Geodesibility of `Xvf p q` via `g0 p` and `lamFun q`.
private lemma hasDerivAt_inv_sqDist_x {p x : ℝ × ℝ} (hx : x ≠ p) :
    HasDerivAt (fun s : ℝ => (sqDist p (s, x.2))⁻¹)
      (-2 * (x.1 - p.1) / (sqDist p x) ^ 2) x.1 := by
  have h1 : HasDerivAt (fun s : ℝ => (s - p.1) ^ 2) (2 * (x.1 - p.1)) x.1 := by
    have hsub := (hasDerivAt_id' x.1).sub_const p.1
    have hp := hsub.pow 2
    have hv : (2 : ℕ) * (x.1 - p.1) ^ (2 - 1) * 1 = 2 * (x.1 - p.1) := by norm_num
    rw [hv] at hp
    exact hp
  have hinner : HasDerivAt (fun s : ℝ => sqDist p (s, x.2)) (2 * (x.1 - p.1)) x.1 :=
    h1.add_const ((x.2 - p.2) ^ 2)
  have hne : sqDist p (x.1, x.2) ≠ 0 := sqDist_ne_zero_of_ne hx
  have hinv := hinner.inv hne
  have hv : -(2 * (x.1 - p.1)) / sqDist p (x.1, x.2) ^ 2 =
      -2 * (x.1 - p.1) / (sqDist p x) ^ 2 := by
    have hxx : (x.1, x.2) = x := Prod.mk.eta
    rw [hxx]; ring
  rwa [hv] at hinv

private lemma hasDerivAt_inv_sqDist_y {p x : ℝ × ℝ} (hx : x ≠ p) :
    HasDerivAt (fun t : ℝ => (sqDist p (x.1, t))⁻¹)
      (-2 * (x.2 - p.2) / (sqDist p x) ^ 2) x.2 := by
  have h1 : HasDerivAt (fun t : ℝ => (t - p.2) ^ 2) (2 * (x.2 - p.2)) x.2 := by
    have hsub := (hasDerivAt_id' x.2).sub_const p.2
    have hp := hsub.pow 2
    have hv : (2 : ℕ) * (x.2 - p.2) ^ (2 - 1) * 1 = 2 * (x.2 - p.2) := by norm_num
    rw [hv] at hp
    exact hp
  have hinner : HasDerivAt (fun t : ℝ => sqDist p (x.1, t)) (2 * (x.2 - p.2)) x.2 :=
    h1.const_add ((x.1 - p.1) ^ 2)
  have hne : sqDist p (x.1, x.2) ≠ 0 := sqDist_ne_zero_of_ne hx
  have hinv := hinner.inv hne
  have hv : -(2 * (x.2 - p.2)) / sqDist p (x.1, x.2) ^ 2 =
      -2 * (x.2 - p.2) / (sqDist p x) ^ 2 := by
    have hxx : (x.1, x.2) = x := Prod.mk.eta
    rw [hxx]; ring
  rwa [hv] at hinv

private lemma dx_inv_sqDist {p x : ℝ × ℝ} (hx : x ≠ p) :
    dx (fun z => (sqDist p z)⁻¹) x = -2 * (x.1 - p.1) / (sqDist p x) ^ 2 :=
  (hasDerivAt_inv_sqDist_x hx).deriv

private lemma dy_inv_sqDist {p x : ℝ × ℝ} (hx : x ≠ p) :
    dy (fun z => (sqDist p z)⁻¹) x = -2 * (x.2 - p.2) / (sqDist p x) ^ 2 :=
  (hasDerivAt_inv_sqDist_y hx).deriv

private lemma geodesible_Xvf (p q : ℝ × ℝ) :
    let M := puncturedPlane p q
    ∃ (g : MetricField) (lam : ℝ × ℝ → ℝ),
      IsRiemannianMetricOn M g ∧
      ContDiffOn ℝ ∞ lam M ∧
      (∀ x ∈ M, 0 < lam x) ∧
      IsUnitSpeedGeodesicVF M g (fun x => (lam x * (Xvf p q x).1, lam x * (Xvf p q x).2)) := by
  intro M
  refine ⟨g0 p, lamFun q, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, contDiff_const.contDiffOn, ?_, ?_⟩
    · exact (contDiff_sqDist p).contDiffOn.inv (fun x hx => sqDist_ne_zero_of_ne hx.1)
    · exact (contDiff_sqDist p).contDiffOn.inv (fun x hx => sqDist_ne_zero_of_ne hx.1)
    · intro x hx v hv
      unfold gEval g0
      have hpos : 0 < (sqDist p x)⁻¹ := inv_pos.mpr (sqDist_pos_of_ne hx.1)
      have hvsq : 0 < v.1 ^ 2 + v.2 ^ 2 := by
        by_contra hle; push Not at hle
        have h1 : v.1 = 0 := by nlinarith
        have h2 : v.2 = 0 := by nlinarith
        exact hv (Prod.ext h1 h2)
      have heq : (sqDist p x)⁻¹ * v.1 * v.1 + 0 * (v.1 * v.2 + v.2 * v.1) + (sqDist p x)⁻¹ * v.2 * v.2 =
          (sqDist p x)⁻¹ * (v.1 ^ 2 + v.2 ^ 2) := by ring
      rw [heq]
      exact mul_pos hpos hvsq
  · exact (contDiff_sqDist q).contDiffOn.inv (fun x hx => sqDist_ne_zero_of_ne hx.2)
  · intro x hx; exact inv_pos.mpr (sqDist_pos_of_ne hx.2)
  · intro x hx
    have hY_eq_on : ∀ z ∈ M,
        (lamFun q z * (Xvf p q z).1, lamFun q z * (Xvf p q z).2) = Yvf p z := by
      intro z hz
      have hq : sqDist q z ≠ 0 := sqDist_ne_zero_of_ne hz.2
      unfold lamFun Xvf Yvf
      ext <;> dsimp <;> rw [← mul_assoc, inv_mul_cancel₀ hq, one_mul]
    have hM_open : IsOpen M := isOpen_puncturedPlane p q
    have hM_nhds : M ∈ nhds x := hM_open.mem_nhds hx
    have hY_x := hY_eq_on x hx
    have hp_ne : sqDist p x ≠ 0 := sqDist_ne_zero_of_ne hx.1
    -- Compute `dx` and `dy` of the two dual 1-form components near `x ∈ M`.
    have hω1_eq : (fun z => (g0 p).g11 z * (lamFun q z * (Xvf p q z).1) +
        (g0 p).g12 z * (lamFun q z * (Xvf p q z).2)) =ᶠ[nhds x]
        (fun z => (sqDist p z)⁻¹ * (-(z.2 - p.2))) := by
      filter_upwards [hM_nhds] with z hz
      have h := congr_arg Prod.fst (hY_eq_on z hz)
      dsimp only [Yvf] at h
      simp only [g0, zero_mul, add_zero, h]
    have hω2_eq : (fun z => (g0 p).g12 z * (lamFun q z * (Xvf p q z).1) +
        (g0 p).g22 z * (lamFun q z * (Xvf p q z).2)) =ᶠ[nhds x]
        (fun z => (sqDist p z)⁻¹ * (z.1 - p.1)) := by
      filter_upwards [hM_nhds] with z hz
      have h := congr_arg Prod.snd (hY_eq_on z hz)
      dsimp only [Yvf] at h
      simp only [g0, zero_mul, zero_add, h]
    have hdx_congr : ∀ {f₁ f₂ : ℝ × ℝ → ℝ}, f₁ =ᶠ[nhds x] f₂ → dx f₁ x = dx f₂ x := by
      intro f₁ f₂ hev
      unfold dx
      have hcont : Continuous (fun s : ℝ => (s, x.2)) := continuous_id.prodMk continuous_const
      have hslice : (fun s : ℝ => f₁ (s, x.2)) =ᶠ[nhds x.1] (fun s : ℝ => f₂ (s, x.2)) :=
        hcont.continuousAt.tendsto.eventually hev
      exact hslice.deriv_eq
    have hdy_congr : ∀ {f₁ f₂ : ℝ × ℝ → ℝ}, f₁ =ᶠ[nhds x] f₂ → dy f₁ x = dy f₂ x := by
      intro f₁ f₂ hev
      unfold dy
      have hcont : Continuous (fun t : ℝ => (x.1, t)) := continuous_const.prodMk continuous_id
      have hslice : (fun t : ℝ => f₁ (x.1, t)) =ᶠ[nhds x.2] (fun t : ℝ => f₂ (x.1, t)) :=
        hcont.continuousAt.tendsto.eventually hev
      exact hslice.deriv_eq
    have hdx_ω1 : dx (fun z => (sqDist p z)⁻¹ * (-(z.2 - p.2))) x =
        (-2 * (x.1 - p.1) / (sqDist p x) ^ 2) * (-(x.2 - p.2)) :=
      ((hasDerivAt_inv_sqDist_x hx.1).mul_const (-(x.2 - p.2))).deriv
    have hdy_ω1 : dy (fun z => (sqDist p z)⁻¹ * (-(z.2 - p.2))) x =
        (-2 * (x.2 - p.2) / (sqDist p x) ^ 2) * (-(x.2 - p.2)) + (sqDist p x)⁻¹ * (-1) := by
      have h2 : HasDerivAt (fun t : ℝ => -(t - p.2)) (-1) x.2 :=
        ((hasDerivAt_id' x.2).sub_const p.2).neg
      exact ((hasDerivAt_inv_sqDist_y hx.1).mul h2).deriv
    have hdx_ω2 : dx (fun z => (sqDist p z)⁻¹ * (z.1 - p.1)) x =
        (-2 * (x.1 - p.1) / (sqDist p x) ^ 2) * (x.1 - p.1) + (sqDist p x)⁻¹ * 1 := by
      have h2 : HasDerivAt (fun s : ℝ => s - p.1) 1 x.1 := (hasDerivAt_id' x.1).sub_const p.1
      exact ((hasDerivAt_inv_sqDist_x hx.1).mul h2).deriv
    have hdy_ω2 : dy (fun z => (sqDist p z)⁻¹ * (z.1 - p.1)) x =
        (-2 * (x.2 - p.2) / (sqDist p x) ^ 2) * (x.1 - p.1) :=
      ((hasDerivAt_inv_sqDist_y hx.1).mul_const (x.1 - p.1)).deriv
    refine ⟨?_, ?_, ?_⟩
    · dsimp only
      rw [hY_x]
      unfold gEval g0 Yvf
      unfold sqDist at hp_ne ⊢
      field_simp [hp_ne]
      ring
    · rw [hdx_congr hω1_eq, hdy_congr hω1_eq, hdx_ω1, hdy_ω1]
      rw [congr_arg Prod.fst hY_x, congr_arg Prod.snd hY_x]
      simp only [g0, Yvf, dx, dy] at *
      have h0 : deriv (fun _ : ℝ => (0 : ℝ)) x.1 = 0 := deriv_const _ _
      rw [h0]
      change -(x.2 - p.2) * (-2 * (x.1 - p.1) / sqDist p x ^ 2 * -(x.2 - p.2)) +
          (x.1 - p.1) * (-2 * (x.2 - p.2) / sqDist p x ^ 2 * -(x.2 - p.2) + (sqDist p x)⁻¹ * -1) =
          1 / 2 * (dx (fun z => (sqDist p z)⁻¹) x * (-(x.2 - p.2)) ^ 2 + 2 * 0 * -(x.2 - p.2) * (x.1 - p.1) +
            dx (fun z => (sqDist p z)⁻¹) x * (x.1 - p.1) ^ 2)
      rw [dx_inv_sqDist hx.1]
      unfold sqDist at hp_ne ⊢
      field_simp [hp_ne]
      ring
    · rw [hdx_congr hω2_eq, hdy_congr hω2_eq, hdx_ω2, hdy_ω2]
      rw [congr_arg Prod.fst hY_x, congr_arg Prod.snd hY_x]
      have h0 : dy (fun _ : ℝ × ℝ => (0 : ℝ)) x = 0 := by unfold dy; exact deriv_const _ _
      change -(x.2 - p.2) * (-2 * (x.1 - p.1) / sqDist p x ^ 2 * (x.1 - p.1) + (sqDist p x)⁻¹ * 1) +
          (x.1 - p.1) * (-2 * (x.2 - p.2) / sqDist p x ^ 2 * (x.1 - p.1)) =
          1 / 2 * (dy (fun z => (sqDist p z)⁻¹) x * (-(x.2 - p.2)) ^ 2 +
            2 * dy (fun _ : ℝ × ℝ => (0 : ℝ)) x * -(x.2 - p.2) * (x.1 - p.1) +
            dy (fun z => (sqDist p z)⁻¹) x * (x.1 - p.1) ^ 2)
      rw [dy_inv_sqDist hx.1, h0]
      unfold sqDist at hp_ne ⊢
      field_simp [hp_ne]
      ring

-- Part 3: Non-existence of a parametrically compatible metric for `Xvf p q`.
private lemma hasDerivAt_dx_of_contDiffOn {M : Set (ℝ × ℝ)} (hM : IsOpen M)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f M) {x : ℝ × ℝ} (hx : x ∈ M) :
    HasDerivAt (fun s : ℝ => f (s, x.2)) (dx f x) x.1 := by
  have hf_at : DifferentiableAt ℝ f x := (hf.differentiableOn (by simp)).differentiableAt (hM.mem_nhds hx)
  have hlin : HasDerivAt (fun s : ℝ => (s, x.2)) (1, 0) x.1 :=
    (hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2)
  exact (hf_at.hasFDerivAt.comp_hasDerivAt x.1 hlin).differentiableAt.hasDerivAt

private lemma hasDerivAt_dy_of_contDiffOn {M : Set (ℝ × ℝ)} (hM : IsOpen M)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f M) {x : ℝ × ℝ} (hx : x ∈ M) :
    HasDerivAt (fun t : ℝ => f (x.1, t)) (dy f x) x.2 := by
  have hf_at : DifferentiableAt ℝ f x := (hf.differentiableOn (by simp)).differentiableAt (hM.mem_nhds hx)
  have hlin : HasDerivAt (fun t : ℝ => (x.1, t)) (0, 1) x.2 :=
    (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2)
  exact (hf_at.hasFDerivAt.comp_hasDerivAt x.2 hlin).differentiableAt.hasDerivAt

private lemma dx_eq_fderiv {M : Set (ℝ × ℝ)} (hM : IsOpen M)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f M) {x : ℝ × ℝ} (hx : x ∈ M) :
    dx f x = fderiv ℝ f x (1, 0) := by
  have hf_at : DifferentiableAt ℝ f x := (hf.differentiableOn (by simp)).differentiableAt (hM.mem_nhds hx)
  have hlin : HasDerivAt (fun s : ℝ => (s, x.2)) (1, 0) x.1 :=
    (hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2)
  exact (hf_at.hasFDerivAt.comp_hasDerivAt x.1 hlin).deriv

private lemma dy_eq_fderiv {M : Set (ℝ × ℝ)} (hM : IsOpen M)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f M) {x : ℝ × ℝ} (hx : x ∈ M) :
    dy f x = fderiv ℝ f x (0, 1) := by
  have hf_at : DifferentiableAt ℝ f x := (hf.differentiableOn (by simp)).differentiableAt (hM.mem_nhds hx)
  have hlin : HasDerivAt (fun t : ℝ => (x.1, t)) (0, 1) x.2 :=
    (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2)
  exact (hf_at.hasFDerivAt.comp_hasDerivAt x.2 hlin).deriv

private lemma continuousOn_dx {M : Set (ℝ × ℝ)} (hM : IsOpen M)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f M) : ContinuousOn (dx f) M := by
  have hfd : ContinuousOn (fun x => fderiv ℝ f x (1, 0)) M := by
    have h1 := hf.continuousOn_fderivWithin hM.uniqueDiffOn (by simp)
    have h2 : ContinuousOn (fun x => fderivWithin ℝ f M x (1, 0)) M :=
      h1.clm_apply continuousOn_const
    refine h2.congr (fun x hx => ?_)
    exact congr_arg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) (fderivWithin_of_isOpen hM hx).symm
  exact hfd.congr (fun x hx => dx_eq_fderiv hM hf hx)

private lemma continuousOn_dy {M : Set (ℝ × ℝ)} (hM : IsOpen M)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f M) : ContinuousOn (dy f) M := by
  have hfd : ContinuousOn (fun x => fderiv ℝ f x (0, 1)) M := by
    have h1 := hf.continuousOn_fderivWithin hM.uniqueDiffOn (by simp)
    have h2 : ContinuousOn (fun x => fderivWithin ℝ f M x (0, 1)) M :=
      h1.clm_apply continuousOn_const
    refine h2.congr (fun x hx => ?_)
    exact congr_arg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) (fderivWithin_of_isOpen hM hx).symm
  exact hfd.congr (fun x hx => dy_eq_fderiv hM hf hx)

-- From `IsUnitSpeedGeodesicVF M g X` and `X ≠ 0`, the dual 1-form `ω = (ω₁, ω₂)` is closed (`dx ω₂ = dy ω₁`).
private lemma dual_closed_of_unitSpeedGeodesic {M : Set (ℝ × ℝ)} (hM : IsOpen M)
    {g : MetricField} {X : ℝ × ℝ → ℝ × ℝ}
    (hg : IsRiemannianMetricOn M g) (hX_smooth : ContDiffOn ℝ ∞ X M)
    (hX_ne : ∀ x ∈ M, X x ≠ 0) (hgeo : IsUnitSpeedGeodesicVF M g X) :
    let ω₁ : ℝ × ℝ → ℝ := fun z => g.g11 z * (X z).1 + g.g12 z * (X z).2
    let ω₂ : ℝ × ℝ → ℝ := fun z => g.g12 z * (X z).1 + g.g22 z * (X z).2
    ∀ x ∈ M, dx ω₂ x = dy ω₁ x := by
  intro ω₁ ω₂ x hx
  rcases hg with ⟨hg11, hg12, hg22, _⟩
  have hX1 : ContDiffOn ℝ ∞ (fun z => (X z).1) M := contDiff_fst.comp_contDiffOn hX_smooth
  have hX2 : ContDiffOn ℝ ∞ (fun z => (X z).2) M := contDiff_snd.comp_contDiffOn hX_smooth
  have hω1_sm : ContDiffOn ℝ ∞ ω₁ M := (hg11.mul hX1).add (hg12.mul hX2)
  have hω2_sm : ContDiffOn ℝ ∞ ω₂ M := (hg12.mul hX1).add (hg22.mul hX2)
  -- Differentiate `gEval g z (X z) (X z) = 1` in `x` and `y` at `x ∈ M`.
  have hunit_nhds : (fun z => gEval g z (X z) (X z)) =ᶠ[nhds x] (fun _ => (1 : ℝ)) := by
    filter_upwards [hM.mem_nhds hx] with z hz
    exact (hgeo z hz).1
  have hdx_unit : dx (fun z => gEval g z (X z) (X z)) x = 0 := by
    unfold dx
    have hslice : (fun s : ℝ => gEval g (s, x.2) (X (s, x.2)) (X (s, x.2))) =ᶠ[nhds x.1]
        (fun _ => (1 : ℝ)) :=
      (continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually hunit_nhds
    rw [hslice.deriv_eq]; exact deriv_const _ _
  have hdy_unit : dy (fun z => gEval g z (X z) (X z)) x = 0 := by
    unfold dy
    have hslice : (fun t : ℝ => gEval g (x.1, t) (X (x.1, t)) (X (x.1, t))) =ᶠ[nhds x.2]
        (fun _ => (1 : ℝ)) :=
      (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually hunit_nhds
    rw [hslice.deriv_eq]; exact deriv_const _ _
  -- Compute `dx (gEval g z (X z) (X z))` in two ways:
  -- Way A: as `dx (ω₁ * X₁ + ω₂ * X₂)`.
  have hA_dx : dx (fun z => gEval g z (X z) (X z)) x =
      dx ω₁ x * (X x).1 + ω₁ x * dx (fun z => (X z).1) x +
      (dx ω₂ x * (X x).2 + ω₂ x * dx (fun z => (X z).2) x) := by
    have heq : (fun z => gEval g z (X z) (X z)) = fun z => ω₁ z * (X z).1 + ω₂ z * (X z).2 := by
      funext z; unfold gEval ω₁ ω₂; ring
    rw [heq]
    have h1 := (hasDerivAt_dx_of_contDiffOn hM hω1_sm hx).mul (hasDerivAt_dx_of_contDiffOn hM hX1 hx)
    have h2 := (hasDerivAt_dx_of_contDiffOn hM hω2_sm hx).mul (hasDerivAt_dx_of_contDiffOn hM hX2 hx)
    exact (h1.add h2).deriv
  -- Way B: expanding `g11 * X1^2 + 2 * g12 * X1 * X2 + g22 * X2^2`.
  have hB_dx : dx (fun z => gEval g z (X z) (X z)) x =
      (dx g.g11 x * (X x).1 ^ 2 + 2 * dx g.g12 x * (X x).1 * (X x).2 + dx g.g22 x * (X x).2 ^ 2) +
      2 * (ω₁ x * dx (fun z => (X z).1) x + ω₂ x * dx (fun z => (X z).2) x) := by
    have heq : (fun z => gEval g z (X z) (X z)) =
        fun z => (g.g11 z * (X z).1) * (X z).1 + g.g12 z * ((X z).1 * (X z).2 + (X z).2 * (X z).1) +
          (g.g22 z * (X z).2) * (X z).2 := by
      funext z; unfold gEval; ring
    rw [heq]
    have d11 := hasDerivAt_dx_of_contDiffOn hM hg11 hx
    have d12 := hasDerivAt_dx_of_contDiffOn hM hg12 hx
    have d22 := hasDerivAt_dx_of_contDiffOn hM hg22 hx
    have dX1 := hasDerivAt_dx_of_contDiffOn hM hX1 hx
    have dX2 := hasDerivAt_dx_of_contDiffOn hM hX2 hx
    have hterm1 := (d11.mul dX1).mul dX1
    have hterm2 := d12.mul ((dX1.mul dX2).add (dX2.mul dX1))
    have hterm3 := (d22.mul dX2).mul dX2
    have htot : HasDerivAt
        (fun s : ℝ => (g.g11 (s, x.2) * (X (s, x.2)).1) * (X (s, x.2)).1 +
          g.g12 (s, x.2) * ((X (s, x.2)).1 * (X (s, x.2)).2 + (X (s, x.2)).2 * (X (s, x.2)).1) +
          (g.g22 (s, x.2) * (X (s, x.2)).2) * (X (s, x.2)).2)
        (((dx g.g11 x * (X (x.1, x.2)).1 + g.g11 (x.1, x.2) * dx (fun z => (X z).1) x) * (X (x.1, x.2)).1 +
          g.g11 (x.1, x.2) * (X (x.1, x.2)).1 * dx (fun z => (X z).1) x) +
         (dx g.g12 x * ((X (x.1, x.2)).1 * (X (x.1, x.2)).2 + (X (x.1, x.2)).2 * (X (x.1, x.2)).1) +
          g.g12 (x.1, x.2) * ((dx (fun z => (X z).1) x * (X (x.1, x.2)).2 + (X (x.1, x.2)).1 * dx (fun z => (X z).2) x) +
            (dx (fun z => (X z).2) x * (X (x.1, x.2)).1 + (X (x.1, x.2)).2 * dx (fun z => (X z).1) x))) +
         ((dx g.g22 x * (X (x.1, x.2)).2 + g.g22 (x.1, x.2) * dx (fun z => (X z).2) x) * (X (x.1, x.2)).2 +
          g.g22 (x.1, x.2) * (X (x.1, x.2)).2 * dx (fun z => (X z).2) x)) x.1 :=
      (hterm1.add hterm2).add hterm3
    have hderiv_eq : dx (fun z => (g.g11 z * (X z).1) * (X z).1 +
        g.g12 z * ((X z).1 * (X z).2 + (X z).2 * (X z).1) +
        (g.g22 z * (X z).2) * (X z).2) x = _ := htot.deriv
    rw [hderiv_eq]
    have hxx : (x.1, x.2) = x := Prod.mk.eta
    simp only [hxx]
    dsimp only [ω₁, ω₂]
    ring
  have hA_dy : dy (fun z => gEval g z (X z) (X z)) x =
      dy ω₁ x * (X x).1 + ω₁ x * dy (fun z => (X z).1) x +
      (dy ω₂ x * (X x).2 + ω₂ x * dy (fun z => (X z).2) x) := by
    have heq : (fun z => gEval g z (X z) (X z)) = fun z => ω₁ z * (X z).1 + ω₂ z * (X z).2 := by
      funext z; unfold gEval ω₁ ω₂; ring
    rw [heq]
    have h1 := (hasDerivAt_dy_of_contDiffOn hM hω1_sm hx).mul (hasDerivAt_dy_of_contDiffOn hM hX1 hx)
    have h2 := (hasDerivAt_dy_of_contDiffOn hM hω2_sm hx).mul (hasDerivAt_dy_of_contDiffOn hM hX2 hx)
    exact (h1.add h2).deriv
  have hB_dy : dy (fun z => gEval g z (X z) (X z)) x =
      (dy g.g11 x * (X x).1 ^ 2 + 2 * dy g.g12 x * (X x).1 * (X x).2 + dy g.g22 x * (X x).2 ^ 2) +
      2 * (ω₁ x * dy (fun z => (X z).1) x + ω₂ x * dy (fun z => (X z).2) x) := by
    have heq : (fun z => gEval g z (X z) (X z)) =
        fun z => (g.g11 z * (X z).1) * (X z).1 + g.g12 z * ((X z).1 * (X z).2 + (X z).2 * (X z).1) +
          (g.g22 z * (X z).2) * (X z).2 := by
      funext z; unfold gEval; ring
    rw [heq]
    have d11 := hasDerivAt_dy_of_contDiffOn hM hg11 hx
    have d12 := hasDerivAt_dy_of_contDiffOn hM hg12 hx
    have d22 := hasDerivAt_dy_of_contDiffOn hM hg22 hx
    have dX1 := hasDerivAt_dy_of_contDiffOn hM hX1 hx
    have dX2 := hasDerivAt_dy_of_contDiffOn hM hX2 hx
    have hterm1 := (d11.mul dX1).mul dX1
    have hterm2 := d12.mul ((dX1.mul dX2).add (dX2.mul dX1))
    have hterm3 := (d22.mul dX2).mul dX2
    have htot : HasDerivAt
        (fun t : ℝ => (g.g11 (x.1, t) * (X (x.1, t)).1) * (X (x.1, t)).1 +
          g.g12 (x.1, t) * ((X (x.1, t)).1 * (X (x.1, t)).2 + (X (x.1, t)).2 * (X (x.1, t)).1) +
          (g.g22 (x.1, t) * (X (x.1, t)).2) * (X (x.1, t)).2)
        (((dy g.g11 x * (X (x.1, x.2)).1 + g.g11 (x.1, x.2) * dy (fun z => (X z).1) x) * (X (x.1, x.2)).1 +
          g.g11 (x.1, x.2) * (X (x.1, x.2)).1 * dy (fun z => (X z).1) x) +
         (dy g.g12 x * ((X (x.1, x.2)).1 * (X (x.1, x.2)).2 + (X (x.1, x.2)).2 * (X (x.1, x.2)).1) +
          g.g12 (x.1, x.2) * ((dy (fun z => (X z).1) x * (X (x.1, x.2)).2 + (X (x.1, x.2)).1 * dy (fun z => (X z).2) x) +
            (dy (fun z => (X z).2) x * (X (x.1, x.2)).1 + (X (x.1, x.2)).2 * dy (fun z => (X z).1) x))) +
         ((dy g.g22 x * (X (x.1, x.2)).2 + g.g22 (x.1, x.2) * dy (fun z => (X z).2) x) * (X (x.1, x.2)).2 +
          g.g22 (x.1, x.2) * (X (x.1, x.2)).2 * dy (fun z => (X z).2) x)) x.2 :=
      (hterm1.add hterm2).add hterm3
    have hderiv_eq : dy (fun z => (g.g11 z * (X z).1) * (X z).1 +
        g.g12 z * ((X z).1 * (X z).2 + (X z).2 * (X z).1) +
        (g.g22 z * (X z).2) * (X z).2) x = _ := htot.deriv
    rw [hderiv_eq]
    have hxx : (x.1, x.2) = x := Prod.mk.eta
    simp only [hxx]
    dsimp only [ω₁, ω₂]
    ring
  rcases (hgeo x hx).2 with ⟨hEL1, hEL2⟩
  -- Combining `hA_dx`, `hB_dx`, `hdx_unit`, `hEL1` yields `(X x).2 * (dy ω₁ x - dx ω₂ x) = 0`.
  have heq1 : (X x).2 * (dy ω₁ x - dx ω₂ x) = 0 := by linarith
  -- Combining `hA_dy`, `hB_dy`, `hdy_unit`, `hEL2` yields `(X x).1 * (dx ω₂ x - dy ω₁ x) = 0`.
  have heq2 : (X x).1 * (dx ω₂ x - dy ω₁ x) = 0 := by linarith
  by_contra hne_d
  have hd_ne : dx ω₂ x - dy ω₁ x ≠ 0 := sub_ne_zero.mpr hne_d
  have hX1_0 : (X x).1 = 0 := (mul_eq_zero.mp heq2).resolve_right hd_ne
  have hX2_0 : (X x).2 = 0 := (mul_eq_zero.mp heq1).resolve_right (fun h => hd_ne (by linarith))
  exact hX_ne x hx (Prod.ext hX1_0 hX2_0)

private lemma one_sub_sq_div_two_le_cos (t : ℝ) : 1 - t ^ 2 / 2 ≤ Real.cos t := by
  have hnonneg : ∀ s : ℝ, 0 ≤ s → 1 - s ^ 2 / 2 ≤ Real.cos s := by
    intro s hs
    let f : ℝ → ℝ := fun u => Real.cos u - (1 - u ^ 2 / 2)
    have hf_deriv : ∀ u : ℝ, HasDerivAt f (u - Real.sin u) u := by
      intro u
      have h1 := Real.hasDerivAt_cos u
      have h2 : HasDerivAt (fun v : ℝ => 1 - v ^ 2 / 2) (-u) u := by
        have hsq : HasDerivAt (fun v : ℝ => v ^ 2 / 2) u u := by
          have hp := (hasDerivAt_pow 2 u).div_const 2
          have hv : (2 : ℕ) * u ^ (2 - 1) / 2 = u := by norm_num
          rwa [hv] at hp
        simpa using hsq.const_sub 1
      have hsub := h1.sub h2
      have hv : -Real.sin u - -u = u - Real.sin u := by ring
      rwa [hv] at hsub
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ => (hf_deriv u).continuousAt.continuousWithinAt)
        (fun u _ => (hf_deriv u).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [(hf_deriv u).deriv]
          have h0 : 0 ≤ u := le_of_lt (by simpa using hu)
          linarith [Real.sin_le h0])
    have hle := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hs hs
    dsimp [f] at hle
    simp only [Real.cos_zero, zero_pow two_ne_zero, zero_div, sub_zero, sub_self] at hle
    linarith
  rcases le_total 0 t with ht | ht
  · exact hnonneg t ht
  · have := hnonneg (-t) (by linarith)
    rwa [Real.cos_neg, neg_sq] at this

-- Elementary integral comparison: `I(L/10) < I(9L/10)`.
private lemma circulation_lt {L θq : ℝ} (hL : 0 < L) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((L / 10) ^ 2 + L ^ 2 - 2 * (L / 10) * L * Real.cos (θ - θq))⁻¹) <
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((9 * L / 10) ^ 2 + L ^ 2 - 2 * (9 * L / 10) * L * Real.cos (θ - θq))⁻¹) := by
  let r1 : ℝ := L / 10
  let r2 : ℝ := 9 * L / 10
  have hI1_le : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (r1 ^ 2 + L ^ 2 - 2 * r1 * L * Real.cos (θ - θq))⁻¹ ≤ 200 * Real.pi / (81 * L ^ 2) := by
    have hpos1 : ∀ θ : ℝ, 0 < r1 ^ 2 + L ^ 2 - 2 * r1 * L * Real.cos (θ - θq) := fun θ => by
      have hle := Real.cos_le_one (θ - θq)
      have : (81 / 100 : ℝ) * L ^ 2 ≤ r1 ^ 2 + L ^ 2 - 2 * r1 * L * Real.cos (θ - θq) := by
        dsimp [r1]; nlinarith
      linarith [sq_pos_of_pos hL]
    have hcont1 : Continuous (fun θ => (r1 ^ 2 + L ^ 2 - 2 * r1 * L * Real.cos (θ - θq))⁻¹) :=
      (continuous_const.sub (continuous_const.mul (Real.continuous_cos.comp
        (continuous_id.sub continuous_const)))).inv₀ (fun θ => (hpos1 θ).ne')
    have hmono : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (r1 ^ 2 + L ^ 2 - 2 * r1 * L * Real.cos (θ - θq))⁻¹) ≤
        ∫ _ in (0 : ℝ)..(2 * Real.pi), (100 / (81 * L ^ 2)) :=
      intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        (hcont1.intervalIntegrable 0 (2 * Real.pi)) intervalIntegrable_const
        (fun θ _ => by
          have hle := Real.cos_le_one (θ - θq)
          have hden : (81 / 100 : ℝ) * L ^ 2 ≤ r1 ^ 2 + L ^ 2 - 2 * r1 * L * Real.cos (θ - θq) := by
            dsimp [r1]; nlinarith
          have h1 : (r1 ^ 2 + L ^ 2 - 2 * r1 * L * Real.cos (θ - θq))⁻¹ ≤ ((81 / 100 : ℝ) * L ^ 2)⁻¹ :=
            inv_anti₀ (by positivity) hden
          have h2 : ((81 / 100 : ℝ) * L ^ 2)⁻¹ = 100 / (81 * L ^ 2) := by
            have hL2 : L ^ 2 ≠ 0 := (sq_pos_of_pos hL).ne'
            field_simp [hL2]
          linarith)
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    have hcalc : 2 * Real.pi * (100 / (81 * L ^ 2)) = 200 * Real.pi / (81 * L ^ 2) := by ring
    linarith
  have hI2_ge : 10 / L ^ 2 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (r2 ^ 2 + L ^ 2 - 2 * r2 * L * Real.cos (θ - θq))⁻¹ := by
    let f2 : ℝ → ℝ := fun θ => (r2 ^ 2 + L ^ 2 - 2 * r2 * L * Real.cos (θ - θq))⁻¹
    have hf2_pos : ∀ θ : ℝ, 0 < r2 ^ 2 + L ^ 2 - 2 * r2 * L * Real.cos (θ - θq) := fun θ => by
      have hle := Real.cos_le_one (θ - θq)
      have : (1 / 100 : ℝ) * L ^ 2 ≤ r2 ^ 2 + L ^ 2 - 2 * r2 * L * Real.cos (θ - θq) := by
        dsimp [r2]; nlinarith
      linarith [sq_pos_of_pos hL]
    have hf2_cont : Continuous f2 :=
      (continuous_const.sub (continuous_const.mul (Real.continuous_cos.comp
        (continuous_id.sub continuous_const)))).inv₀ (fun θ => (hf2_pos θ).ne')
    have hf2_per : Function.Periodic f2 (2 * Real.pi) := fun θ => by
      dsimp only [f2]
      have : θ + 2 * Real.pi - θq = (θ - θq) + 2 * Real.pi := by ring
      rw [this, Real.cos_add_two_pi]
    have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), f2 θ =
        ∫ θ in (θq - Real.pi)..(θq + Real.pi), f2 θ := by
      have h1 := hf2_per.intervalIntegral_add_eq (θq - Real.pi) 0
      have h2 : θq - Real.pi + 2 * Real.pi = θq + Real.pi := by ring
      rw [h2, zero_add] at h1
      exact h1.symm
    change 10 / L ^ 2 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), f2 θ
    rw [hshift]
    have hpi_gt : (1 / 10 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf2_cont.intervalIntegrable (θq - Real.pi) (θq - 1 / 10))
      (hf2_cont.intervalIntegrable (θq - 1 / 10) (θq + Real.pi))).symm
    have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf2_cont.intervalIntegrable (θq - 1 / 10) (θq + 1 / 10))
      (hf2_cont.intervalIntegrable (θq + 1 / 10) (θq + Real.pi))).symm
    have hnn1 : 0 ≤ ∫ θ in (θq - Real.pi)..(θq - 1 / 10), f2 θ :=
      intervalIntegral.integral_nonneg (by linarith) (fun θ _ => inv_nonneg.mpr (hf2_pos θ).le)
    have hnn2 : 0 ≤ ∫ θ in (θq + 1 / 10)..(θq + Real.pi), f2 θ :=
      intervalIntegral.integral_nonneg (by linarith) (fun θ _ => inv_nonneg.mpr (hf2_pos θ).le)
    have hmid : 10 / L ^ 2 ≤ ∫ θ in (θq - 1 / 10)..(θq + 1 / 10), f2 θ := by
      have hmono : (∫ _ in (θq - 1 / 10)..(θq + 1 / 10), (50 / L ^ 2)) ≤
          ∫ θ in (θq - 1 / 10)..(θq + 1 / 10), f2 θ :=
        intervalIntegral.integral_mono_on (by linarith : θq - 1 / 10 ≤ θq + 1 / 10)
          intervalIntegrable_const (hf2_cont.intervalIntegrable (θq - 1 / 10) (θq + 1 / 10))
          (fun θ hθ => by
            have hcos := one_sub_sq_div_two_le_cos (θ - θq)
            have hsq : (θ - θq) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
              have h1 : -(1 / 10 : ℝ) ≤ θ - θq := by linarith [hθ.1]
              have h2 : θ - θq ≤ 1 / 10 := by linarith [hθ.2]
              nlinarith
            have hden : r2 ^ 2 + L ^ 2 - 2 * r2 * L * Real.cos (θ - θq) ≤ (1 / 50 : ℝ) * L ^ 2 := by
              dsimp [r2]; nlinarith
            have hinv : ((1 / 50 : ℝ) * L ^ 2)⁻¹ ≤ f2 θ := inv_anti₀ (hf2_pos θ) hden
            have h50 : ((1 / 50 : ℝ) * L ^ 2)⁻¹ = 50 / L ^ 2 := by
              have hL2 : L ^ 2 ≠ 0 := (sq_pos_of_pos hL).ne'
              field_simp [hL2]
            linarith)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hcalc : (θq + 1 / 10 - (θq - 1 / 10)) * (50 / L ^ 2) = 10 / L ^ 2 := by ring
      linarith
    linarith
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hLsq_pos : 0 < L ^ 2 := sq_pos_of_pos hL
  have hstrict : 200 * Real.pi / (81 * L ^ 2) < 10 / L ^ 2 := by
    rw [div_lt_div_iff₀ (by positivity) hLsq_pos]
    nlinarith
  linarith

-- Fubini swap for interval integrals of a continuous function on a rectangle.
private lemma intervalIntegral_swap_of_continuousOn {f : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hf : ContinuousOn (fun q : ℝ × ℝ => f q.1 q.2) (Set.uIcc a b ×ˢ Set.uIcc c d)) :
    (∫ x in a..b, ∫ y in c..d, f x y) = ∫ y in c..d, ∫ x in a..b, f x y := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
    rw [Measure.prod_restrict]
    have hsub : Set.Ioc a b ×ˢ Set.Ioc c d ⊆ Set.uIcc a b ×ˢ Set.uIcc c d :=
      Set.prod_mono
        (Set.Ioc_subset_Icc_self.trans (by rw [Set.uIcc_of_le hab]))
        (Set.Ioc_subset_Icc_self.trans (by rw [Set.uIcc_of_le hcd]))
    exact (hf.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set hsub
  exact MeasureTheory.integral_integral_swap hint

private lemma continuousOn_slice_snd {f : ℝ → ℝ → ℝ} {s t : Set ℝ}
    (hf : ContinuousOn (fun q : ℝ × ℝ => f q.1 q.2) (s ×ˢ t)) {r : ℝ} (hr : r ∈ s) :
    ContinuousOn (fun θ => f r θ) t :=
  hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hθ => ⟨hr, hθ⟩)

private lemma continuousOn_slice_fst {f : ℝ → ℝ → ℝ} {s t : Set ℝ}
    (hf : ContinuousOn (fun q : ℝ × ℝ => f q.1 q.2) (s ×ˢ t)) {θ : ℝ} (hθ : θ ∈ t) :
    ContinuousOn (fun r => f r θ) s :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hr => ⟨hr, hθ⟩)

-- Circulation invariance on an annulus for a closed smooth 1-form `(ω₁, ω₂)` on `M`.
private lemma annulus_circulation_eq {p : ℝ × ℝ} {M : Set (ℝ × ℝ)} (hM_open : IsOpen M)
    {ω₁ ω₂ : ℝ × ℝ → ℝ} (hω1_sm : ContDiffOn ℝ ∞ ω₁ M) (hω2_sm : ContDiffOn ℝ ∞ ω₂ M)
    (hω_closed : ∀ x ∈ M, dx ω₂ x = dy ω₁ x)
    {r1 r2 : ℝ} (hr1_le_r2 : r1 ≤ r2)
    (hγ_mem : ∀ r : ℝ, r1 ≤ r → r ≤ r2 → ∀ θ : ℝ, (p.1 + r * Real.cos θ, p.2 + r * Real.sin θ) ∈ M) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      -r2 * Real.sin θ * ω₁ (p.1 + r2 * Real.cos θ, p.2 + r2 * Real.sin θ) +
      r2 * Real.cos θ * ω₂ (p.1 + r2 * Real.cos θ, p.2 + r2 * Real.sin θ)) =
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      -r1 * Real.sin θ * ω₁ (p.1 + r1 * Real.cos θ, p.2 + r1 * Real.sin θ) +
      r1 * Real.cos θ * ω₂ (p.1 + r1 * Real.cos θ, p.2 + r1 * Real.sin θ)) := by
  let γ : ℝ → ℝ → ℝ × ℝ := fun r θ => (p.1 + r * Real.cos θ, p.2 + r * Real.sin θ)
  let F : ℝ → ℝ → ℝ := fun r θ => -r * Real.sin θ * ω₁ (γ r θ) + r * Real.cos θ * ω₂ (γ r θ)
  let G : ℝ → ℝ → ℝ := fun r θ => Real.cos θ * ω₁ (γ r θ) + Real.sin θ * ω₂ (γ r θ)
  let H : ℝ → ℝ → ℝ := fun r θ =>
    -Real.sin θ * ω₁ (γ r θ) + Real.cos θ * ω₂ (γ r θ) +
    (-r * Real.sin θ) * (Real.cos θ * dx ω₁ (γ r θ) + Real.sin θ * dy ω₁ (γ r θ)) +
    (r * Real.cos θ) * (Real.cos θ * dx ω₂ (γ r θ) + Real.sin θ * dy ω₂ (γ r θ))
  have hchain_r : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ f M → ∀ (r θ : ℝ), r1 ≤ r → r ≤ r2 →
      HasDerivAt (fun s => f (γ s θ))
        (Real.cos θ * dx f (γ r θ) + Real.sin θ * dy f (γ r θ)) r := by
    intro f hf r θ hlo hhi
    have hm : γ r θ ∈ M := hγ_mem r hlo hhi θ
    have hf_at : DifferentiableAt ℝ f (γ r θ) :=
      (hf.differentiableOn (by simp)).differentiableAt (hM_open.mem_nhds hm)
    have hγ_d : HasDerivAt (fun s => γ s θ) (Real.cos θ, Real.sin θ) r := by
      have h1 : HasDerivAt (fun s => p.1 + s * Real.cos θ) (Real.cos θ) r := by
        simpa using ((hasDerivAt_id' r).mul_const (Real.cos θ)).const_add p.1
      have h2 : HasDerivAt (fun s => p.2 + s * Real.sin θ) (Real.sin θ) r := by
        simpa using ((hasDerivAt_id' r).mul_const (Real.sin θ)).const_add p.2
      exact h1.prodMk h2
    have hcomp := hf_at.hasFDerivAt.comp_hasDerivAt r hγ_d
    have hdecomp : (Real.cos θ, Real.sin θ) =
        Real.cos θ • (1, (0 : ℝ)) + Real.sin θ • ((0 : ℝ), 1) := by ext <;> simp
    have hval : fderiv ℝ f (γ r θ) (Real.cos θ, Real.sin θ) =
        Real.cos θ * dx f (γ r θ) + Real.sin θ * dy f (γ r θ) := by
      have h := congr_arg (fderiv ℝ f (γ r θ)) hdecomp
      rw [map_add, map_smul, map_smul, ← dx_eq_fderiv hM_open hf hm, ← dy_eq_fderiv hM_open hf hm] at h
      simpa [smul_eq_mul] using h
    rwa [hval] at hcomp
  have hchain_θ : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ f M → ∀ (r θ : ℝ), r1 ≤ r → r ≤ r2 →
      HasDerivAt (fun φ => f (γ r φ))
        ((-r * Real.sin θ) * dx f (γ r θ) + (r * Real.cos θ) * dy f (γ r θ)) θ := by
    intro f hf r θ hlo hhi
    have hm : γ r θ ∈ M := hγ_mem r hlo hhi θ
    have hf_at : DifferentiableAt ℝ f (γ r θ) :=
      (hf.differentiableOn (by simp)).differentiableAt (hM_open.mem_nhds hm)
    have hγ_d : HasDerivAt (fun φ => γ r φ) (-r * Real.sin θ, r * Real.cos θ) θ := by
      have h1 : HasDerivAt (fun φ => p.1 + r * Real.cos φ) (-r * Real.sin θ) θ := by
        have h := ((Real.hasDerivAt_cos θ).const_mul r).const_add p.1
        have hv : r * -Real.sin θ = -r * Real.sin θ := by ring
        rwa [hv] at h
      have h2 : HasDerivAt (fun φ => p.2 + r * Real.sin φ) (r * Real.cos θ) θ := by
        simpa using ((Real.hasDerivAt_sin θ).const_mul r).const_add p.2
      exact h1.prodMk h2
    have hcomp := hf_at.hasFDerivAt.comp_hasDerivAt θ hγ_d
    have hdecomp : (-r * Real.sin θ, r * Real.cos θ) =
        (-r * Real.sin θ) • (1, (0 : ℝ)) + (r * Real.cos θ) • ((0 : ℝ), 1) := by ext <;> simp
    have hval : fderiv ℝ f (γ r θ) (-r * Real.sin θ, r * Real.cos θ) =
        (-r * Real.sin θ) * dx f (γ r θ) + (r * Real.cos θ) * dy f (γ r θ) := by
      have h := congr_arg (fderiv ℝ f (γ r θ)) hdecomp
      rw [map_add, map_smul, map_smul, ← dx_eq_fderiv hM_open hf hm, ← dy_eq_fderiv hM_open hf hm] at h
      simpa [smul_eq_mul] using h
    rwa [hval] at hcomp
  have hF_deriv_r : ∀ r θ : ℝ, r1 ≤ r → r ≤ r2 → HasDerivAt (fun s => F s θ) (H r θ) r := by
    intro r θ hlo hhi
    have h1 : HasDerivAt (fun s => -s * Real.sin θ) (-Real.sin θ) r := by
      simpa using ((hasDerivAt_id' r).neg).mul_const (Real.sin θ)
    have h2 : HasDerivAt (fun s => s * Real.cos θ) (Real.cos θ) r := by
      simpa using (hasDerivAt_id' r).mul_const (Real.cos θ)
    have hfull := (h1.mul (hchain_r hω1_sm r θ hlo hhi)).add (h2.mul (hchain_r hω2_sm r θ hlo hhi))
    have hval : (-Real.sin θ) * ω₁ (γ r θ) +
        (-r * Real.sin θ) * (Real.cos θ * dx ω₁ (γ r θ) + Real.sin θ * dy ω₁ (γ r θ)) +
        (Real.cos θ * ω₂ (γ r θ) +
        r * Real.cos θ * (Real.cos θ * dx ω₂ (γ r θ) + Real.sin θ * dy ω₂ (γ r θ))) = H r θ := by
      dsimp [H]; ring
    rwa [hval] at hfull
  have hG_deriv_θ : ∀ r θ : ℝ, r1 ≤ r → r ≤ r2 → HasDerivAt (fun φ => G r φ) (H r θ) θ := by
    intro r θ hlo hhi
    have hfull := ((Real.hasDerivAt_cos θ).mul (hchain_θ hω1_sm r θ hlo hhi)).add
      ((Real.hasDerivAt_sin θ).mul (hchain_θ hω2_sm r θ hlo hhi))
    have hcl := hω_closed (γ r θ) (hγ_mem r hlo hhi θ)
    have hval : (-Real.sin θ) * ω₁ (γ r θ) +
        Real.cos θ * ((-r * Real.sin θ) * dx ω₁ (γ r θ) + r * Real.cos θ * dy ω₁ (γ r θ)) +
        (Real.cos θ * ω₂ (γ r θ) +
        Real.sin θ * ((-r * Real.sin θ) * dx ω₂ (γ r θ) + r * Real.cos θ * dy ω₂ (γ r θ))) =
        H r θ := by
      dsimp [H]; rw [hcl]; ring
    rwa [hval] at hfull
  have hH_cont : ContinuousOn (fun q : ℝ × ℝ => H q.1 q.2)
      (Set.uIcc r1 r2 ×ˢ Set.uIcc 0 (2 * Real.pi)) := by
    have hγ_cont : Continuous (fun q : ℝ × ℝ => γ q.1 q.2) :=
      (continuous_const.add (continuous_fst.mul (Real.continuous_cos.comp continuous_snd))).prodMk
        (continuous_const.add (continuous_fst.mul (Real.continuous_sin.comp continuous_snd)))
    have hmaps : Set.MapsTo (fun q : ℝ × ℝ => γ q.1 q.2)
        (Set.uIcc r1 r2 ×ˢ Set.uIcc 0 (2 * Real.pi)) M := by
      intro q hq
      have hq1 : q.1 ∈ Set.uIcc r1 r2 := hq.1
      rw [Set.uIcc_of_le hr1_le_r2] at hq1
      exact hγ_mem q.1 hq1.1 hq1.2 q.2
    have hω1_c := hω1_sm.continuousOn.comp hγ_cont.continuousOn hmaps
    have hω2_c := hω2_sm.continuousOn.comp hγ_cont.continuousOn hmaps
    have hdx1_c := (continuousOn_dx hM_open hω1_sm).comp hγ_cont.continuousOn hmaps
    have hdy1_c := (continuousOn_dy hM_open hω1_sm).comp hγ_cont.continuousOn hmaps
    have hdx2_c := (continuousOn_dx hM_open hω2_sm).comp hγ_cont.continuousOn hmaps
    have hdy2_c := (continuousOn_dy hM_open hω2_sm).comp hγ_cont.continuousOn hmaps
    have hcos_c : ContinuousOn (fun q : ℝ × ℝ => Real.cos q.2)
        (Set.uIcc r1 r2 ×ˢ Set.uIcc 0 (2 * Real.pi)) :=
      (Real.continuous_cos.comp continuous_snd).continuousOn
    have hsin_c : ContinuousOn (fun q : ℝ × ℝ => Real.sin q.2)
        (Set.uIcc r1 r2 ×ˢ Set.uIcc 0 (2 * Real.pi)) :=
      (Real.continuous_sin.comp continuous_snd).continuousOn
    have ht1 := (hsin_c.neg.mul hω1_c).add (hcos_c.mul hω2_c)
    have ht2 := (continuousOn_fst.neg.mul hsin_c).mul ((hcos_c.mul hdx1_c).add (hsin_c.mul hdy1_c))
    have ht3 := (continuousOn_fst.mul hcos_c).mul ((hcos_c.mul hdx2_c).add (hsin_c.mul hdy2_c))
    exact (ht1.add ht2).add ht3
  have hswap : (∫ r in r1..r2, ∫ θ in (0 : ℝ)..(2 * Real.pi), H r θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in r1..r2, H r θ :=
    intervalIntegral_swap_of_continuousOn hr1_le_r2 (by positivity) hH_cont
  have hLHS0 : (∫ r in r1..r2, ∫ θ in (0 : ℝ)..(2 * Real.pi), H r θ) = 0 := by
    have hinner : ∀ r ∈ Set.uIcc r1 r2, (∫ θ in (0 : ℝ)..(2 * Real.pi), H r θ) = 0 := by
      intro r hr
      have hr' : r ∈ Set.Icc r1 r2 := by rwa [Set.uIcc_of_le hr1_le_r2] at hr
      have hH_θ_cont : ContinuousOn (fun θ => H r θ) (Set.uIcc 0 (2 * Real.pi)) :=
        continuousOn_slice_snd hH_cont hr
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hG_deriv_θ r θ hr'.1 hr'.2)
        hH_θ_cont.intervalIntegrable]
      simp [G, γ, Real.cos_two_pi, Real.sin_two_pi]
    rw [intervalIntegral.integral_congr hinner]
    simp
  have hRHS_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in r1..r2, H r θ) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), F r2 θ) - (∫ θ in (0 : ℝ)..(2 * Real.pi), F r1 θ) := by
    have hinner : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        (∫ r in r1..r2, H r θ) = F r2 θ - F r1 θ := by
      intro θ hθ
      have hH_r_cont : ContinuousOn (fun r => H r θ) (Set.uIcc r1 r2) :=
        continuousOn_slice_fst hH_cont hθ
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr => by
          rw [Set.uIcc_of_le hr1_le_r2] at hr
          exact hF_deriv_r r θ hr.1 hr.2)
        hH_r_cont.intervalIntegrable
    rw [intervalIntegral.integral_congr hinner]
    have hF_int : ∀ r : ℝ, r1 ≤ r → r ≤ r2 →
        IntervalIntegrable (fun θ => F r θ) volume 0 (2 * Real.pi) := by
      intro r hlo hhi
      have hγ_c : Continuous (fun θ => γ r θ) :=
        (continuous_const.add (continuous_const.mul Real.continuous_cos)).prodMk
          (continuous_const.add (continuous_const.mul Real.continuous_sin))
      have h1 : Continuous (fun θ => ω₁ (γ r θ)) :=
        hω1_sm.continuousOn.comp_continuous hγ_c (fun θ => hγ_mem r hlo hhi θ)
      have h2 : Continuous (fun θ => ω₂ (γ r θ)) :=
        hω2_sm.continuousOn.comp_continuous hγ_c (fun θ => hγ_mem r hlo hhi θ)
      exact (((continuous_const.mul Real.continuous_sin).mul h1).add
        ((continuous_const.mul Real.continuous_cos).mul h2)).intervalIntegrable 0 (2 * Real.pi)
    exact intervalIntegral.integral_sub (hF_int r2 hr1_le_r2 le_rfl) (hF_int r1 le_rfl hr1_le_r2)
  have h_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi), F r2 θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), F r1 θ := by linarith
  exact h_eq

private lemma no_compatible_metric {p q : ℝ × ℝ} (hpq : p ≠ q) :
    ¬ ∃ g : MetricField,
      IsRiemannianMetricOn (puncturedPlane p q) g ∧
      IsUnitSpeedGeodesicVF (puncturedPlane p q) g (Xvf p q) := by
  rintro ⟨g, hg, hgeo⟩
  let M := puncturedPlane p q
  have hM_open : IsOpen M := isOpen_puncturedPlane p q
  have hqp : (q.1 - p.1, q.2 - p.2) ≠ (0 : ℝ × ℝ) := by
    intro h0; apply hpq
    have h1 : q.1 - p.1 = 0 := congr_arg Prod.fst h0
    have h2 : q.2 - p.2 = 0 := congr_arg Prod.snd h0
    ext <;> linarith
  rcases exists_polar hqp with ⟨L, θq, hL, hLsq, hq1, hq2⟩
  dsimp only at hLsq hq1 hq2
  let ω₁ : ℝ × ℝ → ℝ := fun z => g.g11 z * (Xvf p q z).1 + g.g12 z * (Xvf p q z).2
  let ω₂ : ℝ × ℝ → ℝ := fun z => g.g12 z * (Xvf p q z).1 + g.g22 z * (Xvf p q z).2
  have hω_closed : ∀ x ∈ M, dx ω₂ x = dy ω₁ x :=
    dual_closed_of_unitSpeedGeodesic hM_open hg (contDiff_Xvf p q).contDiffOn
      (fun x hx => Xvf_ne_zero hx) hgeo
  have hω1_sm : ContDiffOn ℝ ∞ ω₁ M :=
    (hg.1.mul (contDiff_fst.comp_contDiffOn (contDiff_Xvf p q).contDiffOn)).add
      (hg.2.1.mul (contDiff_snd.comp_contDiffOn (contDiff_Xvf p q).contDiffOn))
  have hω2_sm : ContDiffOn ℝ ∞ ω₂ M :=
    (hg.2.1.mul (contDiff_fst.comp_contDiffOn (contDiff_Xvf p q).contDiffOn)).add
      (hg.2.2.1.mul (contDiff_snd.comp_contDiffOn (contDiff_Xvf p q).contDiffOn))
  have hγ_mem : ∀ r : ℝ, 0 < r → r < L → ∀ θ : ℝ,
      (p.1 + r * Real.cos θ, p.2 + r * Real.sin θ) ∈ M := by
    intro r hr0 hrL θ
    refine ⟨?_, ?_⟩
    · intro hp_eq
      have h1 : r * Real.cos θ = 0 := by linarith [congr_arg Prod.fst hp_eq]
      have h2 : r * Real.sin θ = 0 := by linarith [congr_arg Prod.snd hp_eq]
      have hsq : r ^ 2 = (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq θ]
      nlinarith [sq_pos_of_pos hr0]
    · intro hq_eq
      have hd0 : sqDist q (p.1 + r * Real.cos θ, p.2 + r * Real.sin θ) = 0 := by
        rw [hq_eq]; simp [sqDist]
      rw [sqDist_polar p q hq1 hq2 r θ] at hd0
      have hle : Real.cos (θ - θq) ≤ 1 := Real.cos_le_one _
      have hpos : 0 < (r - L) ^ 2 := sq_pos_of_ne_zero (by linarith)
      nlinarith [mul_pos hr0 hL]
  have hcirc := annulus_circulation_eq (p := p) hM_open hω1_sm hω2_sm hω_closed
    (r1 := L / 10) (r2 := 9 * L / 10) (by linarith)
    (fun r hlo hhi θ => hγ_mem r (by linarith) (by linarith) θ)
  have hF_formula : ∀ {r : ℝ}, 0 < r → r < L → ∀ θ : ℝ,
      -r * Real.sin θ * ω₁ (p.1 + r * Real.cos θ, p.2 + r * Real.sin θ) +
      r * Real.cos θ * ω₂ (p.1 + r * Real.cos θ, p.2 + r * Real.sin θ) =
      (r ^ 2 + L ^ 2 - 2 * r * L * Real.cos (θ - θq))⁻¹ := by
    intro r hr0 hrL θ
    set z : ℝ × ℝ := (p.1 + r * Real.cos θ, p.2 + r * Real.sin θ)
    have hm : z ∈ M := hγ_mem r hr0 hrL θ
    have hunit := (hgeo z hm).1
    have hunit' : ω₁ z * (Xvf p q z).1 + ω₂ z * (Xvf p q z).2 = 1 := by
      rw [← hunit]; unfold gEval ω₁ ω₂; ring
    have hX1 : (Xvf p q z).1 = sqDist q z * (-r * Real.sin θ) := by
      unfold Xvf; dsimp [z]; ring
    have hX2 : (Xvf p q z).2 = sqDist q z * (r * Real.cos θ) := by
      unfold Xvf; dsimp [z]; ring
    rw [hX1, hX2] at hunit'
    have hfactor : sqDist q z * (-r * Real.sin θ * ω₁ z + r * Real.cos θ * ω₂ z) = 1 := by
      linarith
    have hsq_eq : sqDist q z = r ^ 2 + L ^ 2 - 2 * r * L * Real.cos (θ - θq) :=
      sqDist_polar p q hq1 hq2 r θ
    rw [← hsq_eq]
    exact eq_inv_of_mul_eq_one_right hfactor
  simp_rw [hF_formula (r := 9 * L / 10) (by linarith) (by linarith),
    hF_formula (r := L / 10) (by linarith) (by linarith)] at hcirc
  linarith [circulation_lt (θq := θq) hL]

end OMA.P_mo_336461

theorem OMA.solution : type_of% @OMA.S_mo_336461.main := by
  open OMA.S_mo_336461 OMA.P_mo_336461 in
  intro p q hpq
  exact ⟨Xvf p q, isCompleteVFOn_Xvf hpq, geodesible_Xvf p q, no_compatible_metric hpq⟩
