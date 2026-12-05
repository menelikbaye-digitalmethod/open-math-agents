import OMAStatements.S_mo_272500
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Order.Compact

/-!
Disproof of `OMA.S_mo_272500.main` (MathOverflow 272500 — Is every vector field a gradient vector
field with respect to a pseudo metric?).

Take the smooth (polynomial) vector field `X(p) = (‖p‖² - 1) e₀` on `ℝ²`, whose zero set is the
unit circle `S¹ = {p ∈ ℝ² : ‖p‖ = 1}`.
Suppose `g` is a non-degenerate pseudo-Riemannian metric on `ℝ²` and `f ∈ C^∞(ℝ²)` satisfies
`g p (X p) v = fderiv ℝ f p v` for all `p, v ∈ ℝ²`.
1. Whenever `‖p‖ = 1`, `X p = 0`, so `fderiv ℝ f p = 0`. Along the unit circle parametrization
   `γ(t) = cos t • e₀ + sin t • e₁`, `(f ∘ γ)'(t) = 0`, so `f` is constant (equal to `c := f e₀`)
   on `S¹`.
2. On the compact closed unit disk `closedBall 0 1`, `f` attains its maximum and minimum. Neither
   can be strictly above or below `c`, because any interior extremum `p ∈ ball 0 1` would satisfy
   `fderiv ℝ f p = 0`, hence `g p (X p) · = 0`, hence `X p = 0` by non-degeneracy, contradicting
   `‖p‖ < 1`.
3. Therefore `f` is constant on `ball 0 1`, so `fderiv ℝ f 0 = 0`, hence `X 0 = 0` by
   non-degeneracy, contradicting `X 0 = -e₀ ≠ 0`.
-/

namespace OMA.P_mo_272500

open OMA.S_mo_272500
open scoped ContDiff RealInnerProductSpace

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def e0 : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
private noncomputable def e1 : E2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private noncomputable def Xvf (p : E2) : E2 := (‖p‖ ^ 2 - 1) • e0

private lemma contDiff_Xvf : ContDiff ℝ ∞ Xvf := by
  have hsq : ContDiff ℝ ∞ (fun p : E2 => ‖p‖ ^ 2) := by
    have : (fun p : E2 => ‖p‖ ^ 2) = (fun p : E2 => inner ℝ p p) := by
      funext p
      exact (real_inner_self_eq_norm_sq p).symm
    rw [this]
    exact contDiff_id.inner ℝ contDiff_id
  exact (hsq.sub contDiff_const).smul contDiff_const

private noncomputable def circleCurve (t : ℝ) : E2 :=
  Real.cos t • e0 + Real.sin t • e1

private lemma norm_circleCurve (t : ℝ) : ‖circleCurve t‖ = 1 := by
  have hsq : ‖circleCurve t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [circleCurve, e0, e1, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (circleCurve t)]

private lemma differentiable_circleCurve : Differentiable ℝ circleCurve := by
  unfold circleCurve
  exact (Differentiable.smul Real.differentiable_cos (differentiable_const e0)).add
    (Differentiable.smul Real.differentiable_sin (differentiable_const e1))

private lemma eq_circleCurve_of_norm_eq_one {p : E2} (hp : ‖p‖ = 1) :
    ∃ t : ℝ, circleCurve t = p := by
  let z : ℂ := ⟨p 0, p 1⟩
  have hz_sq : p 0 ^ 2 + p 1 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq p
    rw [hp, one_pow, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hz_norm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [z, ← sq, hz_sq]
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz_norm
    norm_num at hz_norm
  refine ⟨Complex.arg z, ?_⟩
  ext i
  fin_cases i
  · simp only [circleCurve, e0, e1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.single, PiLp.single_apply]
    have hcos := Complex.cos_arg hz_ne
    rw [hz_norm, div_one] at hcos
    simpa [z] using hcos
  · simp only [circleCurve, e0, e1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.single, PiLp.single_apply]
    have hsin := Complex.sin_arg z
    rw [hz_norm, div_one] at hsin
    simpa [z] using hsin

private lemma e0_ne_zero : e0 ≠ 0 := by
  intro h
  have := congr_arg (fun v : E2 => v 0) h
  simp [e0] at this

private lemma Xvf_eq_zero_iff (p : E2) : Xvf p = 0 ↔ ‖p‖ = 1 := by
  constructor
  · intro h
    rw [Xvf, smul_eq_zero] at h
    rcases h with h1 | h2
    · nlinarith [norm_nonneg p]
    · exact absurd h2 e0_ne_zero
  · intro h
    simp [Xvf, h]

end OMA.P_mo_272500

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_272500.main) := by
  open OMA.S_mo_272500 OMA.P_mo_272500 in
  intro hmain
  rcases hmain Xvf contDiff_Xvf with ⟨g, f, ⟨_, _, hnondeg⟩, hf_smooth, hgrad⟩
  have hf_diff : Differentiable ℝ f := hf_smooth.differentiable (by simp)
  have hf_cont : Continuous f := hf_diff.continuous
  have hfderiv_zero_iff : ∀ p : E2, fderiv ℝ f p = 0 ↔ ‖p‖ = 1 := by
    intro p
    constructor
    · intro h0
      have hX : Xvf p = 0 := hnondeg p (Xvf p) (fun v => by rw [hgrad p v, h0]; simp)
      exact (Xvf_eq_zero_iff p).mp hX
    · intro h1
      ext v
      rw [← hgrad p v, (Xvf_eq_zero_iff p).mpr h1]
      simp
  -- Step 1: `f` is constant on the unit circle `S¹`, equal to `c := f e0`.
  let c : ℝ := f e0
  have hf_sphere : ∀ p : E2, ‖p‖ = 1 → f p = c := by
    intro p hp
    rcases eq_circleCurve_of_norm_eq_one hp with ⟨t, rfl⟩
    have hderiv_zero : ∀ s : ℝ, deriv (f ∘ circleCurve) s = 0 := by
      intro s
      have hhas : HasDerivAt (f ∘ circleCurve)
          (fderiv ℝ f (circleCurve s) (deriv circleCurve s)) s :=
        (hf_diff (circleCurve s)).hasFDerivAt.comp_hasDerivAt s
          (differentiable_circleCurve s).hasDerivAt
      rw [hhas.deriv, (hfderiv_zero_iff (circleCurve s)).mpr (norm_circleCurve s)]
      simp
    have hconst := is_const_of_deriv_eq_zero (hf_diff.comp differentiable_circleCurve)
      hderiv_zero t 0
    have h0 : circleCurve 0 = e0 := by
      simp [circleCurve]
    simpa [Function.comp, h0, c] using hconst
  -- Step 2: `f` is constant on `closedBall 0 1` by compactness and interior extrema.
  have hcb_compact : IsCompact (Metric.closedBall (0 : E2) 1) := isCompact_closedBall 0 1
  have hcb_nonempty : (Metric.closedBall (0 : E2) 1).Nonempty :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  rcases hcb_compact.exists_isMaxOn hcb_nonempty hf_cont.continuousOn with ⟨pMax, hpMax_mem, hpMax⟩
  rcases hcb_compact.exists_isMinOn hcb_nonempty hf_cont.continuousOn with ⟨pMin, hpMin_mem, hpMin⟩
  have hmax_le : f pMax ≤ c := by
    by_contra hgt
    push Not at hgt
    have hpMax_norm_le : ‖pMax‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hpMax_mem
    have hpMax_ne_one : ‖pMax‖ ≠ 1 := by
      intro h1
      linarith [hf_sphere pMax h1]
    have hpMax_ball : pMax ∈ Metric.ball (0 : E2) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_ne hpMax_norm_le hpMax_ne_one
    have hlocMax : IsLocalMax f pMax :=
      hpMax.isLocalMax
        (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hpMax_ball) Metric.ball_subset_closedBall)
    have hfd0 : fderiv ℝ f pMax = 0 := hlocMax.fderiv_eq_zero
    exact hpMax_ne_one ((hfderiv_zero_iff pMax).mp hfd0)
  have hmin_ge : c ≤ f pMin := by
    by_contra hlt
    push Not at hlt
    have hpMin_norm_le : ‖pMin‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hpMin_mem
    have hpMin_ne_one : ‖pMin‖ ≠ 1 := by
      intro h1
      linarith [hf_sphere pMin h1]
    have hpMin_ball : pMin ∈ Metric.ball (0 : E2) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_ne hpMin_norm_le hpMin_ne_one
    have hlocMin : IsLocalMin f pMin :=
      hpMin.isLocalMin
        (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hpMin_ball) Metric.ball_subset_closedBall)
    have hfd0 : fderiv ℝ f pMin = 0 := hlocMin.fderiv_eq_zero
    exact hpMin_ne_one ((hfderiv_zero_iff pMin).mp hfd0)
  -- Step 3: `f` is constant on `ball 0 1`, so `fderiv ℝ f 0 = 0`, contradicting `‖0‖ ≠ 1`.
  have hf_eq_c_on_ball : ∀ p ∈ Metric.ball (0 : E2) 1, f p = c := by
    intro p hp
    have hp_cb : p ∈ Metric.closedBall (0 : E2) 1 := Metric.ball_subset_closedBall hp
    exact le_antisymm (le_trans (hpMax hp_cb) hmax_le) (le_trans hmin_ge (hpMin hp_cb))
  have hf_ev_const : f =ᶠ[nhds (0 : E2)] fun _ => c :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Metric.ball 0 1, Metric.ball_mem_nhds 0 zero_lt_one, hf_eq_c_on_ball⟩
  have hfd0 : fderiv ℝ f 0 = 0 := by
    simp [hf_ev_const.fderiv_eq]
  have hnorm0 : ‖(0 : E2)‖ = 1 := (hfderiv_zero_iff 0).mp hfd0
  simp at hnorm0
