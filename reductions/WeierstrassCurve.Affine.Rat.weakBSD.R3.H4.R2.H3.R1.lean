import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.AbsMax

/-! A disk-growth test for the finite-sum gap. The number of independent points
in a certificate sets the allowable growth from an interior sample to the circle.
Dividing out a hypothetical zero of order m+1 and applying the maximum modulus
principle gives a nonzero central derivative of order at most m. The parent's
diagonal convergence turns this into a fixed positive gap. -/

open Filter
open scoped Topology

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R1

/-- The analytic continuation and absolute convergence used by the diagonal theorem. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∃ F, HasseWeil.HasAnalyticContinuation E F) ∧
      LSeriesSummable (fun n : ℕ => (E.LFunction n : ℂ)) 3

/-- Finite generation of the group of rational points, as in Mordell–Weil. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Module.Finite ℤ E.Point

/-- After the central value and first derivative vanish, exhibit independent points
and a disk on which the growth from an interior sample is small enough for their count. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (F : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E F → F 1 = 0 → deriv F 1 = 0 →
    ∃ (m : ℕ) (P : Fin m → E.Point) (R M : ℝ) (w : ℂ),
      LinearIndependent ℤ P ∧ 0 < R ∧ ‖w - 1‖ ≤ R ∧
      (∀ z ∈ Metric.sphere 1 R, ‖F z‖ ≤ M) ∧
      M * (‖w - 1‖ / R) ^ (m + 1) < ‖F w‖

theorem central_derivative_of_disk_growth
    {F : ℂ → ℂ} (hf : Differentiable ℂ F) (c w : ℂ) (r : ℕ)
    {R M : ℝ} (hR : 0 < R) (hw : ‖w - c‖ ≤ R)
    (hcircle : ∀ z ∈ Metric.sphere c R, ‖F z‖ ≤ M)
    (hgap : M * (‖w - c‖ / R) ^ (r+1) < ‖F w‖) :
    ∃ j ≤ r, iteratedDeriv j F c ≠ 0 := by
  classical
  by_contra! hz
  let n := r+1
  have ha : AnalyticAt ℂ F c := hf.analyticAt c
  have ho : (n : ℕ∞) ≤ analyticOrderAt F c :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).2 fun j hj =>
      hz j (Nat.le_of_lt_succ hj)
  obtain ⟨g, hg, hfg⟩ := (natCast_le_analyticOrderAt ha).1 ho
  let G (z : ℂ) := if z = c then g z else F z / (z-c)^n
  have hnear : G =ᶠ[𝓝 c] g := by
    filter_upwards [hfg] with z h
    by_cases he : z = c
    · simp [G, he]
    · simp only [G, if_neg he, h, smul_eq_mul]
      field_simp [sub_ne_zero.mpr he]
  have hG : Differentiable ℂ G := by
    intro z
    by_cases he : z = c
    · subst z
      exact (hg.congr hnear.symm).differentiableAt
    · have hh : G =ᶠ[𝓝 z] (fun u => F u / (u-c)^n) := by
        filter_upwards [isOpen_ne.mem_nhds he] with u hu using if_neg hu
      have hd : DifferentiableAt ℂ (fun u : ℂ => (u-c)^n) z := by fun_prop
      exact ((hf z).div hd (pow_ne_zero n (sub_ne_zero.mpr he))).congr_of_eventuallyEq hh
  have hfac (z : ℂ) : F z = (z-c)^n * G z := by
    by_cases he : z = c
    · subst z
      simpa [G, smul_eq_mul] using Filter.Eventually.self_of_nhds hfg
    · simp only [G, if_neg he]
      field_simp [sub_ne_zero.mpr he]
  have hs (z : ℂ) (hz' : z ∈ frontier (Metric.ball c R)) :
      ‖G z‖ ≤ M / R^n := by
    rw [frontier_ball c hR.ne'] at hz'
    have h := hcircle z hz'
    rw [hfac z, norm_mul, norm_pow, mem_sphere_iff_norm.mp hz'] at h
    exact (le_div_iff₀ (pow_pos hR n)).2 (by linarith)
  have hw' : w ∈ closure (Metric.ball c R) := by
    rw [closure_ball c hR.ne']
    exact mem_closedBall_iff_norm.mpr hw
  have hb := Complex.norm_le_of_forall_mem_frontier_norm_le
    Metric.isBounded_ball hG.diffContOnCl hs hw'
  apply (not_le_of_gt hgap)
  calc
    ‖F w‖ = ‖w-c‖ ^ n * ‖G w‖ := by rw [hfac w, norm_mul, norm_pow]
    _ ≤ ‖w-c‖ ^ n * (M / R^n) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = M * (‖w-c‖ / R) ^ (r+1) := by rw [div_pow]; dsimp [n]; ring

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2.H3 := by
  intro analytic finiteGen certificate E _
  dsimp only
  intro hfirst
  obtain ⟨⟨F, hF⟩, hsum⟩ := analytic E
  let a : ℕ → ℂ := fun n => (E.LFunction n : ℂ)
  have hdiff : Differentiable ℂ F := fun z => (hF.1 z).differentiableAt
  have hagree : F =ᶠ[𝓝 4] LSeries a := by
    filter_upwards [(Complex.isOpen_re_gt (3 / 2)).mem_nhds
      (by norm_num : (3 / 2 : ℝ) < (4 : ℂ).re)] with s hs
    exact hF.2 s hs
  have hlim := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2.central_derivative_diagonal
    hdiff hagree hsum
  have hz (j : ℕ) (hj : j < 2) : iteratedDeriv j F 1 = 0 :=
    tendsto_nhds_unique (hlim j) (hfirst j hj)
  obtain ⟨m, P, R, M, w, hP, hR, hw, hcircle, hgap⟩ :=
    certificate E F hF (by simpa using hz 0 (by decide)) (by simpa using hz 1 (by decide))
  obtain ⟨j, hj, hne⟩ := central_derivative_of_disk_growth hdiff 1 w m hR hw hcircle hgap
  have : Module.Finite ℤ E.Point := finiteGen E
  have hm : m ≤ Module.finrank ℤ E.Point := by simpa using hP.fintype_card_le_finrank
  have hpos := norm_pos_iff.mpr hne
  refine ⟨‖iteratedDeriv j F 1‖ / 2, half_pos hpos, ?_⟩
  exact (((hlim j).norm.eventually (lt_mem_nhds (half_lt_self hpos))).mono
    fun K hK => ⟨j, hj.trans hm, hK.le⟩).frequently

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H3_R1
