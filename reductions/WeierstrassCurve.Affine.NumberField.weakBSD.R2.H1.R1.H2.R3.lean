import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Recovering the theta scale from its energy

The first moment of the squared real log-theta profile fixes the only possible
reflection center for a nonzero profile. The integral overlap at that center
can be computed by pairing the Dirichlet coefficients. Saturation of its
absolute value gives pointwise reflection by the squared-error identity.
-/

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R3 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2
-- Credit: @andrewleber

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R3

open MeasureTheory Filter Set
open scoped Topology

/-- A reflected profile has its squared-mass barycenter at the reflection center. -/
theorem center_moment (v : ℝ → ℝ) (b : ℝ)
    (hi : Integrable (fun t => v t ^ 2)) (hm : Integrable (fun t => t * v t ^ 2))
    (href : ∀ t, v (2*b-t)^2 = v t^2) :
    (∫ t, t * v t^2) = b * ∫ t, v t^2 := by
  have hs := integral_sub_left_eq_self (fun t : ℝ => t * v t^2) volume (2*b)
  simp only [href] at hs
  have hfun : (fun t : ℝ => (2*b-t)*v t^2) =
      fun t => (2*b)*v t^2 - t*v t^2 := by funext; ring
  rw [hfun, integral_sub (hi.const_mul _) hm, integral_const_mul] at hs
  linarith

theorem unique_center (v : ℝ → ℝ) (b : ℝ)
    (hi : Integrable (fun t => v t^2)) (hm : Integrable (fun t => t*v t^2))
    (hn : (∫ t, v t^2) ≠ 0) (href : ∀ t, v (2*b-t)^2 = v t^2) :
    (∫ t, t*v t^2)/(∫ t, v t^2) = b :=
  (div_eq_iff hn).mpr (center_moment v b hi hm href)

theorem reflected_error (v : ℝ → ℝ) (b e : ℝ) (he : e^2 = 1)
    (hc : Continuous v) (hi : Integrable (fun t => v t^2)) :
    Integrable (fun t => (v (2*b-t) - e*v t)^2) ∧
    (∫ t, (v (2*b-t) - e*v t)^2) =
      2*((∫ t, v t^2) - e * ∫ t, v t * v (2*b-t)) := by
  let w := fun t => v (2*b-t)
  have hwc : Continuous w := hc.comp (continuous_const.sub continuous_id)
  have hwi : Integrable (fun t => w t ^ 2) := hi.comp_sub_left (2*b)
  have hv2 := (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr hi
  have hw2 := (memLp_two_iff_integrable_sq hwc.aestronglyMeasurable).mpr hwi
  have hprod : Integrable (fun t => v t*w t) := hv2.integrable_mul hw2
  have heq : (fun t => (v (2*b-t) - e*v t)^2) =
      fun t => (w t^2 + v t^2) - (2*e)*(v t*w t) := by
    funext t; change (w t - e*v t)^2 = _
    nlinarith only [show e^2*(v t)^2 = (v t)^2 by rw [he, one_mul]]
  rw [heq]
  refine ⟨(hwi.add hi).sub (hprod.const_mul _), ?_⟩
  have hadd : Integrable (fun t => w t^2 + v t^2) := hwi.add hi
  rw [integral_sub hadd (hprod.const_mul (2*e)), integral_add hwi hi, integral_const_mul]
  change (∫ t, v (2*b-t)^2) + _ - _ = _
  rw [integral_sub_left_eq_self (fun t => v t^2) volume (2*b)]
  dsimp only [w]; ring

theorem reflection_of_saturation (v : ℝ → ℝ) (b : ℝ)
    (hc : Continuous v) (hi : Integrable (fun t => v t^2))
    (hs : (∫ t, v t*v (2*b-t))^2 = (∫ t, v t^2)^2) :
    ∃ e : ℝ, (e=1 ∨ e= -1) ∧ ∀ t, v (2*b-t) = e*v t := by
  obtain ⟨e, he, hε⟩ : ∃ e : ℝ, (e=1 ∨ e= -1) ∧
      (∫ t, v t^2) = e * ∫ t, v t*v (2*b-t) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
    · exact ⟨1, Or.inl rfl, by linarith⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  obtain ⟨hint, hval⟩ := reflected_error v b e (by rcases he with rfl|rfl <;> norm_num) hc hi
  have hval' : (∫ t, (v (2*b-t) - e*v t)^2) = 0 := by linarith
  have hzero := (integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg _) hint).mp hval'
  have hz : (fun t => (v (2*b-t) - e*v t)^2) = 0 :=
    MeasureTheory.Measure.eq_of_ae_eq hzero (by fun_prop) continuous_const
  refine ⟨e, he, fun t => ?_⟩
  have h := congrFun hz t
  change (v (2*b-t) - e*v t)^2 = 0 at h
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h)

/-- Expand the reflected overlap as an absolutely integrated double sum. -/
theorem coefficient_overlap (A : ℕ → ℝ) (W : ℝ → ℝ) (b : ℝ)
    (T : ℕ → ℝ → ℝ) (hT : ∀ n u, T n u = A n * W (n * Real.exp u))
    (v : ℝ → ℝ) (hv : ∀ u, v u = Real.exp u * ∑' n, T n u)
    (hs : ∀ u, Summable (fun n => T n u))
    (hi : ∀ r : ℕ × ℕ, Integrable (fun u => T r.1 u * T r.2 (2*b-u)))
    (hn : Summable (fun r : ℕ × ℕ => ∫ u, ‖T r.1 u * T r.2 (2*b-u)‖)) :
    (∫ u, v u * v (2*b-u)) = Real.exp (2*b) * ∑' r : ℕ × ℕ,
      (A r.1 * A r.2) * ∫ u, W (r.1 * Real.exp u) * W (r.2 * Real.exp (2*b-u)) := by
  have hp (u : ℝ) : v u * v (2*b-u) = Real.exp (2*b) *
      ∑' r : ℕ × ℕ, T r.1 u * T r.2 (2*b-u) := by
    rw [hv, hv, ← tsum_mul_tsum_of_summable_norm (hs u).norm (hs (2*b-u)).norm]
    have he : Real.exp u * Real.exp (2*b-u) = Real.exp (2*b) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← he]; ring
  simp_rw [hp]
  rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm hi hn]
  congr 1
  apply tsum_congr
  intro r
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [hT, hT]; ring

/-- Regularity and integrability of the unit-scale profile and its energy moment. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let W := fun t : ℝ => ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.exp (-(t*Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let T := fun (n : ℕ) (u : ℝ) => (E.LFunction n : ℝ) * W (n * Real.exp u)
    let v := fun u : ℝ => Real.exp u * ∑' n, T n u
    Continuous v ∧ Integrable (fun t => v t^2) ∧ Integrable (fun t => t*v t^2)

/-- Absolute bounds permitting a double coefficient sum under the overlap integral. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let W := fun t : ℝ => ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.exp (-(t*Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let T := fun (n : ℕ) (u : ℝ) => (E.LFunction n : ℝ) * W (n * Real.exp u)
    (∀ u, Summable (fun n => T n u)) ∧ ∀ b : ℝ,
      (∀ r : ℕ × ℕ, Integrable (fun u => T r.1 u * T r.2 (2*b-u))) ∧
      Summable (fun r : ℕ × ℕ => ∫ u, ‖T r.1 u * T r.2 (2*b-u)‖)

/-- The pairing of the arithmetic coefficients saturates the energy bound
at the prescribed center. There is no scale or sign to choose. -/
def H3 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let W := fun t : ℝ => ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.exp (-(t*Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let T := fun (n : ℕ) (u : ℝ) => (E.LFunction n : ℝ) * W (n * Real.exp u)
    let v := fun u : ℝ => Real.exp u * ∑' n, T n u
    let mass := ∫ t, v t^2
    let b := (∫ t, t*v t^2)/mass
    (Real.exp (2*b) * ∑' r : ℕ × ℕ,
      ((E.LFunction r.1 : ℝ) * (E.LFunction r.2 : ℝ)) *
      ∫ u, W (r.1 * Real.exp u) * W (r.2 * Real.exp (2*b-u)))^2 = mass^2

theorem log_inversion (θ : ℝ → ℝ) (v : ℝ → ℝ) (b e : ℝ)
    (hv : ∀ t, v t = Real.exp t * θ (Real.exp t))
    (hs : ∀ t, v (2*b-t) = e*v t) {x : ℝ} (hx : 0<x) :
    θ (Real.exp b*(1/x)) = e*x^2*θ (Real.exp b*x) := by
  have he := hs (b + Real.log x)
  rw [show 2*b-(b+Real.log x) = b-Real.log x by ring,
    hv, hv, Real.exp_sub, Real.exp_add, Real.exp_log hx] at he
  rw [← div_eq_mul_one_div]
  have hn := (Real.exp_pos b).ne'
  field_simp at he
  linear_combination he

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1.H2 := by
  intro reg absolute saturated K _ _ _ E _
  let W := fun t : ℝ => ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.exp (-(t*Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
  let T := fun (n : ℕ) (u : ℝ) => (E.LFunction n : ℝ) * W (n * Real.exp u)
  let v := fun u : ℝ => Real.exp u * ∑' n, T n u
  let b := (∫ t, t*v t^2)/(∫ t, v t^2)
  obtain ⟨hc,hi,_⟩ := reg K E
  obtain ⟨hs,hh⟩ := absolute K E
  obtain ⟨hint,hsum⟩ := hh b
  have he := coefficient_overlap (fun n => (E.LFunction n : ℝ)) W b T (fun _ _ => rfl)
    v (fun _ => rfl) hs hint hsum
  obtain ⟨e,hε,href⟩ := reflection_of_saturation v b hc hi
    (he ▸ saturated K E)
  refine ⟨Real.exp b, Real.exp_pos b, (e:ℂ), ?_, ?_⟩
  · rcases hε with rfl|rfl <;> simp
  · intro x hx
    let θ := fun y : ℝ => ∑' n : ℕ, (E.LFunction n : ℝ)*W (n*y)
    have h := log_inversion θ v b e (fun _ => rfl) href hx
    have liftθ (z : ℝ) : (θ (Real.exp b*z) : ℂ) = ∑' n : ℕ,
        (E.LFunction n : ℂ) * (W (Real.exp b*n*z) : ℂ) := by
      rw [show θ (Real.exp b*z) = ∑' n : ℕ, (E.LFunction n : ℝ)*W (n*(Real.exp b*z)) from rfl,
        Complex.ofReal_tsum]
      apply tsum_congr; intro n
      push_cast
      rw [show (n:ℝ)*(Real.exp b*z) = Real.exp b*n*z by ring]
    change (∑' n : ℕ, (E.LFunction n : ℂ) * (W (Real.exp b*n*(1/x)) : ℂ)) = _
    rw [← liftθ (1/x), h]
    push_cast
    rw [liftθ]

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R3
