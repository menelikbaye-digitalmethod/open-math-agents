import OMAStatements.S_mo_115803
import Mathlib

open Filter Topology
open scoped ContDiff
open OMA.S_mo_115803

namespace OMA.P_mo_115803

/-- Derivative of `x * |x|` is `2 * |x|`. -/
theorem g1_deriv (s : ℝ) : HasDerivAt (fun x : ℝ => x * |x|) (2 * |s|) s := by
  rcases eq_or_ne s 0 with rfl | hs
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add, abs_zero, mul_zero, sub_zero, smul_eq_mul]
    have : Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 0) := by
      have := (continuous_abs.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
      simpa using this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    rw [← mul_assoc, inv_mul_cancel₀ ht', one_mul]
  · have h : HasDerivAt (fun x : ℝ => x * |x|) (1 * |s| + s * (SignType.sign s : ℝ)) s :=
      (hasDerivAt_id' s).mul (hasDerivAt_abs hs)
    convert h using 1
    rcases lt_or_gt_of_ne hs with h' | h'
    · rw [abs_of_neg h', sign_neg h', SignType.coe_neg_one]; ring
    · rw [abs_of_pos h', sign_pos h', SignType.coe_one]; ring

/-- Derivative of `x^2 * |x|` is `3 * x * |x|`. -/
theorem F_deriv (s : ℝ) : HasDerivAt (fun x : ℝ => x * (x * |x|)) (3 * (s * |s|)) s := by
  have h : HasDerivAt (fun x : ℝ => x * (x * |x|)) (1 * (s * |s|) + s * (2 * |s|)) s :=
    (hasDerivAt_id' s).mul (g1_deriv s)
  convert h using 1
  ring

/-- `deriv` form of `F_deriv`. -/
theorem deriv_F : deriv (fun x : ℝ => x * (x * |x|)) = fun s => 3 * (s * |s|) :=
  funext fun s => (F_deriv s).deriv

/-- `deriv` form of `g1_deriv`. -/
theorem deriv_g1 : deriv (fun x : ℝ => x * |x|) = fun s => 2 * |s| :=
  funext fun s => (g1_deriv s).deriv

/-- `x^2 * |x|` is `C^2`. -/
theorem F_C2 : ContDiff ℝ 2 (fun x : ℝ => x * (x * |x|)) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun s => (F_deriv s).differentiableAt, by simp, ?_⟩
  rw [deriv_F]
  refine ContDiff.mul contDiff_const ?_
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun s => (g1_deriv s).differentiableAt, by simp, ?_⟩
  rw [deriv_g1, contDiff_zero]
  fun_prop

/-- `x^2 * |x|` is not `C^3`. -/
theorem F_not_C3 : ¬ ContDiff ℝ 3 (fun x : ℝ => x * (x * |x|)) := by
  intro h
  rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiff_succ_iff_deriv, deriv_F] at h
  have h2 := h.2.2
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at h2
  have h3 := h2.2.2
  have : deriv (fun s : ℝ => 3 * (s * |s|)) = fun s => 3 * (2 * |s|) :=
    funext fun s => ((g1_deriv s).const_mul 3).deriv
  rw [this] at h3
  have hd : DifferentiableAt ℝ (fun s : ℝ => 3 * (2 * |s|)) 0 :=
    (h3.differentiable one_ne_zero) 0
  apply not_differentiableAt_abs_zero
  have := hd.const_mul (1/6 : ℝ)
  have e : (abs : ℝ → ℝ) = fun y => 1/6*(3*(2*|y|)) := by
    funext y; ring
  rw [e]; exact this

end OMA.P_mo_115803

open OMA.P_mo_115803 in
theorem OMA.solution : type_of% @OMA.S_mo_115803.main := by
  let F : ℝ → ℝ := fun x => x * (x * |x|)
  refine ⟨fun _ x y => F (x + y), ?_, ?_, ?_⟩
  · exact F_C2.comp (by fun_prop)
  · intro t x y
    have e1 : ∀ y : ℝ, deriv (fun r => F (r + y)) = fun s => deriv F (s + y) := by
      intro y; funext s; exact deriv_comp_add_const _ _ _
    have e2 : ∀ x : ℝ, deriv (fun r => F (x + r)) = fun s => deriv F (x + s) := by
      intro x; funext s; exact deriv_comp_const_add _ _ _
    simp only [deriv_const', e1, e2]
    rw [deriv_comp_add_const, deriv_comp_const_add]
    ring
  · intro h
    apply F_not_C3
    have : ContDiff ℝ ∞ F := by
      have := h.comp (show ContDiff ℝ ∞ (fun s : ℝ => ((0:ℝ), s, (0:ℝ))) by fun_prop)
      convert this using 1
      funext s; simp
    exact this.of_le (WithTop.coe_le_coe.mpr le_top)

