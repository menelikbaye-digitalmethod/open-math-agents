import OMAStatements.S_mo_292048
import Mathlib

open intervalIntegral Set

namespace OMA.MO292048

/-- A continuous nonnegative function with zero integral over `[c, c + T]` vanishes inside. -/
lemma zero_of_integral (f : ℝ → ℝ) (hf : Continuous f) (hnn : ∀ t, 0 ≤ f t) (c T : ℝ)
    (hT : 0 < T) (hint : ∫ t in c..c + T, f t = 0) : ∀ t ∈ Ioo c (c + T), f t = 0 := by
  intro t ht
  by_contra hne
  have hU : IsOpen (Function.support f ∩ Ioo c (c + T)) :=
    (isOpen_ne_fun hf continuous_const).inter isOpen_Ioo
  have hpos : 0 < MeasureTheory.volume (Function.support f ∩ Ioo c (c + T)) :=
    hU.measure_pos _ ⟨t, hne, ht⟩
  have hpos' : 0 < MeasureTheory.volume (Function.support f ∩ Ioc c (c + T)) :=
    lt_of_lt_of_le hpos (MeasureTheory.measure_mono
      (inter_subset_inter_right _ Ioo_subset_Ioc_self))
  have := (intervalIntegral.integral_pos_iff_support_of_nonneg_ae'
    (Filter.Eventually.of_forall hnn) (hf.intervalIntegrable c (c + T))).2
    ⟨by linarith, hpos'⟩
  linarith

theorem main : ∀ a ε : ℝ, a ≠ 0 → ε ≠ 0 →
    ∀ (x y : ℝ → ℝ) (T : ℝ), 0 < T →
      (∀ t, HasDerivAt x (y t - x t ^ 2) t) →
      (∀ t, HasDerivAt y (ε * (a - x t)) t) →
      (∀ t, x (t + T) = x t ∧ y (t + T) = y t) →
      ∀ t, x t = a ∧ y t = a ^ 2 := by
  intro a ε ha hε x y T hT hx hy hper
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t => (hx t).continuousAt
  have hyc : Continuous y := continuous_iff_continuousAt.2 fun t => (hy t).continuousAt
  set k : ℝ := -2 / ε with hk
  have hkε : k * ε = -2 := by rw [hk]; field_simp
  set G : ℝ → ℝ := fun t => Real.exp (k * y t) with hG
  have hGc : Continuous G := by fun_prop
  have hGpos : ∀ t, 0 < G t := fun t => Real.exp_pos _
  -- derivatives
  have dG : ∀ t, HasDerivAt G (-2 * (a - x t) * G t) t := by
    intro t
    have h := ((hy t).const_mul k).exp
    convert h using 1
    simp only [hG]
    linear_combination (-(Real.exp (k * y t)) * (a - x t)) * hkε
  set F : ℝ → ℝ := fun t => G t * (x t ^ 2 - y t - ε / 2) with hF
  have dF : ∀ t, HasDerivAt F (2 * a * (G t * (y t - x t ^ 2))) t := by
    intro t
    have h := (dG t).mul ((((hx t).pow 2).sub (hy t)).sub_const (ε / 2))
    show HasDerivAt (fun t => G t * (x t ^ 2 - y t - ε / 2)) _ t
    exact h.congr_deriv (by simp only [Pi.sub_apply, Pi.pow_apply]; first | ring | (norm_num; ring))
  set H : ℝ → ℝ := fun t => G t * x t with hH
  have dH : ∀ t, HasDerivAt H (G t * (y t - x t ^ 2) - 2 * x t * (a - x t) * G t) t := by
    intro t
    have h := (dG t).mul (hx t)
    show HasDerivAt (fun t => G t * x t) _ t
    exact h.congr_deriv (by ring)
  -- periodicity of the primitives
  have pG : ∀ t, G (t + T) = G t := fun t => by simp only [hG, (hper t).2]
  have pF : ∀ t, F (t + T) = F t := fun t => by simp only [hF, pG, (hper t).1, (hper t).2]
  have pH : ∀ t, H (t + T) = H t := fun t => by simp only [hH, pG, (hper t).1]
  -- integrals over one period vanish
  have I1 : ∀ c, ∫ t in c..c + T, 2 * a * (G t * (y t - x t ^ 2)) = 0 := by
    intro c
    rw [integral_eq_sub_of_hasDerivAt (fun t _ => dF t) (by
      apply Continuous.intervalIntegrable; fun_prop), pF, sub_self]
  have I2 : ∀ c, ∫ t in c..c + T, -2 * (a - x t) * G t = 0 := by
    intro c
    rw [integral_eq_sub_of_hasDerivAt (fun t _ => dG t) (by
      apply Continuous.intervalIntegrable; fun_prop), pG, sub_self]
  have I3 : ∀ c, ∫ t in c..c + T, (G t * (y t - x t ^ 2) - 2 * x t * (a - x t) * G t) = 0 := by
    intro c
    rw [integral_eq_sub_of_hasDerivAt (fun t _ => dH t) (by
      apply Continuous.intervalIntegrable; fun_prop), pH, sub_self]
  have hsq : ∀ c, ∫ t in c..c + T, (a - x t) ^ 2 * G t = 0 := by
    intro c
    have e : ∀ t, (a - x t) ^ 2 * G t =
        (-a / 2) * (-2 * (a - x t) * G t)
          + (1 / 2) * (G t * (y t - x t ^ 2) - 2 * x t * (a - x t) * G t)
          - (1 / (4 * a)) * (2 * a * (G t * (y t - x t ^ 2))) := by
      intro t
      field_simp
      ring
    simp_rw [e]
    rw [integral_sub, integral_add, integral_const_mul, integral_const_mul, integral_const_mul,
      I1, I2, I3]
    · ring
    all_goals
      first
      | (apply Continuous.intervalIntegrable; fun_prop)
      | (apply Continuous.intervalIntegrable
         exact (continuous_const.mul (by fun_prop)).add (continuous_const.mul (by fun_prop)))
  have hxa : ∀ t, x t = a := by
    intro t
    have h0 := zero_of_integral (fun t => (a - x t) ^ 2 * G t) (by fun_prop)
      (fun t => mul_nonneg (sq_nonneg _) (hGpos t).le) (t - T / 2) T hT (hsq _) t
      ⟨by linarith, by linarith⟩
    have hG0 := hGpos t
    have : (a - x t) ^ 2 = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact h
      · exact absurd h hG0.ne'
    have : a - x t = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 this
    linarith
  have hxconst : x = fun _ => a := funext hxa
  intro t
  refine ⟨hxa t, ?_⟩
  have h1 := hx t
  rw [hxconst] at h1
  have h2 := (hasDerivAt_const t a).unique h1
  simp only at h2
  nlinarith [h2]

end OMA.MO292048

theorem OMA.solution : type_of% @OMA.S_mo_292048.main := OMA.MO292048.main
