import OMAStatements.S_mo_436138
import Mathlib

open OMA.S_mo_436138 

theorem OMA.solution : type_of% @OMA.S_mo_436138.main := by
  rintro ⟨a, b⟩ hz w
  have hp0 : ∀ x y, 0 ≤ p x y := by intro x y; unfold p; positivity
  have h1 : IsLocalMin (fun t : ℝ => p t b) a := by
    have hc : ContinuousAt (fun t : ℝ => ((t, b) : ℝ × ℝ)) a := by fun_prop
    exact hz.comp_continuous (g := fun t : ℝ => ((t, b) : ℝ × ℝ)) (b := a) hc
  have h2 : IsLocalMin (fun t : ℝ => p a t) b := by
    have hc : ContinuousAt (fun t : ℝ => ((a, t) : ℝ × ℝ)) b := by fun_prop
    exact hz.comp_continuous (g := fun t : ℝ => ((a, t) : ℝ × ℝ)) (b := b) hc
  have d1 : deriv (fun t : ℝ => p t b) a = 4 * a ^ 3 + 2 * (4 * b ^ 2 - 2) * a := by
    have h := ((hasDerivAt_pow 4 a).add ((hasDerivAt_pow 2 a).const_mul (4 * b ^ 2 - 2))).add_const (1 + b ^ 4)
    rw [(h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp only [p, Pi.add_apply]; ring)).deriv]
    push_cast; ring
  have d2 : deriv (fun t : ℝ => p a t) b = 4 * b ^ 3 + 2 * (4 * a ^ 2) * b := by
    have h := ((hasDerivAt_pow 4 b).add ((hasDerivAt_pow 2 b).const_mul (4 * a ^ 2))).add_const ((a ^ 2 - 1) ^ 2)
    rw [(h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp only [p, Pi.add_apply]; ring)).deriv]
    push_cast; ring
  have e1 := h1.deriv_eq_zero; rw [d1] at e1
  have e2 := h2.deriv_eq_zero; rw [d2] at e2
  simp only [Prod.fst, Prod.snd] at *
  have hb : b = 0 := by
    have : b * (2 * a ^ 2 + b ^ 2) = 0 := by linear_combination (1 / 4 : ℝ) * e2
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · nlinarith [sq_nonneg a, sq_nonneg b]
  subst hb
  have ha : a * (a ^ 2 - 1) = 0 := by linear_combination (1 / 4 : ℝ) * e1
  rcases mul_eq_zero.mp ha with h | h
  · subst h
    exfalso
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp h1
    set t : ℝ := min (ε / 2) (1 / 2) with ht
    have ht0 : 0 < t := by positivity
    have ht1 : t ≤ 1 / 2 := min_le_right _ _
    have htε : t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have := hball (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htε)
    simp only [p] at this
    norm_num at this
    have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith
    rw [abs_of_neg (by nlinarith)] at this
    nlinarith [mul_pos ht0 ht0, ht2]
  · have : p a 0 = 0 := by simp only [p]; nlinarith [h]
    rw [this]
    exact hp0 _ _
