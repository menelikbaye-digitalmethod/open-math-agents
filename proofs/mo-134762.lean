import OMAStatements.S_mo_134762
import Mathlib

open OMA.S_mo_134762

/-! Proof: the rational parametrization `x = (s² - 1)/(s² + 1)`, `y = 2s/(s² + 1)` covers the unit
circle minus `(1, 0)`, and `(s² + 1)^n · productAt u v x y` is the product in `polynomialTest`. -/

private theorem key {n : ℕ} (u v : Fin n → ℝ) (s : ℝ) :
    (s ^ 2 + 1) ^ n * productAt u v ((s ^ 2 - 1) / (s ^ 2 + 1)) (2 * s / (s ^ 2 + 1)) =
      ∏ i, ((1 - u i) * s ^ 2 - 2 * v i * s + (1 + u i)) := by
  have hpos : s ^ 2 + 1 ≠ 0 := by positivity
  have hc : (s ^ 2 + 1) ^ n = ∏ _i : Fin n, (s ^ 2 + 1) := by simp
  rw [productAt, hc, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_134762.main := by
  intro n _ u v _ _
  constructor
  · intro h s
    have hpos : (0 : ℝ) < (s ^ 2 + 1) ^ n := by positivity
    have hs : (0 : ℝ) < s ^ 2 + 1 := by positivity
    have hc : ((s ^ 2 - 1) / (s ^ 2 + 1)) ^ 2 + (2 * s / (s ^ 2 + 1)) ^ 2 = 1 := by
      field_simp; ring
    have hx : (s ^ 2 - 1) / (s ^ 2 + 1) ≠ 1 := by
      rw [Ne, div_eq_one_iff_eq hs.ne']
      intro h'; linarith
    have := h _ _ hc (Or.inl hx)
    unfold polynomialTest
    rw [← key]
    exact mul_lt_mul_of_pos_left this hpos
  · intro h x y hc hne
    have hx : x ≠ 1 := by
      rintro rfl
      rcases hne with h1 | h1
      · exact h1 rfl
      · exact h1 (by nlinarith)
    have h1x : 1 - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
    set s := y / (1 - x) with hsdef
    have hs : (0 : ℝ) < s ^ 2 + 1 := by positivity
    have hs2 : s ^ 2 + 1 = 2 / (1 - x) := by
      rw [hsdef]; field_simp; nlinarith
    have ex : x = (s ^ 2 - 1) / (s ^ 2 + 1) := by
      rw [eq_div_iff hs.ne', hs2]; field_simp; rw [hsdef]; field_simp; nlinarith
    have ey : y = 2 * s / (s ^ 2 + 1) := by
      rw [hs2, hsdef]; field_simp
    have hpos : (0 : ℝ) < (s ^ 2 + 1) ^ n := by positivity
    have := h s
    unfold polynomialTest at this
    rw [← key] at this
    rw [ex, ey]
    exact lt_of_mul_lt_mul_left this hpos.le
