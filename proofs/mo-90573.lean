import OMAStatements.S_mo_90573
import Mathlib
open OMA.S_mo_90573
private theorem gap (i : ℤ) : (1/2 : ℝ) ≤ |(1/2:ℝ)-i| := by
  rcases le_or_gt i 0 with h|h
  · have h' : (i:ℝ) ≤ 0 := by exact_mod_cast h
    exact le_trans (by linarith) (le_abs_self _)
  · have h' : (1:ℝ) ≤ i := by exact_mod_cast (show (1:ℤ) ≤ i by omega)
    exact le_trans (by linarith) (neg_le_abs _)
private theorem miss (R : ℝ) (h : 0 < R) (k : R < 1/2) (p : P) (hp : p.1 = 1/2 ∨ p.2 = 1/2) : ¬ approached (fun _ => R) p := by
  intro H
  obtain ⟨t, -, q, ⟨i,j,hq⟩, hx, hy⟩ := H (1/2-R) (by linarith)
  change (q.1-i)^2+(q.2-j)^2 ≤ R^2 at hq
  rcases hp with hp|hp
  · rw [hp] at hx
    have hb : |q.1-i| ≤ R := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (q.2-j)]
    have hh := abs_sub_le (1/2:ℝ) q.1 (i:ℝ)
    rw [abs_sub_comm (1/2:ℝ) q.1] at hh
    linarith [gap i]
  · rw [hp] at hy
    have hb : |q.2-j| ≤ R := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (q.1-i)]
    have hh := abs_sub_le (1/2:ℝ) q.2 (j:ℝ)
    rw [abs_sub_comm (1/2:ℝ) q.2] at hh
    linarith [gap j]
theorem OMA.solution : type_of% @OMA.S_mo_90573.main := by
  let R := Real.sqrt (1/(2*Real.pi))
  have h : 0 < R := Real.sqrt_pos.2 (by positivity)
  have he : R^2 = 1/(2*Real.pi) := Real.sq_sqrt (by positivity)
  have ha : Real.pi*R^2 = 1/2 := by rw [he]; field_simp <;> ring
  have hk : R < 1/2 := by nlinarith [Real.pi_gt_three, mul_pos (sub_pos.mpr Real.pi_gt_three) (sq_pos_of_pos h)]
  refine ⟨fun _ => R, fun _ => ⟨h,hk,ha⟩, ?_, ?_⟩
  · intro t s
    simp only [one_div, inv_mul_cancel₀ h.ne', intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    have eq : 2*Real.pi/(2*Real.pi*R)-R⁻¹ = 0 := by field_simp <;> ring
    rw [eq, zero_smul]
    exact hasDerivAt_const _ _
  · rintro ⟨a,b,v,w,hv,H⟩
    rcases hv with hv|hw
    · apply miss R h hk _ (Or.inl (show a+((1/2-a)/v)*v = 1/2 by field_simp <;> ring)) (H _)
    · apply miss R h hk _ (Or.inr (show b+((1/2-b)/w)*w = 1/2 by field_simp <;> ring)) (H _)
