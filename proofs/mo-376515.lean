import OMAStatements.S_mo_376515
import Mathlib
open OMA.S_mo_376515
private lemma splitPow (a s : ℝ) (ha : 0 < a) : a ^ (-(s+1)) = a ^ (-s) * a⁻¹ := by
  rw [show -(s+1) = -s + (-1) by ring, Real.rpow_add ha, Real.rpow_neg_one]
private lemma bound (s t p : ℝ) (ht : 0 ≤ t) (hp : p ≤ 0) (n : ℕ) : term s t p n ≤ ((n:ℝ)+1)^(-s) := by
  unfold term
  have h := Real.rpow_le_one_of_one_le_of_nonpos (x := (n:ℝ)+2) (by linarith [Nat.cast_nonneg (α := ℝ) n]) (neg_nonpos.mpr ht)
  have he : Real.exp (p * (((n:ℝ)+1)⁻¹ * ((n:ℝ)+2)⁻¹)) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hp (by positivity))
  calc
    _ ≤ ((n:ℝ)+1)^(-s) * ((n:ℝ)+2)^(-t) * 1 := mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ ((n:ℝ)+1)^(-s) * 1 := by rw [mul_one]; exact mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := mul_one _
theorem OMA.solution : type_of% @OMA.S_mo_376515.main := by
  intro s t p hs ht hp
  have hu : Summable (fun n : ℕ => ((n:ℝ)+1)^(-s)) := by
    simpa using (summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)^(-s)) 1).mpr (Real.summable_nat_rpow.mpr (by linarith))
  have h0 : Summable (term s t p) := hu.of_nonneg_of_le (fun n => by unfold term; positivity) (bound s t p ht.le hp.le)
  refine ⟨h0, hasDerivAt_tsum_of_isPreconnected (g := fun n y => term s t y n) (g' := fun n y => term (s+1) (t+1) y n) hu isOpen_Iio (convex_Iio (0 : ℝ) |>.isPreconnected) ?_ ?_ hp h0 hp⟩
  · intro n y hy
    unfold term
    rw [splitPow _ s (by positivity), splitPow _ t (by positivity)]
    convert (((hasDerivAt_id y).mul_const (((n:ℝ)+1)⁻¹ * ((n:ℝ)+2)⁻¹)).exp.const_mul (((n:ℝ)+1)^(-s) * ((n:ℝ)+2)^(-t))) using 1 <;> first | rfl | (simp only [id_eq, one_mul]; ring) | ring
  · intro n y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold term; positivity)]
    exact (bound _ _ _ (by linarith) (by change y < 0 at hy; linarith) n).trans (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith))
