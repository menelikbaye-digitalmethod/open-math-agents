import OMAReductions.R_Erdos789_erdos_789_variants_sq_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos789_erdos_789_variants_sq_R2.H1 := by
  rintro ⟨C, N, hC, hb⟩
  have hC0 : (0:ℝ) ≤ C := Nat.cast_nonneg _
  have key : ∀ a b : ℕ, a ^ 2 ≤ C ^ 2 * b → (a : ℝ) ≤ C * Real.sqrt b := by
    intro a b h
    have h' : (a : ℝ) ^ 2 ≤ (C : ℝ) ^ 2 * b := by exact_mod_cast h
    have := Real.le_sqrt_of_sq_le h'
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC0] at this
  have key2 : ∀ a b : ℕ, b ≤ C ^ 2 * a ^ 2 → Real.sqrt b ≤ C * a := by
    intro a b h
    have h' : (b : ℝ) ≤ ((C : ℝ) * a) ^ 2 := by rw [mul_pow]; exact_mod_cast h
    calc Real.sqrt b ≤ Real.sqrt (((C : ℝ) * a) ^ 2) := Real.sqrt_le_sqrt h'
      _ = C * a := Real.sqrt_sq (by positivity)
  constructor
  · rw [isBigO_iff]
    refine ⟨C, ?_⟩
    rw [eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact key _ _ (hb n hn).1
  · rw [isBigO_iff]
    refine ⟨C, ?_⟩
    rw [eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact key2 _ _ (hb n hn).2
