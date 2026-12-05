import OMAReductions.R_Green31_green_31_variants_zmod_p_R1
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Green31_green_31_variants_zmod_p_R1.H1 := by
  intro h2
  obtain ⟨S, hS, hk⟩ := h2
  refine ⟨S, fun n => if n.Prime then ((S n).card : ℝ) / Real.sqrt n - 1 else 0, ?_, hS, ?_⟩
  · rw [Asymptotics.isLittleO_one_iff, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk'⟩ := exists_nat_one_div_lt hε
    obtain ⟨P, hP⟩ := hk (k + 1) (Nat.succ_pos k)
    refine ⟨P, fun n hn => ?_⟩
    simp only [Real.dist_eq, sub_zero]
    split_ifs with hp
    · have hb := hP n hp hn
      have hq0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hp.pos
      have hbR : ((k : ℝ) + 1) * |((S n).card : ℝ) ^ 2 - (n : ℝ)| ≤ (n : ℝ) := by
        have := (Int.cast_le (R := ℝ)).mpr hb
        push_cast at this
        exact this
      set c : ℝ := ((S n).card : ℝ) with hc
      set qr : ℝ := (n : ℝ) with hqr
      set x : ℝ := c / Real.sqrt qr with hx
      have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
      have hx2 : x ^ 2 = c ^ 2 / qr := by rw [hx, div_pow, Real.sq_sqrt hq0.le]
      have hprod : (x - 1) * (x + 1) = (c ^ 2 - qr) / qr := by
        rw [show (x - 1) * (x + 1) = x ^ 2 - 1 by ring, hx2, sub_div, div_self hq0.ne']
      have key : |x - 1| * (x + 1) = |c ^ 2 - qr| / qr := by
        have hxs : 0 ≤ x + 1 := by linarith
        rw [← abs_of_nonneg hxs, ← abs_mul, hprod, abs_div, abs_of_pos hq0]
      have hbound : |c ^ 2 - qr| / qr ≤ 1 / ((k : ℝ) + 1) := by
        rw [div_le_div_iff₀ hq0 (by positivity)]
        linarith
      have habs : 0 ≤ |x - 1| := abs_nonneg _
      have h1 : |x - 1| ≤ |x - 1| * (x + 1) := by
        have : 1 ≤ x + 1 := by linarith
        nlinarith
      calc |x - 1| ≤ |x - 1| * (x + 1) := h1
        _ = |c ^ 2 - qr| / qr := key
        _ ≤ 1 / ((k : ℝ) + 1) := hbound
        _ < ε := hk'
    · simpa using hε
  · intro p hp
    have hsq : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)
    simp only [if_pos hp]
    rw [show (1 : ℝ) + (((S p).card : ℝ) / Real.sqrt p - 1) = ((S p).card : ℝ) / Real.sqrt p by ring,
      div_mul_cancel₀ _ hsq.ne']
