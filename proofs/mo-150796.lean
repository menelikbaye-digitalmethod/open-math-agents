import OMAStatements.S_mo_150796

/-!
# Poisson tail inequality

Original Lean proof by @Solfanbtc. Sum the Poisson recurrence on each
side of the cutoff to bound the tail opposite the mean.
-/

open OMA.S_mo_150796 Finset

theorem OMA.solution : type_of% @OMA.S_mo_150796.main := by
  intro m x hm
  let A (j : ℕ) := ∑ i ∈ range j, p m i
  let B := ∑' i : ℕ, p m (i+x+1)
  have nn (i : ℕ) : 0 ≤ p m i := by unfold p; positivity
  have shift (i : ℕ) : ((i+1 : ℕ) : ℝ) * p m (i+1) = m * p m i := by
    simp only [p, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have h : (i.factorial : ℝ) ≠ 0 := by positivity
    have h' : (i : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have summ : Summable (p m) := (Real.summable_pow_div_factorial m).mul_right _
  have tail (j : ℕ) : Summable (fun i : ℕ => p m (i+j)) := (summable_nat_add_iff j).2 summ
  have weightedPrefix (j : ℕ) :
      (∑ i ∈ range j, ((i+1 : ℕ) : ℝ) * p m (i+1)) = m * A j := by
    simp only [A, mul_sum, shift]
  have hA (j : ℕ) : 0 ≤ A j := sum_nonneg fun i _ => nn i
  have hB : 0 ≤ B := tsum_nonneg fun i => nn (i+x+1)
  have weighted : Summable (fun i : ℕ => ((min (i+1) x : ℕ) : ℝ) * p m (i+1)) :=
    ((tail 1).mul_left (x : ℝ)).of_nonneg_of_le
      (fun i => mul_nonneg (by positivity) (nn _))
      (fun i => mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.min_le_right (i+1) x) (nn _))
  have moment : (∑' i : ℕ, ((min (i+1) x : ℕ) : ℝ) * p m (i+1)) = m * A x + (x:ℝ) * B := by
    rw [← weighted.sum_add_tsum_nat_add x]
    congr 1
    · rw [← weightedPrefix]
      exact sum_congr rfl (fun i hi => by rw [Nat.min_eq_left (Nat.succ_le_of_lt (mem_range.mp hi))])
    · change _ = (x : ℝ) * (∑' i : ℕ, p m (i+x+1))
      rw [← tsum_mul_left]
      exact tsum_congr fun i => by rw [Nat.min_eq_right (by omega)]
  have upper (h : m ≤ (x : ℝ)) : B ≤ m * p m x := by
    have term (i : ℕ) : ((x : ℝ)+1) * p m (i+x+1) ≤ m * p m (i+x) := by
      rw [← shift (i+x)]
      exact mul_le_mul_of_nonneg_right (by push_cast; linarith [show 0 ≤ (i : ℝ) by positivity]) (nn _)
    have hs := ((tail (x+1)).mul_left ((x : ℝ)+1)).tsum_le_tsum term ((tail x).mul_left m)
    simp only [tsum_mul_left] at hs
    have split : (∑' i : ℕ, p m (i+x)) = p m x + B := by
      calc
        _ = p m x + ∑' i : ℕ, p m (i+1+x) := by
          simpa only [zero_add] using (tail x).tsum_eq_zero_add
        _ = _ := congrArg (p m x + ·) (tsum_congr fun i => congrArg (p m) (by omega))
    change ((x:ℝ)+1) * B ≤ _ at hs
    rw [split] at hs
    nlinarith only [hs, mul_nonneg (sub_nonneg.mpr h) hB]
  have lower (j : ℕ) (h : (j : ℝ) ≤ m) : A j ≤ (j : ℝ) * p m j := by
    cases j with
    | zero => simp [A]
    | succ j =>
      have small : (∑ i ∈ range j, p m (i+1)) ≤ A (j+1) := by
        simp only [A, sum_range_succ']
        linarith [nn 0]
      have bound : m * A j ≤ (j : ℝ) * A (j+1) := by
        rw [← weightedPrefix]
        calc
          _ ≤ ∑ i ∈ range j, (j : ℝ) * p m (i+1) :=
            sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
              (by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hi)) (nn _)
          _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left small (by positivity)
      have step : m * A (j+1) = m * A j + (j+1 : ℝ) * p m (j+1) := by
        simp only [A, sum_range_succ, mul_add]
        rw [← shift, Nat.cast_succ]
      push_cast at h ⊢
      nlinarith only [step, bound, mul_nonneg (sub_nonneg.mpr h) (hA (j+1))]
  change B * A x ≤ _
  rw [moment]
  rcases le_total m (x : ℝ) with h | h
  · nlinarith only [mul_le_mul_of_nonneg_right (upper h) (hA x),
      mul_nonneg (mul_nonneg (nn x) (Nat.cast_nonneg x)) hB]
  · nlinarith only [mul_le_mul_of_nonneg_left (lower x h) hB,
      mul_nonneg (mul_nonneg (nn x) hm.le) (hA x)]
