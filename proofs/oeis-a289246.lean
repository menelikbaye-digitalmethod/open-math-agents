import OMAStatements.S_oeis_a289246

namespace OMA.S_oeis_a289246

open Finset PowerSeries

theorem gb : (3 : ℝ) / 2 < golden ∧ golden < 5 / 3 := by
  have := (Real.lt_sqrt (by norm_num)).mpr (show (2:ℝ) ^ 2 < 5 by norm_num)
  have := (Real.sqrt_lt' (by norm_num)).mpr (show (5:ℝ) < (7 / 3) ^ 2 by norm_num)
  unfold golden
  constructor <;> linarith

theorem wf (k : ℕ) : weight k = 2 * ⌊((k : ℝ) + 1) * golden⌋ - ((k : ℤ) + 1) := by
  have : golden⁻¹ = golden - 1 := by
    apply inv_eq_of_mul_eq_one_right
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    unfold golden
    nlinarith
  rw [weight, this, show ((k : ℝ) + 1) * (golden - 1) =
    ((k : ℝ) + 1) * golden + ((-((k : ℤ) + 1) : ℤ) : ℝ) by push_cast; ring, Int.floor_add_intCast]
  ring

theorem w0 : weight 0 = 1 ∧ weight 1 = 4 ∧ weight 2 = 5 := by
  obtain ⟨hl, hu⟩ := gb
  have h0 : ⌊golden⌋ = 1 := Int.floor_eq_iff.mpr (by constructor <;> norm_num <;> linarith)
  have h1 : ⌊2 * golden⌋ = 3 := Int.floor_eq_iff.mpr (by constructor <;> norm_num <;> linarith)
  have h2 : ⌊3 * golden⌋ = 4 := Int.floor_eq_iff.mpr (by constructor <;> norm_num <;> linarith)
  simp [wf, h0]
  norm_num [h1, h2]

theorem wd (k : ℕ) : 1 ≤ weight (k + 1) - weight k ∧ weight (k + 1) - weight k ≤ 3 := by
  set t : ℝ := ((k : ℝ) + 1) * golden with ht
  obtain ⟨hl, hu⟩ := gb
  have h1 : ⌊t + 1⌋ ≤ ⌊t + golden⌋ := Int.floor_mono (by linarith)
  have h2 : ⌊t + golden⌋ ≤ ⌊t + 2⌋ := Int.floor_mono (by linarith)
  rw [show t + 1 = t + ((1 : ℤ) : ℝ) by simp, Int.floor_add_intCast] at h1
  rw [show t + 2 = t + ((2 : ℤ) : ℝ) by simp, Int.floor_add_intCast] at h2
  rw [wf, wf, ← ht, show (((k + 1 : ℕ) : ℝ) + 1) * golden = t + golden by push_cast; ring]
  push_cast
  omega

noncomputable def P : ℤ⟦X⟧ := 1 + X ^ 1 * C 2 + X ^ 2

noncomputable def b (n : ℕ) : ℤ := coeff n (denominator * P)

theorem cP (n : ℕ) : coeff n P = (if n = 0 then 1 else 0) +
    (if n = 1 then 1 else 0) * 2 + (if n = 2 then 1 else 0) := by
  simp only [P, map_add, coeff_one, coeff_mul_C, coeff_X_pow]

theorem bf (n : ℕ) : b n = (-1 : ℤ) ^ n * weight n +
    (if 1 ≤ n then (-1 : ℤ) ^ (n - 1) * weight (n - 1) else 0) * 2 +
    (if 2 ≤ n then (-1 : ℤ) ^ (n - 2) * weight (n - 2) else 0) := by
  simp only [b, P, mul_add, mul_one, ← mul_assoc, map_add, coeff_mul_C,
    coeff_mul_X_pow', denominator, coeff_mk]

theorem b0 : b 0 = 1 ∧ b 1 = -2 ∧ b 2 = -2 := by
  obtain ⟨h0, h1, h2⟩ := w0
  norm_num [bf, h0, h1, h2]

theorem ble (k : ℕ) : b (k + 2) ≤ 2 := by
  have h1 := wd k
  have h2 : 1 ≤ weight (k + 2) - weight (k + 1) ∧ weight (k + 2) - weight (k + 1) ≤ 3 := wd (k + 1)
  rw [bf, if_pos (by omega), if_pos (by omega), show k + 2 - 1 = k + 1 by omega,
    show k + 2 - 2 = k by omega, pow_succ, pow_succ]
  rcases neg_one_pow_eq_or ℤ k with h | h <;> rw [h] <;> omega

theorem ce (n : ℕ) : (∑ j ∈ range (n + 1), a j * b (n - j)) = coeff n P := by
  have hp : generating * (denominator * P) = P := by
    rw [← mul_assoc, generating, invOfUnit_mul _ _ (by norm_num [denominator, w0.1]), one_mul]
  have := congrArg (coeff n) hp
  rwa [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at this

theorem g (n : ℕ) : 0 < a n ∧ (∑ j ∈ range n, a j) ≤ a n ∧ ∀ m, n = m + 1 → 2 * a m ≤ a n := by
  obtain ⟨c0, c1, c2⟩ := b0
  have h0 := ce 0
  have h1 := ce 1
  have h2 := ce 2
  norm_num [Finset.sum_range_succ, cP, c0, c1, c2] at h0 h1 h2
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain _ | _ | _ | k := n
    · simp; omega
    · simp; omega
    · simp [Finset.sum_range_succ]; omega
    · rw [show k + 1 + 1 + 1 = k + 3 from rfl]
      have hs := ce (k + 3)
      rw [sum_range_succ, sum_range_succ, sum_range_succ] at hs
      simp only [show k + 3 - (k + 3) = 0 by omega, show k + 3 - (k + 2) = 1 by omega,
        show k + 3 - (k + 1) = 2 by omega, c0, c1, c2, cP, if_neg (show k + 3 ≠ 0 by omega),
        if_neg (show k + 3 ≠ 1 by omega), if_neg (show k + 3 ≠ 2 by omega)] at hs
      have hb : (∑ j ∈ range (k + 1), a j * b (k + 3 - j)) ≤ (∑ j ∈ range (k + 1), a j) * 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (ih j ?_).1.le
        · rw [show k + 3 - j = k + 1 - j + 2 by have := Finset.mem_range.mp hj; omega]
          exact ble _
        · have := Finset.mem_range.mp hj; omega
      have hc := (ih (k + 1) (by omega)).2.1
      have hd := (ih (k + 2) (by omega)).2.1
      have := (ih (k + 2) (by omega)).1
      have : 2 * a (k + 2) ≤ a (k + 3) := by linarith
      refine ⟨by omega, by rw [sum_range_succ]; linarith, fun m hm => ?_⟩
      rwa [show m = k + 2 by omega]

end OMA.S_oeis_a289246

open OMA.S_oeis_a289246 in
theorem OMA.solution : type_of% @OMA.S_oeis_a289246.main :=
  strictMono_nat_of_lt_succ fun n => by have := (g n).1; have := (g (n + 1)).2.2 n rfl; omega
