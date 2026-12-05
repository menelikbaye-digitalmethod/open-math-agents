import OMAStatements.S_arxiv_1801_01878
import Mathlib

open PowerSeries

lemma OMA.P1801b.key (t : ℤ) :
    ∑ k ∈ Finset.range 4, Complex.I ^ (t * (k : ℤ)) = if (4 : ℤ) ∣ t then 4 else 0 := by
  have hI4 : Complex.I ^ (4 : ℤ) = 1 := by
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast, Complex.I_pow_four]
  have hred : ∀ k : ℕ, Complex.I ^ (t * (k : ℤ)) = Complex.I ^ ((t % 4) * (k : ℤ)) := by
    intro k
    have ht : t = t % 4 + 4 * (t / 4) := by rw [Int.emod_def]; ring
    conv_lhs => rw [ht]
    rw [add_mul, zpow_add₀ Complex.I_ne_zero, mul_assoc (4 : ℤ), zpow_mul Complex.I 4, hI4, one_zpow,
      mul_one]
  simp_rw [hred]
  have h0 : 0 ≤ t % 4 := Int.emod_nonneg t (by norm_num)
  have h4 : t % 4 < 4 := Int.emod_lt_of_pos t (by norm_num)
  simp only [Int.dvd_iff_emod_eq_zero]
  interval_cases (t % 4)
  all_goals
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  all_goals
    have h6 : Complex.I ^ 6 = -1 := by
      rw [show 6 = 4 + 2 by rfl, pow_add, Complex.I_pow_four, Complex.I_sq, one_mul]
    have h9 : Complex.I ^ 9 = Complex.I := by
      rw [show 9 = 4 + 4 + 1 by rfl, pow_add, pow_add, Complex.I_pow_four, pow_one]
      ring
    simp only [h6, h9]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_01878.main := by
  intro R _ _ ψ α
  ext n
  rw [coeff_mk, map_sum]
  simp only [coeff_C_mul, coeff_rescale]
  have hterm : ∀ k : ℕ, algebraMap ℂ R (Complex.I ^ (-α * (k : ℤ)) / 4) *
      (algebraMap ℂ R (Complex.I ^ k)) ^ n =
      algebraMap ℂ R (Complex.I ^ (((n : ℤ) - α) * (k : ℤ)) / 4) := by
    intro k
    rw [← map_pow, ← map_mul]
    congr 1
    rw [← pow_mul, ← zpow_natCast, div_mul_eq_mul_div, ← zpow_add₀ Complex.I_ne_zero]
    congr 2
    push_cast
    ring
  simp_rw [← mul_assoc, hterm, ← Finset.sum_mul, ← map_sum, ← Finset.sum_div, OMA.P1801b.key]
  have hiff : (n : ℤ) ≡ α [ZMOD 4] ↔ (4 : ℤ) ∣ ((n : ℤ) - α) := by
    rw [Int.modEq_iff_dvd, ← dvd_neg, neg_sub]
  by_cases h : (4 : ℤ) ∣ ((n : ℤ) - α)
  · rw [if_pos h, if_pos (hiff.2 h)]
    norm_num
  · rw [if_neg h, if_neg (fun h' => h (hiff.1 h'))]
    simp
