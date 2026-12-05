import OMAStatements.S_mo_91039
import Mathlib

/-!
# MO 91039: `∑_{i ≤ t} binom(n, i) ≤ 2^(n H(t/n))` for `2t ≤ n`

Write `λ = t/n ≤ 1/2`. For `i ≤ t`, `λ^t (1-λ)^(n-t) ≤ λ^i (1-λ)^(n-i)` because `λ ≤ 1 - λ`. So

  `(∑_{i ≤ t} binom(n,i)) λ^t (1-λ)^(n-t) ≤ ∑_{i ≤ n} binom(n,i) λ^i (1-λ)^(n-i) = 1`.

On the other side, `2^(n H(λ)/log 2) = exp(n H(λ)) = λ^(-t) (1-λ)^(-(n-t))`, because `nλ = t` and
`n(1 - λ) = n - t`. (For `t = 0` both sides are `1`.)
-/

namespace OMA.P91039

theorem main' : ∀ n t : ℕ, 2 * t ≤ n →
    (∑ i ∈ Finset.range (t + 1), (n.choose i : ℝ)) ≤
      (2 : ℝ) ^ ((n : ℝ) * (Real.binEntropy ((t : ℝ) / n) / Real.log 2)) := by
  intro n t hnt
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hR : (2 : ℝ) ^ ((n : ℝ) * (Real.binEntropy ((t : ℝ) / n) / Real.log 2)) =
      Real.exp (n * Real.binEntropy ((t : ℝ) / n)) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
    field_simp
  rw [hR]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set l : ℝ := (t : ℝ) / n with hl
  have hl0 : 0 < l := div_pos (by exact_mod_cast ht) hn
  have hlh : l ≤ 1 - l := by
    have h2t : (2 * t : ℝ) ≤ n := by exact_mod_cast hnt
    have h2l : 2 * l ≤ 1 := by rw [hl, ← mul_div_assoc, div_le_one hn]; exact h2t
    linarith
  have hl1 : 0 < 1 - l := by linarith
  have hterm : ∀ i ∈ Finset.range (t + 1), (n.choose i : ℝ) * (l ^ t * (1 - l) ^ (n - t)) ≤
      l ^ i * (1 - l) ^ (n - i) * (n.choose i : ℝ) := by
    intro i hi
    have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 : l ^ t * (1 - l) ^ (n - t) ≤ l ^ i * (1 - l) ^ (n - i) := by
      have e1 : l ^ t = l ^ i * l ^ (t - i) := by rw [← pow_add]; congr 1; omega
      have e2 : (1 - l) ^ (n - i) = (1 - l) ^ (t - i) * (1 - l) ^ (n - t) := by
        rw [← pow_add]; congr 1; omega
      rw [e1, e2, ← mul_assoc]
      have hle : l ^ (t - i) ≤ (1 - l) ^ (t - i) := pow_le_pow_left₀ hl0.le hlh _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (pow_nonneg hl0.le _))
        (pow_nonneg hl1.le _)
    have hc : (0 : ℝ) ≤ n.choose i := Nat.cast_nonneg _
    nlinarith
  have hsum : (∑ i ∈ Finset.range (t + 1), (n.choose i : ℝ)) * (l ^ t * (1 - l) ^ (n - t)) ≤ 1 := by
    rw [Finset.sum_mul]
    calc _ ≤ ∑ i ∈ Finset.range (t + 1), l ^ i * (1 - l) ^ (n - i) * (n.choose i : ℝ) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ i ∈ Finset.range (n + 1), l ^ i * (1 - l) ^ (n - i) * (n.choose i : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          simp only [Finset.mem_range] at hi ⊢
          omega
        · intro i _ _
          exact mul_nonneg (mul_nonneg (pow_nonneg hl0.le _) (pow_nonneg hl1.le _))
            (Nat.cast_nonneg _)
      _ = (l + (1 - l)) ^ n := (add_pow l (1 - l) n).symm
      _ = 1 := by rw [add_sub_cancel, one_pow]
  have hpos : 0 < l ^ t * (1 - l) ^ (n - t) := mul_pos (pow_pos hl0 _) (pow_pos hl1 _)
  have hexp : Real.exp (n * Real.binEntropy l) = (l ^ t * (1 - l) ^ (n - t))⁻¹ := by
    have h1 : (n : ℝ) * l = t := by rw [hl]; field_simp
    have h2 : (n : ℝ) * (1 - l) = ((n - t : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), mul_sub, mul_one, h1]
    have h3 : (n : ℝ) * Real.binEntropy l =
        (t : ℝ) * Real.log l⁻¹ + ((n - t : ℕ) : ℝ) * Real.log (1 - l)⁻¹ := by
      unfold Real.binEntropy
      rw [← h1, ← h2]
      ring
    rw [h3, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (inv_pos.2 hl0),
      Real.exp_log (inv_pos.2 hl1), mul_inv, inv_pow, inv_pow]
  rw [hexp, ← one_div, le_div_iff₀ hpos]
  exact hsum

end OMA.P91039

theorem OMA.solution : type_of% @OMA.S_mo_91039.main := OMA.P91039.main'
