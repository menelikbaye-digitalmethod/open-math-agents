import OMAStatements.S_mo_181449
import Mathlib

theorem OMA.mo181449_id (d : ℕ) (f : Polynomial ℂ) (hf : f.natDegree ≤ d) :
    f.eval (-1) = ∑ k ∈ Finset.range (d + 1),
        ((d + 1).choose (k + 1) : ℂ) * (-1) ^ k * f.eval (k : ℂ) := by
  have h0 := congr_fun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (P := f) (n := d + 1)
    (by omega)) (-1)
  rw [fwdDiff_iter_eq_sum_shift, Finset.sum_range_succ'] at h0
  have hterm : ∀ k ∈ Finset.range (d + 1),
      ((-1 : ℤ) ^ (d + 1 - (k + 1)) * ((d + 1).choose (k + 1) : ℤ)) •
          f.eval (-1 + (k + 1) • (1 : ℂ)) =
        (-1 : ℂ) ^ d * (((d + 1).choose (k + 1) : ℂ) * (-1) ^ k * f.eval (k : ℂ)) := by
    intro k hk
    have hk' : k ≤ d := by simp at hk; omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk'
    rw [show k + j + 1 - (k + 1) = j by omega, zsmul_eq_mul, nsmul_eq_mul]
    have he : (-1 : ℂ) + ((k + 1 : ℕ) : ℂ) * 1 = (k : ℂ) := by push_cast; ring
    rw [he]
    have hsq : ((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k) = 1 := by rw [← mul_pow]; simp
    push_cast
    rw [pow_add]
    linear_combination (-(((k + j + 1).choose (k + 1) : ℂ)) * (-1) ^ j * f.eval (k : ℂ)) * hsq
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at h0
  simp only [Pi.zero_apply, zero_smul, add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    Nat.sub_zero, zsmul_eq_mul] at h0
  push_cast at h0
  have hs : ((-1 : ℂ) ^ d) * ((-1 : ℂ) ^ d) = 1 := by rw [← mul_pow]; simp
  rw [pow_succ] at h0
  linear_combination (-((-1 : ℂ) ^ d)) * h0 + (∑ k ∈ Finset.range (d + 1),
        ((d + 1).choose (k + 1) : ℂ) * (-1) ^ k * f.eval (k : ℂ) - f.eval (-1)) * hs

theorem OMA.solution : type_of% @OMA.S_mo_181449.main := by
  intro d f hf
  have hid := OMA.mo181449_id d f hf
  refine ⟨hid, fun M hM => ?_⟩
  rw [hid]
  have hc : ∑ k ∈ Finset.range (d + 1), ((d + 1).choose (k + 1) : ℝ) = 2 ^ (d + 1) - 1 := by
    have h := Nat.sum_range_choose (d + 1)
    rw [Finset.sum_range_succ'] at h
    have h2 : (∑ k ∈ Finset.range (d + 1), (d + 1).choose (k + 1)) + 1 = 2 ^ (d + 1) := by
      simpa using h
    have h' : ((∑ k ∈ Finset.range (d + 1), (d + 1).choose (k + 1) : ℕ) : ℝ) + 1 = 2 ^ (d + 1) := by
      exact_mod_cast h2
    push_cast at h'
    linarith
  calc ‖∑ k ∈ Finset.range (d + 1), ((d + 1).choose (k + 1) : ℂ) * (-1) ^ k * f.eval (k : ℂ)‖
      ≤ ∑ k ∈ Finset.range (d + 1), ‖((d + 1).choose (k + 1) : ℂ) * (-1) ^ k * f.eval (k : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (d + 1), ((d + 1).choose (k + 1) : ℝ) * M := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' : k ≤ d := by simp at hk; omega
        rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (hM k hk') (Nat.cast_nonneg _)
    _ = (2 ^ (d + 1) - 1) * M := by rw [← Finset.sum_mul, hc]
