import OMAStatements.S_arxiv_2307_03144
import Mathlib

namespace OMA.S_arxiv_2307_03144

open HurwitzZeta Complex

private lemma unitAddCircle_one_sub (a : ℝ) :
    ((1 - a : ℝ) : UnitAddCircle) = -(a : UnitAddCircle) := by
  have h1 : ((1 : ℝ) : UnitAddCircle) = 0 := by
    change QuotientAddGroup.mk (1 : ℝ) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    exact ⟨1, by norm_num⟩
  change QuotientAddGroup.mk (1 - a : ℝ) = -QuotientAddGroup.mk a
  rw [sub_eq_add_neg, QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg]
  change ((1 : ℝ) : UnitAddCircle) + -(a : UnitAddCircle) = -(a : UnitAddCircle)
  rw [h1, zero_add]

private lemma unitAddCircle_ne_zero_of_Ioo {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (a : UnitAddCircle) ≠ 0 := by
  intro h
  change QuotientAddGroup.mk a = 0 at h
  rw [QuotientAddGroup.eq_zero_iff] at h
  rcases h with ⟨k, hk⟩
  simp only [zsmul_eq_mul, mul_one] at hk
  have h0 : (0 : ℝ) < (k : ℝ) := by linarith
  have h1 : (k : ℝ) < 1 := by linarith
  have hk0 : 0 < k := by exact_mod_cast h0
  have hk1 : k < 1 := by exact_mod_cast h1
  omega

private lemma part1 (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (k : ℕ) :
    hurwitzZeta ((1 - a : ℝ) : UnitAddCircle) (-(k : ℂ)) =
      (-1) ^ (k + 1) * hurwitzZeta (a : UnitAddCircle) (-(k : ℂ)) := by
  rw [unitAddCircle_one_sub a]
  set x : UnitAddCircle := (a : UnitAddCircle)
  have hx0 : x ≠ 0 := unitAddCircle_ne_zero_of_Ioo ha0 ha1
  rcases Nat.even_or_odd k with ⟨n, hn⟩ | ⟨n, hn⟩
  · subst hn
    rcases n with _ | m
    · simp only [Nat.cast_zero, neg_zero, zero_add, pow_one, neg_one_mul]
      rw [hurwitzZeta, hurwitzZeta, hurwitzZetaEven_neg, hurwitzZetaOdd_neg]
      have hev : hurwitzZetaEven x 0 = 0 := by
        rw [hurwitzZetaEven_apply_zero]
        exact if_neg hx0
      rw [hev]
      ring
    · have harg : -(((m + 1) + (m + 1) : ℕ) : ℂ) = -2 * ((m : ℂ) + 1) := by
        push_cast; ring
      rw [harg, hurwitzZeta, hurwitzZeta, hurwitzZetaEven_neg, hurwitzZetaOdd_neg,
        hurwitzZetaEven_neg_two_mul_nat_add_one x m]
      have hpow : (-1 : ℂ) ^ ((m + 1) + (m + 1) + 1) = -1 := by
        rw [show (m + 1) + (m + 1) + 1 = 2 * (m + 1) + 1 by omega, pow_succ, pow_mul]
        norm_num
      rw [hpow]
      ring
  · subst hn
    have harg : -((2 * n + 1 : ℕ) : ℂ) = -2 * (n : ℂ) - 1 := by
      push_cast; ring
    rw [harg, hurwitzZeta, hurwitzZeta, hurwitzZetaEven_neg, hurwitzZetaOdd_neg,
      hurwitzZetaOdd_neg_two_mul_nat_sub_one x n]
    have hpow : (-1 : ℂ) ^ (2 * n + 1 + 1) = 1 := by
      rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, pow_mul]
      norm_num
    rw [hpow]
    ring

private lemma neg_zpow_factor (z : ℂ) (κ : ℤ) :
    (-z) ^ (-κ) = (-1 : ℂ) ^ κ * z ^ (-κ) := by
  have h1 : (-z) ^ (-κ) = (-1 : ℂ) ^ (-κ) * z ^ (-κ) := by
    rw [neg_eq_neg_one_mul, mul_zpow]
  rw [h1, zpow_neg, inv_eq_one_div]
  have h2 : (-1 : ℂ) ^ κ * (-1 : ℂ) ^ κ = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    have : κ + κ = 2 * κ := by ring
    rw [this, zpow_mul]
    norm_num
  have hinv : 1 / (-1 : ℂ) ^ κ = (-1 : ℂ) ^ κ := by
    rw [div_eq_iff (zpow_ne_zero κ (by norm_num : (-1 : ℂ) ≠ 0))]
    exact h2.symm
  rw [hinv]

private lemma part2 (a : ℂ) (_ : ∀ n : ℤ, a ≠ n) (κ : ℤ) (_ : 2 ≤ κ) :
    ∑' m : ℤ, ((m : ℂ) + a) ^ (-κ) = (-1) ^ κ * ∑' m : ℤ, ((m : ℂ) - a) ^ (-κ) := by
  rw [← (Equiv.neg ℤ).tsum_eq]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro m
  simp only [Equiv.neg_apply, Int.cast_neg]
  have hneg : (-(m : ℂ) + a) = -((m : ℂ) - a) := by ring
  rw [hneg, neg_zpow_factor]

private lemma part3 (a : ℂ) (_ : ∀ n : ℤ, a ≠ n) (κ : ℤ) (_ : 2 ≤ κ) :
    ∑' m : ℤ, ((m : ℂ) + a) ^ (-κ) * Real.log ‖(m : ℂ) + a‖ =
      (-1) ^ κ * ∑' m : ℤ, ((m : ℂ) - a) ^ (-κ) * Real.log ‖(m : ℂ) - a‖ := by
  rw [← (Equiv.neg ℤ).tsum_eq]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro m
  simp only [Equiv.neg_apply, Int.cast_neg]
  have hneg : (-(m : ℂ) + a) = -((m : ℂ) - a) := by ring
  rw [hneg, neg_zpow_factor, norm_neg]
  ring

private lemma part4 (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (k : ℕ) :
    hurwitzZeta (a : UnitAddCircle) (-(k : ℂ)) +
      Complex.exp (Real.pi * I * (-(k : ℂ))) *
        hurwitzZeta ((1 - a : ℝ) : UnitAddCircle) (-(k : ℂ)) = 0 := by
  rw [part1 a ha0 ha1 k]
  have hexp : Complex.exp (Real.pi * I * (-(k : ℂ))) = (-1 : ℂ) ^ k := by
    have h1 : (Real.pi : ℂ) * I * (-(k : ℂ)) = (k : ℕ) * (-(Real.pi * I)) := by ring
    rw [h1, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [hexp, ← mul_assoc, pow_succ, ← mul_assoc, ← mul_pow]
  norm_num

private lemma solution_aux : type_of% @OMA.S_arxiv_2307_03144.main :=
  ⟨part1, part2, part3, part4⟩

end OMA.S_arxiv_2307_03144

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_03144.main :=
  OMA.S_arxiv_2307_03144.solution_aux
