import OMAStatements.S_mo_219163
import Mathlib

open OMA.S_mo_219163

theorem OMA.AY219163.expb (x : ℝ) (hx : |x| ≤ 1) :
    |Real.exp x - ∑ i ∈ Finset.range 8, x ^ i / (Nat.factorial i)| ≤
      |x| ^ 8 * ((Nat.succ 8 : ℝ) / ((Nat.factorial 8 : ℝ) * 8)) :=
  Real.exp_bound hx (by norm_num)

theorem OMA.AY219163.logpi_gt : (1.144729885 : ℝ) < Real.log Real.pi := by
  rw [Real.lt_log_iff_exp_lt Real.pi_pos]
  have e1 : (1.144729885 : ℝ) = 1 + 0.144729885 := by norm_num
  rw [e1, Real.exp_add]
  have hb := OMA.AY219163.expb 0.144729885 (by rw [abs_of_pos (by norm_num)]; norm_num)
  have hx : |(0.144729885 : ℝ)| = 0.144729885 := abs_of_pos (by norm_num)
  rw [hx] at hb
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
  have h2 := (abs_le.1 hb).2
  norm_num at h2
  have he := Real.exp_one_lt_d9
  have hp := Real.pi_gt_d20
  have hpos := Real.exp_pos (0.144729885 : ℝ)
  nlinarith [Real.exp_pos 1]

theorem OMA.AY219163.logpi_lt : Real.log Real.pi < (1.1447298865 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp Real.pi_pos]
  have e1 : (1.1447298865 : ℝ) = 1 + 0.1447298865 := by norm_num
  rw [e1, Real.exp_add]
  have hb := OMA.AY219163.expb 0.1447298865 (by rw [abs_of_pos (by norm_num)]; norm_num)
  have hx : |(0.1447298865 : ℝ)| = 0.1447298865 := abs_of_pos (by norm_num)
  rw [hx] at hb
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
  have h2 := (abs_le.1 hb).1
  norm_num at h2
  have he := Real.exp_one_gt_d9
  have hp := Real.pi_lt_d20
  have hpos := Real.exp_pos (0.1447298865 : ℝ)
  nlinarith [Real.exp_pos 1]

theorem OMA.AY219163.ycube : (((2 : ℝ) / 3) ^ ((2 : ℝ) / 3)) ^ 3 = 4 / 9 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_219163.main := by
  set y := ((2 : ℝ) / 3) ^ ((2 : ℝ) / 3) with hy
  have hy0 : 0 ≤ y := by positivity
  have hc := OMA.AY219163.ycube
  rw [← hy] at hc
  have ylo : (0.7631428283688 : ℝ) < y := by
    by_contra h
    push Not at h
    have := pow_le_pow_left₀ hy0 h 3
    rw [hc] at this
    norm_num at this
  have yhi : y < (0.7631428283689 : ℝ) := by
    by_contra h
    push Not at h
    have := pow_le_pow_left₀ (by norm_num) h 3
    rw [hc] at this
    norm_num at this
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  have q1 := OMA.AY219163.logpi_gt
  have q2 := OMA.AY219163.logpi_lt
  have hL : Real.log (8 * Real.pi) = 3 * Real.log 2 + Real.log Real.pi := by
    rw [Real.log_mul (by norm_num) Real.pi_pos.ne']
    have : (8 : ℝ) = 2 ^ 3 := by norm_num
    rw [this, Real.log_pow]
    push_cast
    ring
  rw [hL, abs_sub_lt_iff]
  constructor
  · nlinarith
  · nlinarith
