import OMAStatements.S_mo_249619
import Mathlib

open Set Filter Topology OMA.S_mo_249619

theorem OMA.solution : type_of% @OMA.S_mo_249619.main := by
  intro r
  let y := Real.sqrt 2 - 1
  have hd (n : ℕ) : 0 < |y - ((r n).1 : ℝ)| :=
    abs_pos.mpr (sub_ne_zero.mpr ((by simpa using irrational_sqrt_two.sub_natCast 1 : Irrational y).ne_rat _))
  let c (i : ℕ) : ℕ := ⌈|y - ((r i).1 : ℝ)|⁻¹⌉₊
  let K (n : ℕ) : ℕ := n + ∑ i ∈ Finset.range (n + 1), c i
  refine ⟨fun n => K n, fun a b hab => Int.ofNat_lt.mpr <|
      (strictMono_nat_of_lt_succ fun n => by simp [K, Finset.sum_range_succ]; omega) hab,
    y, ⟨by nlinarith [Real.sq_sqrt two_pos.le, Real.sqrt_nonneg 2], by nlinarith [Real.sq_sqrt two_pos.le]⟩,
    (tendsto_congr fun n => ?_).mpr tendsto_const_nhds⟩
  have h1 : 1 ≤ |(K n : ℝ) * (y - ((r n).1 : ℝ))| := by
    have hc : |y - ((r n).1 : ℝ)|⁻¹ ≤ c n := Nat.le_ceil _
    have hK : (c n : ℝ) ≤ K n := by
      exact_mod_cast (Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ n)).trans (Nat.le_add_left _ n)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact ((inv_le_iff_one_le_mul₀ (hd n)).mp hc).trans (mul_le_mul_of_nonneg_right hK (hd n).le)
  unfold bump; push_cast; split_ifs with h
  · rcases le_abs.mp h1 with h3 | h3
    · rw [le_antisymm h.2 h3, mul_one, Real.cos_pi_div_two]
    · rw [show (K n : ℝ) * (y - ((r n).1 : ℝ)) = -1 by linarith [h.1],
        show Real.pi * (-1) / 2 = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
  · rfl
