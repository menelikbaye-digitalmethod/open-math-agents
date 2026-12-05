import OMAStatements.S_oeis_a048651
import Mathlib

namespace OMA.P_oeis_a048651

open Filter Topology

private def P (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, ((2 : ℝ) ^ (j + 1) - 1)

private noncomputable def F (z : ℝ) : ℝ :=
  ∑' n : ℕ, z ^ n / P n

private lemma P_zero : P 0 = 1 := by simp [P]

private lemma P_succ (n : ℕ) : P (n + 1) = P n * ((2 : ℝ) ^ (n + 1) - 1) :=
  Finset.prod_range_succ _ n

private lemma P_pos (n : ℕ) : 0 < P n :=
  Finset.prod_pos fun j _ => by
    have : (1 : ℝ) < 2 ^ (j + 1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero j)
    linarith

private lemma two_pow_le_P_succ (n : ℕ) : (2 : ℝ) ^ n ≤ P (n + 1) := by
  induction n with
  | zero => rw [P_succ, P_zero]; norm_num
  | succ n ih =>
    rw [P_succ, pow_succ]
    have : (2 : ℝ) ^ 2 ≤ 2 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact mul_le_mul ih (by linarith) (by norm_num) (P_pos _).le

private lemma norm_term_le {z : ℝ} (hz : |z| ≤ 1) (n : ℕ) :
    ‖z ^ (n + 1) / P (n + 1)‖ ≤ |z| * (1 / 2 : ℝ) ^ n := by
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (P_pos _), pow_succ',
    div_le_iff₀ (P_pos _)]
  have h1 : |z| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg _) hz
  have h2 : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
  calc |z| * |z| ^ n ≤ |z| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = |z| * (1 / 2 : ℝ) ^ n * 2 ^ n := by rw [mul_assoc, h2]
    _ ≤ |z| * (1 / 2 : ℝ) ^ n * P (n + 1) :=
        mul_le_mul_of_nonneg_left (two_pow_le_P_succ n) (by positivity)

private lemma summable_F {z : ℝ} (hz : |z| ≤ 1) : Summable (fun n : ℕ => z ^ n / P n) :=
  (summable_nat_add_iff (f := fun n : ℕ => z ^ n / P n) 1).mp <|
    Summable.of_norm_bounded (summable_geometric_two.mul_left |z|) (norm_term_le hz)

private lemma F_eq {z : ℝ} (hz : |z| ≤ 1) : F z = (1 + z / 2) * F (z / 2) := by
  have hz2 : |z / 2| ≤ 1 := by rw [abs_div, abs_two]; linarith
  have hsub : F z - F (z / 2) = (z / 2) * F (z / 2) := by
    rw [F, F, ← (summable_F hz).tsum_sub (summable_F hz2),
      ((summable_F hz).sub (summable_F hz2)).tsum_eq_zero_add, ← tsum_mul_left]
    simp only [pow_zero, sub_self, zero_add]
    congr 1; ext n
    have h2 : (2 : ℝ) ^ (n + 1) - 1 ≠ 0 := by
      have : (1 : ℝ) < 2 ^ (n + 1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero n)
      linarith
    have hnum : z ^ (n + 1) - (z / 2) ^ (n + 1) = (z / 2) ^ (n + 1) * ((2 : ℝ) ^ (n + 1) - 1) := by
      rw [mul_sub, mul_one, ← mul_pow, div_mul_cancel₀ _ two_ne_zero]
    rw [P_succ, ← sub_div, hnum, mul_div_mul_right _ _ h2, pow_succ', mul_div_assoc]
  linarith

private lemma F_iter (N : ℕ) :
    F (-1) = (∏ k ∈ Finset.range N, (1 - (1 : ℝ) / 2 ^ (k + 1))) * F (-(1 / 2 : ℝ) ^ N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hle : |(-(1 / 2 : ℝ) ^ N)| ≤ 1 := by
      rw [abs_neg, abs_pow, abs_of_nonneg (by norm_num)]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    rw [ih, F_eq hle, Finset.prod_range_succ, mul_assoc]
    congr 2
    · rw [pow_succ, one_div, one_div, inv_pow, mul_inv]; ring
    · congr 1; ring

private lemma tendsto_F_zero : Tendsto (fun N : ℕ => F (-(1 / 2 : ℝ) ^ N)) atTop (𝓝 1) := by
  have hbd : ∀ N : ℕ, ‖F (-(1 / 2 : ℝ) ^ N) - 1‖ ≤ 2 * (1 / 2 : ℝ) ^ N := by
    intro N
    set z : ℝ := -(1 / 2 : ℝ) ^ N
    have hz : |z| ≤ 1 := by
      rw [abs_neg, abs_pow, abs_of_nonneg (by norm_num)]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    have hsh : Summable (fun n : ℕ => z ^ (n + 1) / P (n + 1)) :=
      (summable_F hz).comp_injective (add_left_injective 1)
    have hsub : F z - 1 = ∑' n : ℕ, z ^ (n + 1) / P (n + 1) := by
      rw [F, (summable_F hz).tsum_eq_zero_add, pow_zero, P_zero, div_one, add_sub_cancel_left]
    rw [hsub]
    calc ‖∑' n : ℕ, z ^ (n + 1) / P (n + 1)‖
        ≤ ∑' n : ℕ, ‖z ^ (n + 1) / P (n + 1)‖ := norm_tsum_le_tsum_norm hsh.norm
      _ ≤ ∑' n : ℕ, |z| * (1 / 2 : ℝ) ^ n :=
          Summable.tsum_le_tsum (norm_term_le hz) hsh.norm (summable_geometric_two.mul_left _)
      _ = 2 * |z| := by rw [tsum_mul_left, tsum_geometric_two]; ring
      _ = 2 * (1 / 2 : ℝ) ^ N := by
          rw [show |z| = (1 / 2 : ℝ) ^ N by
            simp only [z, abs_neg, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) hbd ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2

private lemma P_odd (m : ℕ) :
    P (2 * m + 1) = ∏ i ∈ Finset.Icc 1 m, (((4 : ℝ) ^ i - 1) * (2 * (4 : ℝ) ^ i - 1)) := by
  induction m with
  | zero => rw [show 2 * 0 + 1 = 1 by rfl, P_succ, P_zero]; norm_num
  | succ m ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by ext; simp; omega,
      Finset.prod_insert (by simp), ← ih, show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
      P_succ, P_succ]
    have h4 : (4 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (2 * m + 2) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, h4, pow_succ]
    ring

private lemma main_proof :
    ∏' (k : ℕ), (1 - (1 : ℝ) / (2 : ℝ) ^ (k + 1)) =
      2 * ∑' (k : ℕ), ((4 : ℝ) ^ (k + 1) - 1) /
        (∏ i ∈ Finset.Icc 1 (k + 1), (((4 : ℝ) ^ i - 1) * (2 * (4 : ℝ) ^ i - 1))) := by
  have hm : Multipliable (fun k : ℕ => 1 - (1 : ℝ) / (2 : ℝ) ^ (k + 1)) := by
    refine (Real.multipliable_one_add_of_summable
      (summable_geometric_two.mul_left (-1 / 2 : ℝ))).congr fun k => ?_
    rw [pow_succ, one_div, one_div, inv_pow, mul_inv]; ring
  have hprod : ∏' (k : ℕ), (1 - (1 : ℝ) / (2 : ℝ) ^ (k + 1)) = F (-1) := by
    have h1 := hm.hasProd.tendsto_prod_nat.mul tendsto_F_zero
    rw [mul_one] at h1
    have h2 : Tendsto (fun N => (∏ k ∈ Finset.range N, (1 - (1 : ℝ) / 2 ^ (k + 1))) *
        F (-(1 / 2 : ℝ) ^ N)) atTop (𝓝 (F (-1))) := by
      simp_rw [← F_iter]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  rw [hprod]
  have hs : Summable (fun n : ℕ => (-1 : ℝ) ^ n / P n) := summable_F (by norm_num)
  have hs1 : Summable (fun n : ℕ => (-1 : ℝ) ^ (n + 1) / P (n + 1)) :=
    hs.comp_injective (add_left_injective 1)
  have hs2 : Summable (fun n : ℕ => (-1 : ℝ) ^ (n + 2) / P (n + 2)) :=
    hs.comp_injective (add_left_injective 2)
  have hshift : F (-1) = ∑' n : ℕ, (-1 : ℝ) ^ (n + 2) / P (n + 2) := by
    rw [F, hs.tsum_eq_zero_add, hs1.tsum_eq_zero_add]
    have h01 : (-1 : ℝ) ^ 0 / P 0 + (-1 : ℝ) ^ 1 / P 1 = 0 := by
      rw [P_succ, P_zero]; norm_num
    linarith
  let g : ℕ → ℝ := fun n => (-1 : ℝ) ^ (n + 2) / P (n + 2)
  have he : Summable (fun k : ℕ => g (2 * k)) := hs2.comp_injective (fun _ _ h => by omega)
  have ho : Summable (fun k : ℕ => g (2 * k + 1)) := hs2.comp_injective (fun _ _ h => by omega)
  rw [hshift, ← tsum_even_add_odd (f := g) he ho, ← he.tsum_add ho, ← tsum_mul_left]
  congr 1; ext k
  dsimp only [g]
  rw [← P_odd (k + 1), show 2 * (k + 1) + 1 = 2 * k + 2 + 1 by omega,
    show 2 * k + 1 + 2 = 2 * k + 2 + 1 by omega, P_succ (2 * k + 2)]
  have hev : (-1 : ℝ) ^ (2 * k + 2) = 1 := by
    rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul]; norm_num
  have hod : (-1 : ℝ) ^ (2 * k + 2 + 1) = -1 := by rw [pow_succ, hev]; norm_num
  have h4 : (2 : ℝ) ^ (2 * k + 2 + 1) = 2 * (4 : ℝ) ^ (k + 1) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * (k + 1) = 2 * k + 2 by omega,
      pow_succ, mul_comm]
  have h2 : 2 * (4 : ℝ) ^ (k + 1) - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ 4 ^ (k + 1) := one_le_pow₀ (by norm_num)
    linarith
  rw [hev, hod, h4, ← mul_div_mul_right 1 _ h2, ← add_div, ← mul_div_assoc]
  congr 1; ring

end OMA.P_oeis_a048651

theorem OMA.solution : type_of% @OMA.S_oeis_a048651.main :=
  OMA.P_oeis_a048651.main_proof
