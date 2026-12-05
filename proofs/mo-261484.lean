import OMAStatements.S_mo_261484
import Mathlib

open Filter OMA.S_mo_261484
open scoped Topology

private lemma expTail (x : ℝ) (hx : 0 ≤ x) (j : ℕ) :
    0 ≤ 1 - Real.exp (-x) * expPartial x j ∧ 1 - Real.exp (-x) * expPartial x j ≤ x ^ j := by
  let f (k : ℕ) : ℝ := x ^ k / k.factorial
  have hs : Summable f := Real.summable_pow_div_factorial x
  have hE : ∑' k, f k = Real.exp x := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hp : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have ht : expPartial x j + ∑' k, f (k + j) = Real.exp x := (hs.sum_add_tsum_nat_add j).trans hE
  have he : 1 - Real.exp (-x) * expPartial x j = Real.exp (-x) * ∑' k, f (k + j) := by
    rw [← ht, mul_add] at hp; linarith
  rw [he]
  refine ⟨mul_nonneg (Real.exp_nonneg _) (tsum_nonneg fun k => by dsimp [f]; positivity), ?_⟩
  have hc : ∑' k, f (k + j) ≤ x ^ j * Real.exp x := by
    rw [← hE, ← tsum_mul_left]
    refine ((summable_nat_add_iff j).mpr hs).tsum_le_tsum (fun k => ?_) (hs.mul_left _)
    dsimp [f]; rw [pow_add, mul_comm (x ^ k), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by exact_mod_cast Nat.factorial_le (Nat.le_add_right k j))) (by positivity)
  calc _ ≤ Real.exp (-x) * (x ^ j * Real.exp x) := mul_le_mul_of_nonneg_left hc (Real.exp_nonneg _)
    _ = x ^ j := by rw [mul_left_comm, hp, mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_261484.main := by
  intro γ hγ
  let B := Real.exp (-γ) / γ
  have hB : 0 < B := by positivity
  have hbnd : ∀ᶠ n : ℕ in atTop,
      0 ≤ numerator γ n / denominator γ n ∧ numerator γ n / denominator γ n ≤ (2 / B) / n := by
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hx : 0 ≤ γ / n := by positivity
    have hnum0 : 0 ≤ numerator γ n := Finset.sum_nonneg fun k _ =>
      mul_nonneg (by unfold weight; positivity) (expTail _ hx _).1
    have hnum : numerator γ n ≤ 2 / n := by
      have hr : (4 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
      calc numerator γ n ≤ ∑ k ∈ Finset.range n, (1 / (n : ℝ)) * (1 / 2 : ℝ) ^ k :=
            Finset.sum_le_sum fun k _ => by
              have hch : (Nat.centralBinom k : ℝ) ≤ 4 ^ k := by
                exact_mod_cast Nat.centralBinom_le_four_pow k
              calc _ ≤ ((4 : ℝ) ^ k / γ ^ (2 * k + 1)) * (γ / n) ^ (2 * k + 1) :=
                    mul_le_mul (div_le_div_of_nonneg_right hch (by positivity))
                      (expTail _ hx _).2 (expTail _ hx _).1 (by positivity)
                _ = (1 / (n : ℝ)) * (4 / (n : ℝ) ^ 2) ^ k := by
                    simp only [div_pow, pow_add, pow_one, pow_mul]; field_simp
                _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr _) (by positivity)
        _ ≤ (1 / (n : ℝ)) * 2 := by
            rw [← Finset.mul_sum]
            have hsum := (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).sum_le_tsum
              (Finset.range n) fun _ _ => by positivity
            rw [tsum_geometric_of_norm_lt_one (by norm_num)] at hsum
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 / n := by ring
    have hden : B ≤ denominator γ n := by
      calc B ≤ Real.exp (-(γ / n)) / γ := div_le_div_of_nonneg_right
              (Real.exp_le_exp.mpr (neg_le_neg (div_le_self hγ.le (by linarith)))) hγ.le
        _ = weight γ 0 * (Real.exp (-(γ / n)) * expPartial (γ / n) (2 * 0 + 1)) := by
              simp [weight, expPartial, div_eq_mul_inv, mul_comm]
        _ ≤ denominator γ n := Finset.single_le_sum
              (f := fun k => weight γ k * (Real.exp (-(γ / n)) * expPartial (γ / n) (2 * k + 1)))
              (fun k _ => mul_nonneg (by unfold weight; positivity)
                (mul_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)))
              (Finset.mem_range.mpr (by omega))
    have hd : 0 < denominator γ n := hB.trans_le hden
    refine ⟨div_nonneg hnum0 hd.le, ?_⟩
    calc _ ≤ (2 / (n : ℝ)) / B := (div_le_div_of_nonneg_right hnum hd.le).trans
            (div_le_div_of_nonneg_left (by positivity) hB hden)
      _ = _ := by ring
  have hsmall : ∀ᶠ n : ℕ in atTop, (2 / B) / n < (1 / 2 : ℝ) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    (hbnd.mono fun _ h => pow_nonneg h.1 _) ?_
  filter_upwards [hbnd, hsmall] with n hb hs
  exact pow_le_pow_left₀ hb.1 (hb.2.trans hs.le) _
