import OMAStatements.S_oeis_a252782
import Mathlib.Tactic

open OMA.S_oeis_a252782 Filter Finset Real

lemma cb : ∀ r : ℕ, r^3 ≤ 3^r
  | 0 | 1 | 2 | 3 => by decide
  | r+4 => by nlinarith [cb (r+3), pow_succ 3 (r+3), Nat.zero_le (r^3), Nat.zero_le (r^2)]

lemma mb : ∀ t m : ℕ, Nat.multichoose t m ≤ t^m
  | _, 0 | 0, _+1 => by simp
  | t+1, m+1 => by
    rw [Nat.multichoose_succ_succ]
    nlinarith [mb t (m+1), mb (t+1) m, Nat.pow_le_pow_left (Nat.le_succ t) m, pow_succ t m, pow_succ (t+1) m]

lemma up (n : ℕ) : term n ^ 3 ≤ ((n+1)^n)^3 * 3^(n*n) := by
  refine (pow_sum_le_card_mul_sum_pow (by simp) 2).trans ((Nat.mul_le_mul_left _
    (sum_le_card_nsmul _ _ (3^(n*n)) fun m hm => ?_)).trans ?_)
  · rw [← prod_pow]
    exact (prod_le_prod' fun i _ => (Nat.pow_le_pow_left (mb _ _) 3).trans (by simpa only [← pow_mul, mul_comm, mul_left_comm, mul_assoc] using Nat.pow_le_pow_left (cb (i+1)) (n*(m i).val))).trans_eq
      (by rw [prod_pow_eq_pow_sum, ← sum_mul, (mem_filter.1 hm).2] : ∏ i : Fin n, 3^((i.val+1)*(m i).val*n) = _)
  rw [smul_eq_mul, Nat.cast_id, ← mul_assoc, ← pow_succ]
  gcongr
  exact (card_filter_le _ _).trans_eq (by simp)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a252782.main) := fun h => by
  have := le_of_tendsto_of_tendsto (h.pow 3) (((tendsto_rpow_div_mul_add 3 1 (-1) zero_ne_one).comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).mul_const 3) ?_
  · have e := exp_nat_mul (exp (-1)) 3
    push_cast at e
    nlinarith [add_one_lt_exp (x := 3*exp (-1) + -1) (by linarith [exp_neg_one_gt_d9]),
      exp_add (3*exp (-1)) (-1), exp_pos (-1)]
  filter_upwards [eventually_ne_atTop 0] with n hn
  simp only [Function.comp, rpow_pow_comm (Nat.cast_nonneg _)]
  calc _ ≤ ((((n+1)^n)^3 * 3^(n*n) : ℕ):ℝ)^(1/(n:ℝ)^2) :=
        rpow_le_rpow (by positivity) (by exact_mod_cast up n) (by positivity)
    _ = _ := by
      push_cast
      rw [mul_rpow (by positivity) (by positivity), ← pow_mul, ← rpow_natCast_mul (by positivity),
        ← rpow_natCast_mul (by positivity)]
      push_cast
      ring_nf
      field_simp
      simp
