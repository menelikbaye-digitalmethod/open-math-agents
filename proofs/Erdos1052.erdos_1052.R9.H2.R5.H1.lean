import OMAReductions.R_Erdos1052_erdos_1052_R9_H2_R5

namespace OMA.P_Erdos1052_erdos_1052_R9_H2_R5_H1


open scoped BigOperators

theorem h1_91543 :
    ∀ (S : Finset ℕ) (f : ℕ → ℝ),
      (∀ p ∈ S, 0 ≤ f p ∧ f p ≤ 1 / 2) →
      (5 / 4 : ℝ) ≤ ∏ p ∈ S, (1 + f p) →
      (2 / 9 : ℝ) < ∑ p ∈ S, (f p - (f p) ^ 2 / 3) := by
  intro S f hf hprod
  have hpoint : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → 1 + x ≤ Real.exp (x - x ^ 2 / 3) := by
    intro x hx0 hx1
    set t : ℝ := x - x ^ 2 / 3
    have ht0 : 0 ≤ t := by dsimp only [t]; nlinarith
    have hquad : 1 + x ≤ 1 + t + t ^ 2 / 2 := by
      have hdiff : (1 + t + t ^ 2 / 2) - (1 + x) = x ^ 2 * (1 / 6 - x / 3 + x ^ 2 / 18) := by
        dsimp only [t]; ring
      have hpos : 0 ≤ 1 / 6 - x / 3 + x ^ 2 / 18 := by nlinarith
      have hmul : 0 ≤ x ^ 2 * (1 / 6 - x / 3 + x ^ 2 / 18) := mul_nonneg (sq_nonneg x) hpos
      linarith
    have hexp : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
      have h3 := Real.sum_le_exp_of_nonneg ht0 3
      simp [Finset.sum_range_succ, Nat.factorial] at h3
      linarith
    exact hquad.trans hexp
  have hprod_le : ∏ p ∈ S, (1 + f p) ≤ Real.exp (∑ p ∈ S, (f p - (f p) ^ 2 / 3)) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod (fun p hp => by linarith [(hf p hp).1]) (fun p hp => ?_)
    exact hpoint (f p) (hf p hp).1 (hf p hp).2
  have hexp_lt : Real.exp (2 / 9 : ℝ) < 5 / 4 := by
    have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have he2 : Real.exp 2 < (5 / 4 : ℝ) ^ 9 := by
      have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by
        rw [sq, ← Real.exp_add]; norm_num
      rw [hsq]
      have hnn : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      nlinarith
    have hpow9 : (Real.exp (2 / 9 : ℝ)) ^ 9 = Real.exp 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    by_contra hge
    push Not at hge
    have hpow_ge : (5 / 4 : ℝ) ^ 9 ≤ (Real.exp (2 / 9 : ℝ)) ^ 9 :=
      pow_le_pow_left₀ (by norm_num) hge 9
    linarith
  have hlt_exp : Real.exp (2 / 9 : ℝ) < Real.exp (∑ p ∈ S, (f p - (f p) ^ 2 / 3)) :=
    lt_of_lt_of_le hexp_lt (hprod.trans hprod_le)
  exact Real.exp_lt_exp.mp hlt_exp


end OMA.P_Erdos1052_erdos_1052_R9_H2_R5_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R9_H2_R5.H1 :=
  OMA.P_Erdos1052_erdos_1052_R9_H2_R5_H1.h1_91543
