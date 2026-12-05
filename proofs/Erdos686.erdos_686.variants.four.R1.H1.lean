import OMAReductions.R_Erdos686_erdos_686_variants_four_R1

/-! Use the ascending factorial to express consecutive products as binomial coefficients. -/

open Finset Nat

theorem OMA.solution : OMA.R_Erdos686_erdos_686_variants_four_R1.H1 := by
  rintro ⟨k, hk, a, b, hka, hab, hc⟩
  have prod (n : ℕ) (hn : k ≤ n) :
      ∏ i ∈ Icc 1 k, (n - k + i) = k.factorial * n.choose k := by
    rw [← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range, Nat.add_sub_cancel]
    simp_rw [← Nat.add_assoc]
    rw [← ascFactorial_eq_prod_range, ascFactorial_eq_factorial_mul_choose, Nat.sub_add_cancel hn]
  refine ⟨k, by omega, a - k, b - k, by omega, ?_⟩
  have hpos : (0 : ℚ) < a.choose k := by exact_mod_cast Nat.choose_pos hka
  rw [prod a hka, prod b (by omega), Nat.cast_mul, Nat.cast_mul, hc, Nat.cast_mul]
  norm_num
  field_simp
