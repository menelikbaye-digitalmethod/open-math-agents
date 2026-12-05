import OMAStatements.S_oeis_a004125

open OMA.S_oeis_a004125 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a004125.main := by
  rintro (_ | m) h
  · omega
  have e : ∑ k ∈ Icc 1 (m + 1), ((m + 1) % k + if k ∣ m + 1 then k else 0) =
      ∑ k ∈ Icc 1 (m + 1), (m % k + 1) :=
    sum_congr rfl fun k _ => by
      have := Nat.mod_add_div m k
      have g := Nat.mod_add_div (m + 1) k
      rw [Nat.succ_div] at g
      split_ifs at g ⊢ <;> simp only [mul_add, mul_one, add_zero] at g <;> omega
  have s : σ (m + 1) = ∑ k ∈ Icc 1 (m + 1), if k ∣ m + 1 then k else 0 := sum_filter _ _
  rw [sum_add_distrib, sum_add_distrib, ← s, sum_Icc_succ_top (by omega) fun k => m % k,
    Nat.mod_eq_of_lt (by omega)] at e
  simp only [sum_const, Nat.card_Icc, smul_eq_mul, mul_one] at e
  change a (m + 1) + _ = a m + _ + _ at e
  simp only [Nat.add_sub_cancel]
  omega
