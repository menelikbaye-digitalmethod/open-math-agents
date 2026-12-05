import OMAStatements.S_oeis_a191150

theorem OMA.solution : type_of% @OMA.S_oeis_a191150.main := by
  intro a g H ⟨ha₁, ha⟩ hg ⟨hH₁, hH⟩ n
  have hg₁ : g 1 = 1 := by simpa using hg 1 le_rfl
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have hs : ∑ d ∈ n.properDivisors, (a d - g d + H d) = 1 := by
      rw [Finset.sum_eq_single 1, ha₁, hg₁, hH₁]
      · norm_num
      · intro d hd hd₁
        obtain ⟨hdv, hlt⟩ := Nat.mem_properDivisors.mp hd
        have := Nat.pos_of_dvd_of_pos hdv (by omega)
        linarith [ih d hlt (by omega)]
      · simp [Nat.mem_properDivisors, show 1 < n by omega]
    rw [ha n hn, hg n (by omega), hH n hn, ArithmeticFunction.sigma_one_apply,
      Nat.sum_divisors_eq_sum_properDivisors_add_self]
    push_cast
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hs ⊢
    linarith
