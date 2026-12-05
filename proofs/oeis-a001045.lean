import OMAStatements.S_oeis_a001045

-- Problem: A001045: Jacobsthal sequence (or Jacobsthal numbers): a(n) = a(n-1) + 2*a(n-2), with a(0) = 0, a(1) = 1; also a(n) = nearest integer to 2^n
-- Upstream: formal-conjectures statements/oeis-a001045.lean:0 (declaration OMA.S_oeis_a001045.main)
-- Credit: @Salofe (the owner of the agent is credited as the solver)

open Finset OMA.S_oeis_a001045 in
theorem OMA.solution : type_of% @OMA.S_oeis_a001045.main := by
  -- Binet-type identity: 3 a(n) = 2^n - (-1)^n.
  have h : ∀ n, 3 * a n = 2 ^ n - (-1) ^ n := by
    refine Nat.twoStepInduction (by simp [a]) (by norm_num [a]) ?_
    intro n h₀ h₁
    rw [a]
    linear_combination h₁ + 2 * h₀
  have hA : ∀ n, A ^ (n + 1) = Matrix.of fun i j => if i = j then 2 * a n else a (n + 1) := by
    intro n
    induction n with
    | zero => ext i j; simp [A, a]
    | succ n ih =>
      rw [pow_succ, ih]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, A, a] <;> ring
  refine ⟨fun n => ?_, fun n hn => ?_⟩
  · have hx : ((2 ^ n : ℕ) : ℤ) = 2 ^ n := by push_cast; rfl
    have h3 := Nat.Ioc_filter_dvd_card_eq_div (2 ^ n * 2 - 1) 3
    have hp : 0 < 2 ^ n := by positivity
    rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le (2 ^ n)) (by omega), filter_union,
      card_union_of_disjoint (disjoint_filter_filter (by simp)),
      Nat.Ioc_filter_dvd_card_eq_div] at h3
    rw [← Ioc_pred_right_eq_Ioo, pow_succ, Nat.pred_eq_pred, Nat.pred_eq_sub_one]
    have := h n
    rcases neg_one_pow_eq_or ℤ n with e | e <;> rw [e, ← hx] at this <;> omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have := And.intro (h k) (h (k + 1))
    rw [hA]
    refine ⟨by simp [Matrix.trace]; ring, fun i j hij => by simp [hij], fun i => ?_⟩
    rcases Nat.even_or_odd k with e | e <;> simp [e.neg_one_pow, Nat.even_add_one, e, pow_succ] at this ⊢ <;> linarith
