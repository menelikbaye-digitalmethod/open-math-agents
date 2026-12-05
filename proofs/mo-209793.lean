import OMAStatements.S_mo_209793

open OMA.S_mo_209793

private theorem mixed_iterate (f g : ℝ → ℝ) (n : ℕ) :
    (mixed^[n]) (fun u v => f u * g v) =
      fun x y => iteratedDeriv n f x * iteratedDeriv n g y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x y
    simp only [mixed, deriv_const_mul_field, deriv_mul_const_field, iteratedDeriv_succ]

theorem OMA.solution : type_of% @OMA.S_mo_209793.main := by
  intro f g x y
  constructor
  · intro n
    rw [mixed_iterate]
  · intro z h
    have ht := (hasSum_nat_add_iff' 1).2 h
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, one_mul, Function.iterate_zero_apply] at ht
    simpa only [mixed_iterate, mul_assoc] using ht
