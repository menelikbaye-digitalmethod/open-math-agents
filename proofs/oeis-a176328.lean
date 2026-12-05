import OMAStatements.S_oeis_a176328

-- Rewrite B(2) = B(1) + n, kill the odd Bernoulli number for n > 1, and read off the numerator of an odd integer over 2.
theorem OMA.solution : type_of% @OMA.S_oeis_a176328.main := fun n => by
  have h := Polynomial.bernoulli_eval_one_add (2*n+1) 1
  norm_num at h
  norm_num [OMA.S_oeis_a176328.a, h, pow_succ, pow_mul]
  rcases n with _ | n
  · norm_num
  norm_num [bernoulli'_eq_zero_of_odd ⟨n+1, rfl⟩]
  exact_mod_cast Rat.num_div_eq_of_coprime two_pos (Nat.coprime_two_right.2 ⟨n+1, by omega⟩)
