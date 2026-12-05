import OMAStatements.S_oeis_a358982

-- x = 10^N * 587 for every N: x^3 = 10^(3N) * 202262003, and trailing zeros do not change digit sums
-- (Nat.digits_base_pow_mul), so the sums are 17 < 20.
open OMA.S_oeis_a358982 in
theorem OMA.solution : type_of% @OMA.S_oeis_a358982.main :=
  Set.infinite_of_forall_exists_gt fun N => ⟨10 ^ N * 587, by
    show digitSum _ < digitSum _
    rw [show (10 ^ N * 587) ^ 3 = 10 ^ (3 * N) * 202262003 by ring, digitSum, digitSum,
      Nat.digits_base_pow_mul (by norm_num) (by norm_num), Nat.digits_base_pow_mul (by norm_num) (by norm_num)]
    norm_num, by have : N < 10 ^ N := Nat.lt_pow_self (by norm_num); omega⟩
