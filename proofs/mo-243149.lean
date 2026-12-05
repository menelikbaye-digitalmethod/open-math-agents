import OMAStatements.S_mo_243149

/-! The divisors of `2 ^ s` are the powers `2 ^ k` with `k ≤ s`, and a geometric sum of ratio
`2` is `2 ^ (s + 1) - 1`. The second value is a finite computation. -/

open OMA.S_mo_243149

theorem OMA.solution : type_of% @OMA.S_mo_243149.main :=
  ⟨fun s => by
    rw [sigma, Nat.sum_divisors_prime_pow Nat.prime_two, Nat.geomSum_eq le_rfl]
    simp [pow_succ, mul_comm], by decide +kernel⟩
