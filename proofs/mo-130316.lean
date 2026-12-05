import OMAStatements.S_mo_130316
theorem OMA.solution : type_of% @OMA.S_mo_130316.main := fun a b n ha hb h => by
  have : ¬3 ∣ 2 ^ b := fun d => by have := Nat.prime_three.dvd_of_dvd_pow d; omega
  have : 3 ^ a % 3 = 0 := by simp [Nat.pow_mod, ha.ne']
  have : 2 ^ b % 2 = 0 := by simp [Nat.pow_mod, hb.ne']
  have : 3 ^ a % 2 = 1 := by simp [Nat.pow_mod]
  omega
