import OMAStatements.S_oeis_a138227

open OMA.S_oeis_a138227

instance : Fact (Nat.Prime 1093) := ⟨by norm_num⟩

theorem P (N m : ℕ) : (2 : ZMod N) ^ m = 1 ↔ N ∣ 2 ^ m - 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow]
  simp [sub_eq_zero]

set_option maxRecDepth 100000 in
theorem O : orderOf (2 : ZMod 1093) = 364 :=
  (orderOf_eq_iff (by norm_num)).2 ⟨by reduce_mod_char, by decide⟩

theorem R (j : ℕ) : orderOf (2 : ZMod (1093 ^ (j + 2))) = 364 * 1093 ^ j := by
  have k : ∀ n, 1093 ^ (j + 2) ∣ 2 ^ (364 * n) - 1 ↔ 364 * 1093 ^ j ∣ 364 * n := by
    intro n
    rw [Nat.mul_dvd_mul_iff_left (by norm_num), padicValNat_dvd_iff, padicValNat_dvd_iff]
    rcases n.eq_zero_or_pos with rfl | h
    · simp
    rw [← one_pow n, pow_mul, padicValNat.pow_sub_pow (by decide) (by norm_num) (by decide) (by decide) h.ne', one_pow]
    have := (padicValNat_dvd_iff (p := 1093) 2 (2 ^ 364 - 1)).1 (by decide)
    have := (padicValNat_dvd_iff (p := 1093) 3 (2 ^ 364 - 1)).not.1 (by decide)
    have := Nat.one_lt_pow h.ne' (by norm_num : 1 < 2 ^ 364)
    omega
  refine eq_of_forall_dvd fun m => ?_
  rw [orderOf_dvd_iff_pow_eq_one, P]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨n, rfl⟩ : 364 ∣ m := O ▸ orderOf_dvd_of_pow_eq_one ((P _ _).2 ((dvd_pow_self _ (by omega)).trans h))
    exact (k n).1 h
  · obtain ⟨n, rfl⟩ := (dvd_mul_right 364 _).trans h
    exact (k n).2 h

theorem T (j : ℕ) : 1093 ^ (j + 1) * 1092 / (364 * 1093 ^ j) = 3279 :=
  Nat.div_eq_of_eq_mul_left (by positivity) (by ring)

theorem M (k : ℕ) : IsMember (1093 ^ (k + 2)) := by
  refine ⟨Odd.pow (by decide), ?_⟩
  rw [excess, Nat.sum_divisors_prime_pow Fact.out, Finset.sum_range_succ', Finset.sum_range_succ']
  simp [ordTwo, O, R, T, Nat.totient_prime Fact.out, Subsingleton.elim (2 : ZMod 1) 1, Nat.totient_prime_pow_succ Fact.out]
  simp [pow_succ, mul_assoc, Nat.mul_dvd_mul_iff_left, mul_left_comm _ (1093 ^ k)]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a138227.main :=
  ⟨Set.infinite_of_injective_forall_mem (f := fun k => 1093 ^ (k + 2)) (fun _ _ => by simp) M, M⟩
