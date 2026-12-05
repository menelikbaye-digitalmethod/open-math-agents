import OMAStatements.S_oeis_a174326

/-!
# Reduction R1 for oeis-a174326

Proved here: if `n = 2 ^ k * m` with `m > 1` odd, then `3 ^ (2 ^ k) + 2 ^ (2 ^ k)` is a proper
divisor of `3 ^ n + 2 ^ n`, so `3 ^ n + 2 ^ n` prime forces `n = 2 ^ k`. The values
`n = 1, 2, 4` give the primes `5, 13, 97`. What remains are the generalized Fermat numbers
`3 ^ (2 ^ k) + 2 ^ (2 ^ k)` with `k ≥ 3`: `H1` is `3 ≤ k ≤ 5` and `H2` is `k ≥ 6`.
-/

namespace OMA.R_oeis_a174326_R1

/-- `k = 3, 4, 5`. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 5 → ¬ (3 ^ (2 ^ k) + 2 ^ (2 ^ k)).Prime

/-- `k ≥ 6`. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ¬ (3 ^ (2 ^ k) + 2 ^ (2 ^ k)).Prime

theorem pow_two_of_prime (n : ℕ) (hn : 1 ≤ n) (hp : (3 ^ n + 2 ^ n).Prime) :
    ∃ k : ℕ, n = 2 ^ k := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  refine ⟨k, ?_⟩
  by_cases hm1 : m = 1
  · rw [hm1, mul_one]
  · exfalso
    have hm3 : 3 ≤ m := by
      rcases hm with ⟨t, ht⟩
      omega
    set x := 3 ^ (2 ^ k) with hx
    set y := 2 ^ (2 ^ k) with hy
    have hx3 : 3 ≤ x := by
      rw [hx]
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (2 ^ k) := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_two_pow)
    have hy2 : 2 ≤ y := by
      rw [hy]
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_two_pow)
    have he : 3 ^ (2 ^ k * m) + 2 ^ (2 ^ k * m) = x ^ m + y ^ m := by
      rw [hx, hy, pow_mul, pow_mul]
    rw [he] at hp
    have hdvd : x + y ∣ x ^ m + y ^ m := Odd.nat_add_dvd_pow_add_pow x y hm
    have hxm : x < x ^ m := by
      calc x = x ^ 1 := (pow_one x).symm
        _ < x ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
    have hym : y ≤ y ^ m := Nat.le_self_pow (by omega) y
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a174326.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn, hp⟩
    obtain ⟨k, rfl⟩ := pow_two_of_prime n hn hp
    rcases Nat.lt_or_ge k 3 with hk | hk
    · interval_cases k <;> norm_num
    · rcases Nat.lt_or_ge k 6 with hk6 | hk6
      · exact absurd hp (h1 k hk (by omega))
      · exact absurd hp (h2 k hk6)
  · rintro (rfl | rfl | rfl) <;> norm_num

end OMA.R_oeis_a174326_R1
