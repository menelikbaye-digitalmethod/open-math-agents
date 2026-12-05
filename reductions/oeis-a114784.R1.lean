import OMAStatements.S_oeis_a114784

/-!
# Reduction of A114784 (the two exceptions and `n = 2`)

`prefixed k p` is `k` digits `2` followed by `p`. For `n = 1` (`p = 2`) it is even and larger
than `2`; for `n = 3` (`p = 5`) it is `5 (4R + 1)` with `R = (10^k - 1)/9 ≥ 1`, so neither is
ever prime. For `n = 2`, `23` is prime. What is left is existence for `n ≥ 4`, where `prime n`
is a prime other than `3`, split by `prime n mod 3`.
-/

namespace OMA.R_oeis_a114784_R1

open OMA.S_oeis_a114784

/-- `n ≥ 4` with `prime n ≡ 1 (mod 3)`. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → prime n % 3 = 1 → HasPrime n

/-- `n ≥ 4` with `prime n ≡ 2 (mod 3)`. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → prime n % 3 = 2 → HasPrime n

theorem rep_pos (k : ℕ) (hk : 1 ≤ k) : 1 ≤ (10 ^ k - 1) / 9 := by
  have : 10 ≤ 10 ^ k := by
    calc 10 = 10 ^ 1 := by norm_num
      _ ≤ 10 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  omega

theorem not_one : ¬ HasPrime 1 := by
  rintro ⟨k, hk, hp⟩
  have h2 : prime 1 = 2 := by simp [prime, Nat.nth_prime_zero_eq_two]
  rw [h2] at hp
  unfold prefixed at hp
  rw [Nat.digits_of_lt 10 2 (by norm_num) (by norm_num)] at hp
  have hR := rep_pos k hk
  set R := (10 ^ k - 1) / 9
  simp only [List.length_singleton, pow_one] at hp
  rcases hp.eq_two_or_odd' with h | h
  · omega
  · have : Even (2 * R * 10 + 2) := ⟨R * 10 + 1, by ring⟩
    exact (Nat.not_even_iff_odd.mpr h) this

theorem not_three : ¬ HasPrime 3 := by
  rintro ⟨k, hk, hp⟩
  have h5 : prime 3 = 5 := by simp [prime, Nat.nth_prime_two_eq_five]
  rw [h5] at hp
  unfold prefixed at hp
  rw [Nat.digits_of_lt 10 5 (by norm_num) (by norm_num)] at hp
  have hR := rep_pos k hk
  set R := (10 ^ k - 1) / 9
  simp only [List.length_singleton, pow_one] at hp
  have he : 2 * R * 10 + 5 = 5 * (4 * R + 1) := by ring
  rw [he] at hp
  exact Nat.not_prime_mul (by norm_num) (by omega) hp

theorem two : HasPrime 2 := by
  refine ⟨1, le_rfl, ?_⟩
  have h3 : prime 2 = 3 := by simp [prime, Nat.nth_prime_one_eq_three]
  rw [h3]
  unfold prefixed
  rw [Nat.digits_of_lt 10 3 (by norm_num) (by norm_num)]
  norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a114784.main := by
  intro h1 h2 n hn
  constructor
  · intro h
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · subst h'; exact not_one h
    · subst h'; exact not_three h
  · rintro ⟨hn1, hn3⟩
    by_cases hn2 : n = 2
    · subst hn2; exact two
    have h4 : 4 ≤ n := by omega
    have hpr : (prime n).Prime := Nat.prime_nth_prime (n - 1)
    have hne : prime n ≠ 3 := by
      intro h
      have : Nat.nth Nat.Prime (n - 1) = Nat.nth Nat.Prime 1 := by
        rw [Nat.nth_prime_one_eq_three]; exact h
      have := Nat.nth_injective Nat.infinite_setOfPred_prime this
      omega
    have h0 : prime n % 3 ≠ 0 := by
      intro h
      have h3 : 3 ∣ prime n := Nat.dvd_of_mod_eq_zero h
      exact hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp h3).symm
    have : prime n % 3 = 1 ∨ prime n % 3 = 2 := by omega
    rcases this with h | h
    · exact h1 n h4 h
    · exact h2 n h4 h

end OMA.R_oeis_a114784_R1
