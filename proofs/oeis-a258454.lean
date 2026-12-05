import OMAStatements.S_oeis_a258454

/-!
# A258454: the conjecture "a prime p has φ(p) = 2 φ(p-2) iff p is a Fermat prime" is false

Counterexample: p = 83623937, which is prime, while p - 2 = 3 · 5 · 17 · 353 · 929 has
φ(p - 2) = (p - 1) / 2. It is not of the form 2^(2^k) + 1, since 11 divides p - 1.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a258454.main) := by
  intro h
  have hp : Nat.Prime 83623937 := by norm_num
  obtain ⟨k, hk⟩ := (h _ hp).1 (by
    rw [Nat.totient_prime hp, show 83623937 - 2 = 3 * (5 * (17 * (353 * 929))) by norm_num]
    repeat rw [Nat.totient_mul (by norm_num)]
    repeat rw [Nat.totient_prime (by norm_num)])
  have : 11 ∣ 2 ^ 2 ^ k := ⟨7602176, by omega⟩
  exact absurd (Nat.Prime.dvd_of_dvd_pow (by norm_num) this) (by norm_num)
