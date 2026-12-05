import FormalConjectures.Wikipedia.ThabitNumber

/-! Thabit ibn Qurra amicable rule: substitute n = k + 2 and 2 ^ k = u + 1, then compute sigma
  multiplicatively; coprimality with 2 ^ (k + 2) comes from oddness via omega. -/

open ArithmeticFunction ThabitNumber

theorem OMA.solution : type_of% @ThabitNumber.thabit_amicable_rule := by
  intro n hn hp hq hr
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨u, hu⟩ : ∃ u, 2 ^ k = u + 1 := ⟨_, (Nat.succ_pred_eq_of_pos k.two_pow_pos).symm⟩
  have e : 2 ^ (k + 2) = 4 * u + 4 := by rw [pow_add, hu]; ring
  have s {a x : ℕ} (hx : x.Prime) (h : a.Coprime x) : sigma 1 (a * x) = sigma 1 a * (x + 1) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime h, sigma_one_apply x, hx.sum_divisors]
  have c {x} (h : ¬2 ∣ x) : (2 ^ (k + 2)).Coprime x :=
    (Nat.prime_two.coprime_iff_not_dvd.2 h).pow_left _
  have t : sigma 1 (2 ^ (k + 2)) = 8 * u + 7 := by
    rw [sigma_one_apply_prime_pow Nat.prime_two, Nat.geomSum_eq le_rfl, pow_succ, e]; omega
  have a : thabitNumber (k + 2 - 1) = 6 * u + 5 := by simp [thabitNumber, pow_succ, hu]; omega
  have b : thabitNumber (k + 2) = 12 * u + 11 := by simp [thabitNumber, pow_succ, hu]; omega
  have d : 9 * 2 ^ (2 * (k + 2) - 1) - 1 = 72 * u ^ 2 + 144 * u + 71 := by
    rw [show 2 * (k + 2) - 1 = k + k + 3 by omega, pow_add, pow_add, hu]; ring_nf; omega
  rw [a] at hp ⊢; rw [b] at hq ⊢; rw [d] at hr ⊢
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [s hq ((c (by omega)).mul_left ((Nat.coprime_primes hp hq).2 (by omega))),
      s hp (c (by omega)), t, e]
    ring
  · rw [s hr (c (by omega)), t, e]
    ring
  · rw [e] at h
    nlinarith
