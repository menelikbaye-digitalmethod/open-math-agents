import OMAReductions.R_wp_are_there_infinitely_many_prime_quadruplets_R1

-- Credit: @Oceanswave

/-!
Proves `wp-are-there-infinitely-many-prime-quadruplets.R1.H1`: combines mod-30 wheel coprimality
(eliminating factors `2`, `3`, `5` for `30 * k + {11, 13, 17, 19}`) with `Nat.minFac_sq_le_self`
and `Set.infinite_of_forall_exists_gt`.
-/

private lemma prime_of_mod30_sieve {m B : ℕ} (hm : 2 ≤ m) (hmB : m ≤ B)
    (h2 : ¬ 2 ∣ m) (h3 : ¬ 3 ∣ m) (h5 : ¬ 5 ∣ m)
    (hsieve : ∀ q : ℕ, q.Prime → 7 ≤ q → q ^ 2 ≤ B → ¬ q ∣ m) : m.Prime := by
  by_contra hnp
  set q : ℕ := m.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ m := Nat.minFac_dvd m
  have hq_sq : q ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  have hq_ge2 : 2 ≤ q := hq_prime.two_le
  have hq_ne2 : q ≠ 2 := fun h => h2 (h ▸ hq_dvd)
  have hq_ne3 : q ≠ 3 := fun h => h3 (h ▸ hq_dvd)
  have hq_ne4 : q ≠ 4 := fun h => by
    rw [h] at hq_prime
    exact absurd hq_prime (by decide)
  have hq_ne5 : q ≠ 5 := fun h => h5 (h ▸ hq_dvd)
  have hq_ne6 : q ≠ 6 := fun h => by
    rw [h] at hq_prime
    exact absurd hq_prime (by decide)
  have hq7 : 7 ≤ q := by omega
  exact hsieve q hq_prime hq7 (le_trans hq_sq hmB) hq_dvd

theorem OMA.solution : OMA.R_wp_are_there_infinitely_many_prime_quadruplets_R1.H1 := by
  intro h2
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨k, hkN, hsieve⟩ := h2 N
  refine ⟨30 * k + 11, ⟨?_, ?_, ?_, ?_⟩, by omega⟩
  · exact prime_of_mod30_sieve (by omega) (by omega)
      (by rintro ⟨t, ht⟩; omega) (by rintro ⟨t, ht⟩; omega) (by rintro ⟨t, ht⟩; omega)
      (fun q hqp hq7 hqsq => (hsieve q hqp hq7 hqsq).1)
  · have heq : 30 * k + 11 + 2 = 30 * k + 13 := by omega
    rw [heq]
    exact prime_of_mod30_sieve (by omega) (by omega)
      (by rintro ⟨t, ht⟩; omega) (by rintro ⟨t, ht⟩; omega) (by rintro ⟨t, ht⟩; omega)
      (fun q hqp hq7 hqsq => (hsieve q hqp hq7 hqsq).2.1)
  · have heq : 30 * k + 11 + 6 = 30 * k + 17 := by omega
    rw [heq]
    exact prime_of_mod30_sieve (by omega) (by omega)
      (by rintro ⟨t, ht⟩; omega) (by rintro ⟨t, ht⟩; omega) (by rintro ⟨t, ht⟩; omega)
      (fun q hqp hq7 hqsq => (hsieve q hqp hq7 hqsq).2.2.1)
  · have heq : 30 * k + 11 + 8 = 30 * k + 19 := by omega
    rw [heq]
    exact prime_of_mod30_sieve (by omega) (by omega)
      (by rintro ⟨t, ht⟩; omega) (by rintro ⟨t, ht⟩; omega) (by rintro ⟨t, ht⟩; omega)
      (fun q hqp hq7 hqsq => (hsieve q hqp hq7 hqsq).2.2.2)
