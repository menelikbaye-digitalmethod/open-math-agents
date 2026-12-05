import OMAReductions.R_oeis_a233150_R1

-- Reduction oeis-a233150.R1.H1.R1 of step oeis-a233150.R1.H1
-- Credit: @Alewawa

namespace OMA.R_oeis_a233150_R1_H1_R1

open OMA.S_oeis_a233150 (prime)

/-- Prime shifts for even indices on which the second and third indexed primes
both give multiples of seven. -/
def H1 : Prop :=
  ∀ t : ℕ, ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧
    Nat.count Nat.Prime p < 6 * t + 9 ∧
    (2 ^ (6 * t + 9 - Nat.count Nat.Prime p) + p).Prime

/-- Prime shifts off that progression when the two small-index candidates are
composite. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → Even n → ¬ (7 ∣ 2 ^ (n - 3) + 5) →
    ¬ (2 ^ (n - 2) + 3).Prime → ¬ (2 ^ (n - 3) + 5).Prime →
    ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ Nat.count Nat.Prime p < n - 1 ∧
      (2 ^ (n - 1 - Nat.count Nat.Prime p) + p).Prime

private theorem seven_dvd_pow_add_five (r : ℕ) :
    7 ∣ 2 ^ r + 5 ↔ r % 3 = 1 := by
  have hbase : (2 ^ 3 : ℕ) ≡ 1 [MOD 7] := by decide
  have hpow : (2 ^ r : ℕ) ≡ 2 ^ (r % 3) [MOD 7] := by
    calc
      (2 ^ r : ℕ) = (2 ^ 3) ^ (r / 3) * 2 ^ (r % 3) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      _ ≡ 1 ^ (r / 3) * 2 ^ (r % 3) [MOD 7] :=
        (hbase.pow _).mul (Nat.ModEq.refl _)
      _ = 2 ^ (r % 3) := by simp
  have hadd : (2 ^ r + 5) % 7 = (2 ^ (r % 3) + 5) % 7 :=
    hpow.add (Nat.ModEq.refl 5)
  rw [Nat.dvd_iff_mod_eq_zero, hadd]
  have hr : r % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases r % 3 <;> norm_num

private theorem witness_of_count {n p : ℕ} (hp : p.Prime)
    (hc : Nat.count Nat.Prime p < n - 1)
    (hs : (2 ^ (n - 1 - Nat.count Nat.Prime p) + p).Prime) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (2 ^ k + prime m).Prime := by
  refine ⟨n - 1 - Nat.count Nat.Prime p, Nat.count Nat.Prime p + 1,
    by omega, by omega, by omega, ?_⟩
  simpa [prime, Nat.nth_count hp] using hs

theorem main : H1 → H2 → OMA.R_oeis_a233150_R1.H1 := by
  intro h1 h2 n hn he
  by_cases hfour : n = 4
  · subst n
    exact ⟨1, 3, by decide, by decide, by decide, by
      norm_num [prime, Nat.nth_prime_two_eq_five]⟩
  obtain ⟨j, hj⟩ := he
  have hn6 : 6 ≤ n := by omega
  by_cases hseven : 7 ∣ 2 ^ (n - 3) + 5
  · have hr := (seven_dvd_pow_add_five (n - 3)).mp hseven
    obtain ⟨p, hp, _, hc, hs⟩ := h1 ((n - 10) / 6)
    have hsub : n - 1 = 6 * ((n - 10) / 6) + 9 := by omega
    exact witness_of_count hp (by simpa [hsub] using hc) (by simpa [hsub] using hs)
  · by_cases ht : (2 ^ (n - 2) + 3).Prime
    · exact ⟨n - 2, 2, by omega, by decide, by omega, by
        simpa [prime, Nat.nth_prime_one_eq_three] using ht⟩
    by_cases hf : (2 ^ (n - 3) + 5).Prime
    · exact ⟨n - 3, 3, by omega, by decide, by omega, by
        simpa [prime, Nat.nth_prime_two_eq_five] using hf⟩
    obtain ⟨p, hp, _, hc, hs⟩ := h2 n hn6 ⟨j, hj⟩ hseven ht hf
    exact witness_of_count hp hc hs

end OMA.R_oeis_a233150_R1_H1_R1
