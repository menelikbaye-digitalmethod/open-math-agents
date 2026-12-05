import OMAReductions.R_oeis_a196660_R1

-- Reduction oeis-a196660.R1.H2.R2 of step oeis-a196660.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a196660_R1_H2_R2

/-- For odd moduli, bound the first prime in the class `-1` modulo `2 * n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1001 < n → Odd n →
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n

/-- For the remaining even moduli with composite `n - 1`, a first prime suffices. -/
def H2 : Prop :=
  ∀ n : ℕ, 1001 < n → Even n → (4 ∣ n ∨ n ≤ 2002) → ¬ Nat.Prime (n - 1) →
    ∃ p : ℕ, Nat.Prime p ∧ n ∣ p + 1 ∧ p < n * n

/-- When `n - 1` is prime, bound the second prime in the class `-1` modulo `n`. -/
def H3 : Prop :=
  ∀ n : ℕ, 1001 < n → Nat.Prime (n - 1) →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n ∣ p + 1 ∧ n ∣ q + 1 ∧
      p < q ∧ q < n * n

private theorem witness_of_prime {n p : ℕ} (hn : 0 < n) (hp : Nat.Prime p)
    (hdiv : n ∣ p + 1) (hne : p ≠ n - 1) (hbound : p < n * n) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (k * n + (n - 1)) := by
  obtain ⟨j, hj⟩ := hdiv
  have hjpos : 0 < j := by
    by_contra! h
    have hjzero : j = 0 := by omega
    simp [hjzero] at hj
  have hjgt : 1 < j := by
    by_contra! h
    have hjone : j = 1 := by omega
    simp [hjone] at hj
    omega
  have hjle : j ≤ n :=
    Nat.le_of_mul_le_mul_left (show n * j ≤ n * n by omega) hn
  have hmul : n * j = (j - 1) * n + n := by
    calc
      n * j = n * ((j - 1) + 1) := by congr 1; omega
      _ = (j - 1) * n + n := by rw [Nat.mul_succ, Nat.mul_comm n (j - 1)]
  have heq : (j - 1) * n + (n - 1) = p := by omega
  exact ⟨j - 1, by omega, by omega, heq ▸ hp⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a196660_R1.H2 := by
  intro h1 h2 h3 n _ hn
  have hnpos : 0 < n := by omega
  by_cases hodd : Odd n
  · obtain ⟨p, hp, hdiv, hbound⟩ := h1 n hn hodd
    have hlower : 2 * n ≤ p + 1 := Nat.le_of_dvd (by omega) hdiv
    have hdiv' : n ∣ p + 1 :=
      dvd_trans ⟨2, Nat.mul_comm 2 n⟩ hdiv
    exact witness_of_prime hnpos hp hdiv' (by omega) hbound
  have heven : Even n := by
    rw [Nat.odd_iff] at hodd
    exact Nat.even_iff.mpr (by omega)
  by_cases hprime : Nat.Prime (n - 1)
  · obtain ⟨p, q, _, hq, hpdiv, hqdiv, hpq, hqbound⟩ := h3 n hn hprime
    have hlower : n ≤ p + 1 := Nat.le_of_dvd (by omega) hpdiv
    exact witness_of_prime hnpos hq hqdiv (by omega) hqbound
  by_cases hremaining : 4 ∣ n ∨ n ≤ 2002
  · obtain ⟨p, hp, hdiv, hbound⟩ := h2 n hn heven hremaining hprime
    exact witness_of_prime hnpos hp hdiv (by rintro rfl; exact hprime hp) hbound
  · have hmod := Nat.even_iff.mp heven
    have hlarge : 1001 < n / 2 := by omega
    have hhalfOdd : Odd (n / 2) := by
      have hndiv : n % 4 ≠ 0 := by
        intro h
        exact hremaining (Or.inl (Nat.dvd_iff_mod_eq_zero.mpr h))
      exact Nat.odd_iff.mpr (by omega)
    obtain ⟨p, hp, hdiv, hbound⟩ := h1 (n / 2) hlarge hhalfOdd
    have hnEq : 2 * (n / 2) = n := by omega
    rw [hnEq] at hdiv
    have hsquare : (n / 2) * (n / 2) ≤ n * n :=
      Nat.mul_le_mul (by omega) (by omega)
    exact witness_of_prime hnpos hp hdiv (by rintro rfl; exact hprime hp)
      (lt_of_lt_of_le hbound hsquare)

end OMA.R_oeis_a196660_R1_H2_R2
