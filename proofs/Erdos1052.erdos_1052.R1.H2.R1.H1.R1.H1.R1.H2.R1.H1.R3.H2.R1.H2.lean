import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R3.H2.R1.H2: 2 ^ k + 1 divides 2 ^ a + 1 when a is an odd multiple of k, and each listed prime divides 2 ^ k + 1

namespace OMA.P_Erdos1052_ordB

-- If a ≡ k (mod 2k) then a is an odd multiple of k, so 2 ^ k + 1 divides 2 ^ a + 1.
lemma dvd_of (k a c : ℕ) (ha : a % (2 * k) = k) (hc : c ∣ 2 ^ k + 1) : c ∣ 2 ^ a + 1 := by
  obtain ⟨j, hj⟩ : ∃ j, a = 2 * k * j + k := ⟨a / (2 * k), by
    have := Nat.div_add_mod a (2 * k)
    rw [ha] at this
    exact this.symm⟩
  have hodd : Odd (2 * j + 1) := ⟨j, rfl⟩
  have h2 := hodd.nat_add_dvd_pow_add_pow (2 ^ k) 1
  have e : k * (2 * j + 1) = 2 * k * j + k := by ring
  rw [one_pow, ← pow_mul, e, ← hj] at h2
  exact hc.trans h2

theorem step : ∀ a : ℕ,
    (a % 12 = 6 → 13 ∣ 2^a+1) ∧ (a % 20 = 10 → 41 ∣ 2^a+1) ∧
    (a % 48 = 24 → 97 ∣ 2^a+1) ∧ (a % 50 = 25 → 251 ∣ 2^a+1) ∧
    (a % 72 = 36 → 433 ∣ 2^a+1) ∧ (a % 100 = 50 → 101 ∣ 2^a+1) := by
  intro a
  exact ⟨fun h => dvd_of 6 a 13 h (by norm_num),
    fun h => dvd_of 10 a 41 h (by norm_num),
    fun h => dvd_of 24 a 97 h (by norm_num),
    fun h => dvd_of 25 a 251 h (by norm_num),
    fun h => dvd_of 36 a 433 h (by norm_num),
    fun h => dvd_of 50 a 101 h (by norm_num)⟩

end OMA.P_Erdos1052_ordB

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3_H2_R1.H2 :=
  OMA.P_Erdos1052_ordB.step
