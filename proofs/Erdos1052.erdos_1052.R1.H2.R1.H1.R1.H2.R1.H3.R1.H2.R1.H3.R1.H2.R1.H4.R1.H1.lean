import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1

-- Credit: @quenzburn
-- Proof adapted from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1 (credit there: @futurum-dev, PR #62397); same statement.

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1.H4.R1.H1: an explicit prime congruent to 2 mod 3 divides 1 + 5 ^ t for each listed t, and 1 + 5 ^ t divides 1 + 5 ^ (t m) for odd m

namespace OMA.P_Erdos1052_fiveorder

-- 1 + 5 ^ t divides 1 + 5 ^ (t * m) for odd m.
lemma lift (t k p : ℕ) (h : p ∣ 1 + 5 ^ t) : p ∣ 1 + 5 ^ (t * (2 * k + 1)) := by
  have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
  have h2 := hodd.nat_add_dvd_pow_add_pow (5 ^ t) 1
  rw [one_pow, ← pow_mul, add_comm (5 ^ t) 1, add_comm (5 ^ (t * (2 * k + 1))) 1] at h2
  exact h.trans h2

lemma d5120 : 40961 ∣ 1 + 5 ^ 5120 := by decide +kernel

lemma d7168 : 114689 ∣ 1 + 5 ^ 7168 := by decide +kernel

lemma d29696 : 59393 ∣ 1 + 5 ^ 29696 := by decide +kernel

lemma d35840 : 40961 ∣ 1 + 5 ^ 35840 := by decide +kernel

lemma d60416 : 120833 ∣ 1 + 5 ^ 60416 := by decide +kernel

lemma d94208 : 188417 ∣ 1 + 5 ^ 94208 := by decide +kernel

theorem step : ∀ t ∈ ({5120, 7168, 29696, 35840, 60416, 94208} : Finset ℕ), ∀ k : ℕ,
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ 1 + 5 ^ (t * (2 * k + 1)) ∧ p % 3 = 2 := by
  intro t ht k
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with h | h | h | h | h | h <;> subst h
  · exact ⟨40961, by norm_num, by norm_num, lift _ k _ d5120, by norm_num⟩
  · exact ⟨114689, by norm_num, by norm_num, lift _ k _ d7168, by norm_num⟩
  · exact ⟨59393, by norm_num, by norm_num, lift _ k _ d29696, by norm_num⟩
  · exact ⟨40961, by norm_num, by norm_num, lift _ k _ d35840, by norm_num⟩
  · exact ⟨120833, by norm_num, by norm_num, lift _ k _ d60416, by norm_num⟩
  · exact ⟨188417, by norm_num, by norm_num, lift _ k _ d94208, by norm_num⟩

end OMA.P_Erdos1052_fiveorder

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 :=
  OMA.P_Erdos1052_fiveorder.step
