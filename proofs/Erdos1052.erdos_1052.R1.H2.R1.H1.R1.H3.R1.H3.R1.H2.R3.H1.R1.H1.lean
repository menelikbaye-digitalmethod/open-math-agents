import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R3_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R3.H1.R1.H1: 2 ^ k + 1 divides 2 ^ a + 1 and has three prime factors congruent to 2 mod 3 for each listed k

namespace OMA.P_Erdos1052_threeprimes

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

theorem step : ∀ (a : ℕ) (S : Finset ℕ), (∃ k ∈ ({14, 26, 34, 50, 74} : Finset ℕ), a % (2*k) = k) →
    (∀ c : ℕ, c.Prime → c % 3 = 2 → c ∣ 2^a + 1 → c ∈ S) → 3 ≤ S.card := by
  intro a S ⟨k, hk, ha⟩ hS
  have main : ∀ c1 c2 c3 : ℕ, (c1.Prime ∧ c2.Prime ∧ c3.Prime ∧ c1 % 3 = 2 ∧ c2 % 3 = 2 ∧ c3 % 3 = 2 ∧
      c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3 ∧ c1 ∣ 2 ^ k + 1 ∧ c2 ∣ 2 ^ k + 1 ∧ c3 ∣ 2 ^ k + 1) → 3 ≤ S.card := by
    intro c1 c2 c3 ⟨p1, p2, p3, m1, m2, m3, n12, n13, n23, d1, d2, d3⟩
    have s1 := hS c1 p1 m1 (dvd_of k a c1 ha d1)
    have s2 := hS c2 p2 m2 (dvd_of k a c2 ha d2)
    have s3 := hS c3 p3 m3 (dvd_of k a c3 ha d3)
    have hsub : ({c1, c2, c3} : Finset ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h <;> rw [h] <;> assumption
    have hc : ({c1, c2, c3} : Finset ℕ).card = 3 :=
      Finset.card_eq_three.mpr ⟨c1, c2, c3, n12, n13, n23, rfl⟩
    calc 3 = ({c1, c2, c3} : Finset ℕ).card := hc.symm
      _ ≤ S.card := Finset.card_le_card hsub
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with h | h | h | h | h <;> subst h
  exacts [main 5 29 113 (by norm_num), main 5 53 1613 (by norm_num), main 5 137 953 (by norm_num),
    main 5 41 101 (by norm_num), main 5 149 593 (by norm_num)]
end OMA.P_Erdos1052_threeprimes

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R3_H1_R1.H1 :=
  OMA.P_Erdos1052_threeprimes.step
