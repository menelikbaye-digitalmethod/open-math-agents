import OMAReductions.R_oeis_a014573_R1

-- Credit: @jjbaloo2023
-- The remaining case has both 25 and 169 dividing the preimage.

namespace OMA.R_oeis_a014573_R1_H1_R2

lemma totient_four_mul {c : ℕ} (hc : 2 ∣ c) :
    (4 * c).totient = 4 * c.totient := by
  rw [show 4 * c = 2 * (2 * c) by ring,
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two (by omega : 2 ∣ 2 * c),
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two hc]
  ring

lemma totient_twelve_mul {c : ℕ} (h2 : 2 ∣ c) (h3 : 3 ∣ c) :
    (12 * c).totient = 12 * c.totient := by
  rw [show 12 * c = 2 * (2 * (3 * c)) by ring,
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two (by omega : 2 ∣ 2 * (3 * c)),
    Nat.totient_mul_of_prime_of_dvd Nat.prime_two (by omega : 2 ∣ 3 * c),
    Nat.totient_mul_of_prime_of_dvd Nat.prime_three h3]
  ring

lemma unique_forces_twenty_five {x : ℕ} (hx : 0 < x) (h8 : 8 ∣ x)
    (U : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x) : 25 ∣ x := by
  have h5 : 5 ∣ x := by
    by_contra h5
    obtain ⟨c, hxc⟩ : ∃ c : ℕ, x = 4 * c := ⟨x / 4, by omega⟩
    have hc2 : 2 ∣ c := by omega
    have hc5 : ¬ 5 ∣ c := by
      intro h
      apply h5
      rw [hxc]
      exact dvd_mul_of_dvd_right h 4
    have hφ : (5 * c).totient = x.totient := by
      rw [hxc, Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) hc5,
        totient_four_mul hc2]
    have heq := U (5 * c) (by omega) hφ
    omega
  obtain ⟨c, hxc⟩ := h5
  by_contra h25
  have hc5 : ¬ 5 ∣ c := by
    intro h
    apply h25
    rw [hxc]
    simpa using Nat.mul_dvd_mul_left 5 h
  have hc2 : 2 ∣ c := by omega
  have hφ : (4 * c).totient = x.totient := by
    rw [hxc, totient_four_mul hc2,
      Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 5) hc5]
  have heq := U (4 * c) (by omega) hφ
  omega

lemma unique_forces_one_sixty_nine {x : ℕ} (hx : 0 < x) (h8 : 8 ∣ x) (h9 : 9 ∣ x)
    (U : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x) : 169 ∣ x := by
  have h13 : 13 ∣ x := by
    by_contra h13
    obtain ⟨c, hxc⟩ : ∃ c : ℕ, x = 12 * c := ⟨x / 12, by omega⟩
    have hc2 : 2 ∣ c := by omega
    have hc3 : 3 ∣ c := by omega
    have hc13 : ¬ 13 ∣ c := by
      intro h
      apply h13
      rw [hxc]
      exact dvd_mul_of_dvd_right h 12
    have hφ : (13 * c).totient = x.totient := by
      rw [hxc, Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 13) hc13,
        totient_twelve_mul hc2 hc3]
    have heq := U (13 * c) (by omega) hφ
    omega
  obtain ⟨c, hxc⟩ := h13
  by_contra h169
  have hc13 : ¬ 13 ∣ c := by
    intro h
    apply h169
    rw [hxc]
    simpa using Nat.mul_dvd_mul_left 13 h
  have hc2 : 2 ∣ c := by omega
  have hc3 : 3 ∣ c := by omega
  have hφ : (12 * c).totient = x.totient := by
    rw [hxc, totient_twelve_mul hc2 hc3,
      Nat.totient_mul_of_prime_of_not_dvd (by norm_num : Nat.Prime 13) hc13]
  have heq := U (12 * c) (by omega) hφ
  omega

lemma partner_unless_forced_squares (x : ℕ) (hx : 0 < x) (h8 : 8 ∣ x) (h9 : 9 ∣ x)
    (hcut : ¬ 25 ∣ x ∨ ¬ 169 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  by_contra h
  have U : ∀ y : ℕ, 0 < y → y.totient = x.totient → y = x := by
    intro y hy hφ
    by_contra hne
    exact h ⟨y, hy, hne, hφ⟩
  rcases hcut with h25 | h169
  · exact h25 (unique_forces_twenty_five hx h8 U)
  · exact h169 (unique_forces_one_sixty_nine hx h8 h9 U)

def H1 : Prop := ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → 8 ∣ x → 25 ∣ x → 169 ∣ x →
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

def H2 : Prop := ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → 8 ∣ x →
    (¬ 25 ∣ x ∨ ¬ 169 ∣ x) →
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

theorem main : H1 → H2 → OMA.R_oeis_a014573_R1.H1 := by
  intro h1 h2 x hx hd h8
  by_cases h25 : 25 ∣ x
  · by_cases h169 : 169 ∣ x
    · exact h1 x hx hd h8 h25 h169
    · exact h2 x hx hd h8 (Or.inr h169)
  · exact h2 x hx hd h8 (Or.inl h25)

theorem proved_H2 : H2 := by
  intro x hx hd h8 hcut
  exact partner_unless_forced_squares x hx h8 ((by norm_num : 9 ∣ (1806 : ℕ) ^ 2).trans hd) hcut

end OMA.R_oeis_a014573_R1_H1_R2
