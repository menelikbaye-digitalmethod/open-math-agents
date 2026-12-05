import OMAReductions.R_oeis_a187714_R1

-- Reduction oeis-a187714.R1.H1.R1 of step oeis-a187714.R1.H1
-- Credit: @Alewawa

namespace OMA.R_oeis_a187714_R1_H1_R1

/-- For square multipliers, search the remaining odd exponents. -/
def H1 : Prop :=
  ∀ u : ℕ, (6 * u + 3) ^ 2 < 7148695169714208807 →
    ¬ Nat.Prime ((6 * u + 3) ^ 2 * 2 - 1) →
    ¬ Nat.Prime ((6 * u + 3) ^ 2 * 8 - 1) →
    ∃ j : ℕ, 2 ≤ j ∧ Nat.Prime (2 * ((6 * u + 3) * 2 ^ j) ^ 2 - 1)

/-- For nonsquare multipliers, search after the first three exponents. -/
def H2 : Prop :=
  ∀ t : ℕ, t < 595724597476184067 →
    (∀ a : ℕ, 12 * t + 9 ≠ a ^ 2) →
    (∀ k : ℕ, 1 ≤ k → k ≤ 3 → ¬ Nat.Prime ((12 * t + 9) * 2 ^ k - 1)) →
    ∃ k : ℕ, 4 ≤ k ∧ Nat.Prime ((12 * t + 9) * 2 ^ k - 1)

theorem main : H1 → H2 → OMA.R_oeis_a187714_R1.H1 := by
  intro h1 h2 m hm h3 h4 hR
  have hsmall (k : ℕ) (hk : 1 ≤ k) (_ : k ≤ 3) :
      ¬ Nat.Prime (m * 2 ^ k - 1) :=
    (hR.2 k hk).2
  by_cases hs : ∃ a : ℕ, m = a ^ 2
  · obtain ⟨a, ha⟩ := hs
    have ha3 : 3 ∣ a := by
      have h : 3 ∣ a * a := by simpa only [ha, pow_two] using h3
      exact (Nat.prime_three.dvd_mul.mp h).elim id id
    have haOdd : a % 2 = 1 := by
      have hmOdd := Nat.odd_iff.mp hR.1
      by_contra h
      have haEven : a % 2 = 0 := by omega
      have hmEven : m % 2 = 0 := by
        rw [ha, pow_two, Nat.mul_mod, haEven]
      omega
    have haMod3 := Nat.mod_eq_zero_of_dvd ha3
    have hform : a = 6 * (a / 6) + 3 := by omega
    have hr : m = (6 * (a / 6) + 3) ^ 2 := by rw [← hform, ha]
    have hfirst := hsmall 1 (by decide) (by decide)
    have hthird := hsmall 3 (by decide) (by decide)
    rw [hr] at hfirst hthird
    obtain ⟨j, _, hp⟩ := h1 (a / 6) (hr ▸ hm) hfirst hthird
    have heq : m * 2 ^ (j * 2 + 1) = 2 * ((6 * (a / 6) + 3) * 2 ^ j) ^ 2 := by
      rw [hr, pow_add, pow_mul, pow_one, mul_pow]
      ac_rfl
    exact (hR.2 (j * 2 + 1) (by omega)).2 (by rwa [heq])
  · have hmMod3 := Nat.mod_eq_zero_of_dvd h3
    have hr : m = 12 * (m / 12) + 9 := by omega
    have hns : ∀ a : ℕ, 12 * (m / 12) + 9 ≠ a ^ 2 := by
      intro a h
      exact hs ⟨a, hr.trans h⟩
    obtain ⟨k, hk, hp⟩ := h2 (m / 12) (by omega) hns (by simpa only [← hr] using hsmall)
    exact (hR.2 k (by omega)).2 (by simpa only [← hr] using hp)

end OMA.R_oeis_a187714_R1_H1_R1
