import OMAReductions.R_oeis_a111677_R1

-- Reduction oeis-a111677.R1.H2.R1 of step oeis-a111677.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a111677_R1_H2_R1

open OMA.S_oeis_a111677 (concat)

/-- For a composite residue, bound the least prime in the decimal progression. -/
def H1 : Prop :=
  ∀ m : ℕ, (m % 10 = 3 ∨ m % 10 = 7) → ¬ m.Prime →
    let q := 10 ^ (Nat.digits 10 m).length
    ∃ p : ℕ, p.Prime ∧ p % q = m ∧ p < m * q

/-- For a prime residue, bound the second prime in the decimal progression. -/
def H2 : Prop :=
  ∀ m : ℕ, (m % 10 = 3 ∨ m % 10 = 7) → m.Prime →
    let q := 10 ^ (Nat.digits 10 m).length
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ % q = m ∧ p₂ % q = m ∧
      p₁ < p₂ ∧ p₂ < m * q

theorem main : H1 → H2 → OMA.R_oeis_a111677_R1.H2 := by
  intro h1 h2
  change ∀ n : ℕ, 2 ≤ n → (n % 5 = 2 ∨ n % 5 = 4) →
    ∃ k : ℕ, 1 ≤ k ∧ k < 2 * n - 1 ∧ (concat k (2 * n - 1)).Prime
  intro n hn hnmod
  let m := 2 * n - 1
  let q := 10 ^ (Nat.digits 10 m).length
  have hm : m % 10 = 3 ∨ m % 10 = 7 := by
    dsimp [m]
    omega
  obtain ⟨p, hp, hmod, hmp, hbound⟩ :
      ∃ p : ℕ, p.Prime ∧ p % q = m ∧ m < p ∧ p < m * q := by
    by_cases hprime : m.Prime
    · obtain ⟨p₁, p₂, _, hp₂, hmod₁, hmod₂, hlt, hb⟩ := h2 m hm hprime
      have hm₁ : m ≤ p₁ := hmod₁ ▸ Nat.mod_le p₁ q
      exact ⟨p₂, hp₂, hmod₂, lt_of_le_of_lt hm₁ hlt, hb⟩
    · obtain ⟨p, hp, hmod, hb⟩ := h1 m hm hprime
      have hle : m ≤ p := hmod ▸ Nat.mod_le p q
      have hne : m ≠ p := fun he => hprime (he.symm ▸ hp)
      exact ⟨p, hp, hmod, lt_of_le_of_ne hle hne, hb⟩
  have hq : 0 < q := by
    dsimp [q]
    positivity
  have hdecomp : m + p / q * q = p := by
    simpa only [hmod] using Nat.mod_add_div' p q
  refine ⟨p / q, ?_, (Nat.div_lt_iff_lt_mul hq).2 hbound, ?_⟩
  · by_contra hk
    have hz : p / q = 0 := Nat.eq_zero_of_not_pos hk
    simp [hz] at hdecomp
    omega
  · change (p / q * q + m).Prime
    rwa [Nat.add_comm, hdecomp]

end OMA.R_oeis_a111677_R1_H2_R1
