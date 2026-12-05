import OMAReductions.R_oeis_a387947_R1_H2_R1

-- Reduction oeis-a387947.R1.H2.R1.H1.R2 of step oeis-a387947.R1.H2.R1.H1
-- Credit: @Alewawa

namespace OMA.R_oeis_a387947_R1_H2_R1_H1_R2

/-- A sum of two primes from the progression 5 modulo 6. -/
def H1 : Prop :=
  ∀ k : ℕ, 9 ≤ k → (6 * k + 1).Prime →
    ¬ (12 * k + 1).Prime → ¬ (12 * k - 1).Prime →
    ∃ a : ℕ, 1 ≤ a ∧ a < k ∧
      (6 * a + 5).Prime ∧ (6 * (2 * k - 1 - a) + 5).Prime

/-- A sum using one prime from each reduced residue class modulo 6. -/
def H2 : Prop :=
  ∀ k : ℕ, 8 ≤ k → (6 * k + 5).Prime →
    ¬ (12 * k + 7).Prime → ¬ (12 * k + 5).Prime →
    ∃ a : ℕ, 2 ≤ a ∧ a ≤ 2 * k ∧
      (6 * a + 1).Prime ∧ (6 * (2 * k + 1 - a) + 5).Prime

theorem main : H1 → H2 → OMA.R_oeis_a387947_R1_H2_R1.H1 := by
  intro h₁ h₂ p hp hp₂ hlarge
  have hn₂ : ¬ 2 ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  have hn₃ : ¬ 3 ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  let k := p / 6
  have hpform : p = 6 * k + 1 ∨ p = 6 * k + 5 := by
    dsimp [k]
    omega
  rcases hpform with hp₁ | hp₅
  · by_cases h₃ : (12 * k + 1).Prime
    · exact ⟨12 * k + 1, 3, h₃, by decide, by omega, by omega⟩
    by_cases h₅ : (12 * k - 1).Prime
    · exact ⟨12 * k - 1, 5, h₅, by decide, by omega, by omega⟩
    have hpk : (6 * k + 1).Prime := hp₁ ▸ hp
    obtain ⟨a, _, ha, hs, hr⟩ := h₁ k (by omega) hpk h₃ h₅
    exact ⟨6 * (2 * k - 1 - a) + 5, 6 * a + 5, hr, hs, by omega, by omega⟩
  · by_cases h₅ : (12 * k + 7).Prime
    · exact ⟨12 * k + 7, 5, h₅, by decide, by omega, by omega⟩
    by_cases h₇ : (12 * k + 5).Prime
    · exact ⟨12 * k + 5, 7, h₇, by decide, by omega, by omega⟩
    have hpk : (6 * k + 5).Prime := hp₅ ▸ hp
    obtain ⟨a, _, ha, hx, hy⟩ := h₂ k (by omega) hpk h₅ h₇
    let x := 6 * a + 1
    let y := 6 * (2 * k + 1 - a) + 5
    have hsum : x + y = 2 * p + 2 := by
      dsimp [x, y]
      omega
    have hne : x ≠ y := by
      dsimp [x, y]
      omega
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · exact ⟨y, x, hy, hx, hxy, (Nat.add_comm y x).trans hsum⟩
    · exact ⟨x, y, hx, hy, hyx, hsum⟩

end OMA.R_oeis_a387947_R1_H2_R1_H1_R2
