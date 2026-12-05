import OMAReductions.R_OeisA105020_conjecture_R1

/-! Reduction OeisA105020.conjecture.R1.H2.R1 via the two prime progressions modulo six. -/
-- Credit: @Alewawa

namespace OMA.R_OeisA105020_conjecture_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ¬ (12 * k + 1).Prime →
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ (6 * a + 7).Prime ∧ (6 * b + 11).Prime

def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ¬ (6 * k + 1).Prime → ¬ (12 * k - 1).Prime →
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime

def H3 : Prop :=
  ∀ k : ℕ, ¬ (6 * k + 5).Prime → ¬ (12 * k + 7).Prime → ¬ (12 * k + 5).Prime →
    ∃ a b : ℕ, a + b + 2 = 2 * k ∧ a < b ∧ (6 * a + 11).Prime ∧ (6 * b + 11).Prime

theorem main : H1 → H2 → H3 → OMA.R_OeisA105020_conjecture_R1.H2 := by
  intro hmixed hones hfives
  unfold OMA.R_OeisA105020_conjecture_R1.H2
  intro m hm
  have primeThree : (3 : ℕ).Prime := by decide
  have primeFive : (5 : ℕ).Prime := by decide
  obtain ⟨k, hk⟩ : ∃ k : ℕ, m = 3 * k + m % 3 := ⟨m / 3, by omega⟩
  have hcases : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hcases with h | h | h
  · have hkpos : 0 < k := by omega
    by_cases hd : (6 * k + 1).Prime
    · exact ⟨6 * k + 1, 6 * k + 1, hd, hd, by omega⟩
    by_cases hp : (12 * k - 1).Prime
    · exact ⟨3, 12 * k - 1, primeThree, hp, by omega⟩
    obtain ⟨a, b, hab, _, ha, hb⟩ := hones k hkpos hd hp
    exact ⟨6 * a + 7, 6 * b + 7, ha, hb, by omega⟩
  · by_cases hz : k = 0
    · exact ⟨3, 3, primeThree, primeThree, by omega⟩
    by_cases hp : (12 * k + 1).Prime
    · exact ⟨5, 12 * k + 1, primeFive, hp, by omega⟩
    obtain ⟨a, b, hab, ha, hb⟩ := hmixed k (by omega) hp
    exact ⟨6 * a + 7, 6 * b + 11, ha, hb, by omega⟩
  · by_cases hd : (6 * k + 5).Prime
    · exact ⟨6 * k + 5, 6 * k + 5, hd, hd, by omega⟩
    by_cases hp : (12 * k + 7).Prime
    · exact ⟨3, 12 * k + 7, primeThree, hp, by omega⟩
    by_cases hq : (12 * k + 5).Prime
    · exact ⟨5, 12 * k + 5, primeFive, hq, by omega⟩
    obtain ⟨a, b, hab, _, ha, hb⟩ := hfives k hd hp hq
    exact ⟨6 * a + 11, 6 * b + 11, ha, hb, by omega⟩

end OMA.R_OeisA105020_conjecture_R1_H2_R1
