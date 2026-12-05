import OMAReductions.R_oeis_a083339_R1

-- Reduction oeis-a083339.R1.H2.R1 of step oeis-a083339.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a083339_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 9 ≤ k → k % 6 = 3 →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 5 ∧ q + r = 2 * k

def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 6 = 1 → ¬ k.Prime → ¬ (2 * k - 3).Prime →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 1 ∧ r % 6 = 1 ∧ q + r = 2 * k

def H3 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 6 = 5 → ¬ k.Prime → ¬ (2 * k - 3).Prime →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 6 = 5 ∧ r % 6 = 5 ∧ q + r = 2 * k

theorem main : H1 → H2 → H3 → OMA.R_oeis_a083339_R1.H2 := by
  intro h1 h2 h3 m hm hmod
  let k := m / 2
  have hk : 3 ≤ k := by omega
  have hmk : 2 * k = m := by omega
  by_cases hp : k.Prime
  · exact ⟨k, k, hp, hp, by omega⟩
  by_cases hp3 : (2 * k - 3).Prime
  · exact ⟨3, 2 * k - 3, by decide, hp3, by omega⟩
  have hres : k % 6 = 3 ∨ k % 6 = 1 ∨ k % 6 = 5 := by omega
  obtain ⟨q, r, hq, hr, hsum⟩ :
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 2 * k := by
    rcases hres with hk3 | hk1 | hk5
    · have hk9 : 9 ≤ k := by
        have hne : k ≠ 3 := by
          intro heq
          exact hp (heq.symm ▸ (by decide : Nat.Prime 3))
        omega
      obtain ⟨q, r, hq, hr, _, _, hsum⟩ := h1 k hk9 hk3
      exact ⟨q, r, hq, hr, hsum⟩
    · obtain ⟨q, r, hq, hr, _, _, hsum⟩ := h2 k hk hk1 hp hp3
      exact ⟨q, r, hq, hr, hsum⟩
    · obtain ⟨q, r, hq, hr, _, _, hsum⟩ := h3 k hk hk5 hp hp3
      exact ⟨q, r, hq, hr, hsum⟩
  exact ⟨q, r, hq, hr, hsum.trans hmk⟩

end OMA.R_oeis_a083339_R1_H2_R1
