import OMAReductions.R_oeis_a092938_R1_H2_R1

-- Reduction oeis-a092938.R1.H2.R1.H2.R1 of step oeis-a092938.R1.H2.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a092938_R1_H2_R1_H2_R1

/-- Verificación finita mediante un sumando primo acotado. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 23999 < q → q ≤ 2000000000000000000 → q % 6 = 5 →
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ 9781 ∧ p + r = 2 * q

/-- En la cola que supera el cribado, los dos sumandos se buscan en la clase 5 módulo 6. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 2000000000000000000 < q → q % 6 = 5 →
    (∀ p : ℕ, p.Prime → p ≤ 9781 → ¬ (2 * q - p).Prime) →
    ∃ a b : ℕ, a < b ∧ q = 3 * (a + b) + 5 ∧
      (6 * a + 5).Prime ∧ (6 * b + 5).Prime

theorem main : H1 → H2 → OMA.R_oeis_a092938_R1_H2_R1.H2 := by
  intro hFinite hTail q hq hLower hMod
  by_cases hUpper : q ≤ 2000000000000000000
  · obtain ⟨p, r, hp, hr, hSmall, hSum⟩ := hFinite q hq hLower hUpper hMod
    refine ⟨p, hp, by omega, ?_⟩
    have hComplement : 2 * q - p = r := by omega
    rw [hComplement]
    exact hr
  · by_cases hWitness : ∃ p : ℕ, p.Prime ∧ p ≤ 9781 ∧ (2 * q - p).Prime
    · obtain ⟨p, hp, hSmall, hComplement⟩ := hWitness
      exact ⟨p, hp, by omega, hComplement⟩
    · have hSieved : ∀ p : ℕ, p.Prime → p ≤ 9781 → ¬ (2 * q - p).Prime := by
        intro p hp hSmall hComplement
        exact hWitness ⟨p, hp, hSmall, hComplement⟩
      obtain ⟨a, b, hab, hMidpoint, ha, hb⟩ := hTail q hq (by omega) hMod hSieved
      refine ⟨6 * a + 5, ha, by omega, ?_⟩
      have hComplement : 2 * q - (6 * a + 5) = 6 * b + 5 := by omega
      rw [hComplement]
      exact hb

end OMA.R_oeis_a092938_R1_H2_R1_H2_R1
