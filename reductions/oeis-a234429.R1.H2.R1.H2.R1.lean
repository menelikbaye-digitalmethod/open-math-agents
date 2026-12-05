import OMAReductions.R_oeis_a234429_R1_H2_R1

-- Reduction oeis-a234429.R1.H2.R1.H2.R1 of step oeis-a234429.R1.H2.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a234429_R1_H2_R1_H2_R1

open OMA.S_oeis_a234429

/-- Each interval of two consecutive admissible values contains an attained value. -/
def H1 : Prop :=
  ∀ m : ℕ, 112 ≤ m → m % 9 = 4 →
    ∃ s : ℕ, m ≤ s ∧ s ≤ m + 9 ∧ s % 9 = 4 ∧ IsTerm s

/-- Two attained admissible values at distance 18 admit an attained value between them. -/
def H2 : Prop :=
  ∀ m : ℕ, 112 ≤ m → m % 9 = 4 → IsTerm m → IsTerm (m + 18) →
    ∃ s : ℕ, m < s ∧ s < m + 18 ∧ s % 9 = 4 ∧ IsTerm s

theorem main : H1 → H2 → OMA.R_oeis_a234429_R1_H2_R1.H2 := by
  intro coverage interpolate m _ hm hlarge
  change IsTerm m
  by_contra missing
  have hleft : 112 ≤ m - 9 := by omega
  have hres : (m - 9) % 9 = 4 := by omega
  obtain ⟨a, ha₁, ha₂, ha₃, ha⟩ := coverage (m - 9) hleft hres
  have ha_ne : a ≠ m := fun h => missing (h ▸ ha)
  have ha_eq : a = m - 9 := by omega
  obtain ⟨b, hb₁, hb₂, hb₃, hb⟩ := coverage m (by omega) hm
  have hb_ne : b ≠ m := fun h => missing (h ▸ hb)
  have hb_eq : b = m - 9 + 18 := by omega
  obtain ⟨s, hs₁, hs₂, hs₃, hs⟩ :=
    interpolate (m - 9) hleft hres (ha_eq ▸ ha) (hb_eq ▸ hb)
  have hs_eq : s = m := by omega
  exact missing (hs_eq ▸ hs)

end OMA.R_oeis_a234429_R1_H2_R1_H2_R1
