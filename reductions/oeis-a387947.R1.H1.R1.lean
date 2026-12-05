import OMAReductions.R_oeis_a387947_R1

namespace OMA.R_oeis_a387947_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r ≤ p ^ 2 ∧
      (r - 1) ^ 2 ≡ (s - 1) ^ 2 [MOD p ^ 2]

def H2 : Prop :=
  ∀ {p r s : ℕ}, p.Prime → 2 < p → r.Prime → s.Prime → s < r → r ≤ p ^ 2 →
    ((r - 1) ^ 2 ≡ (s - 1) ^ 2 [MOD p ^ 2] ↔
      (r ≡ 1 [MOD p]) ∧ (s ≡ 1 [MOD p]))

theorem main : H1 → H2 → OMA.R_oeis_a387947_R1.H1 := by
  intro hcore hbridge p hp hp7
  obtain ⟨r, s, hr, hs, hsr, hrle, hcong⟩ := hcore p hp hp7
  exact ⟨r, s, hr, hs, hsr, hrle,
    (hbridge hp (by omega) hr hs hsr hrle).mp hcong⟩

end OMA.R_oeis_a387947_R1_H1_R1
