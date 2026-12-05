import OMAReductions.R_oeis_a072296_R1

-- Reduction oeis-a072296.R1.H2.R1 of step oeis-a072296.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a072296_R1_H2_R1

/-- Symmetric prime pairs in the progression of residue 1 modulo 6. -/
def H1 : Prop :=
  ∀ n : ℕ, (6 * n + 1).Prime → ¬ (2 * (6 * n + 1) - 3).Prime →
    ∃ d : ℕ, 0 < d ∧ d ≤ n ∧
      (6 * (n - d) + 1).Prime ∧ (6 * (n + d) + 1).Prime

/-- Symmetric prime pairs in the progression of residue 5 modulo 6. -/
def H2 : Prop :=
  ∀ n : ℕ, (6 * n + 5).Prime → ¬ (2 * (6 * n + 5) - 3).Prime →
    ∃ d : ℕ, 0 < d ∧ d ≤ n ∧
      (6 * (n - d) + 5).Prime ∧ (6 * (n + d) + 5).Prime

private theorem prime_mod_six {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have hodd := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hmod : p % 3 ≠ 0 := by
    intro h
    have heq := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 3)).mp
      (Nat.dvd_of_mod_eq_zero h)
    omega
  omega

theorem main : H1 → H2 → OMA.R_oeis_a072296_R1.H2 := by
  intro h1 h2 q hq hq5
  by_cases h3 : (2 * q - 3).Prime
  · exact ⟨3, 2 * q - 3, Nat.prime_three, h3, by omega, by omega⟩
  have hq6 := prime_mod_six hq (by omega)
  obtain ⟨n, rfl | rfl⟩ : ∃ n : ℕ, q = 6 * n + 1 ∨ q = 6 * n + 5 :=
    ⟨q / 6, by omega⟩
  · obtain ⟨d, hd, hdn, hr, hs⟩ := h1 n hq h3
    exact ⟨_, _, hr, hs, by omega, by omega⟩
  · obtain ⟨d, hd, hdn, hr, hs⟩ := h2 n hq h3
    exact ⟨_, _, hr, hs, by omega, by omega⟩

end OMA.R_oeis_a072296_R1_H2_R1
