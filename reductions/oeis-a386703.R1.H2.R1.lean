import OMAReductions.R_oeis_a386703_R1

-- Reduction oeis-a386703.R1.H2.R1 of step oeis-a386703.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a386703_R1_H2_R1

open OMA.S_oeis_a386703

/-- An odd prime obstructs divisibility when the strict count has 2-adic valuation one. -/
def H1 : Prop :=
  ∀ n : ℕ, 7 < n → q n % 4 = 2 → Even (p n) →
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧ (p n).factorization ℓ < (q n).factorization ℓ

/-- An odd prime obstructs divisibility when four divides the strict count and
its 2-adic valuation is at most that of the ordinary count. -/
def H2 : Prop :=
  ∀ n : ℕ, 7 < n → 4 ∣ q n → (q n).factorization 2 ≤ (p n).factorization 2 →
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧ (p n).factorization ℓ < (q n).factorization ℓ

theorem main : H1 → H2 → OMA.R_oeis_a386703_R1.H2 := by
  intro h1 h2 n hn hns hp hdiv
  have hdivNat : q n ∣ p n := Int.natCast_dvd_natCast.mp hdiv
  have hp0 : p n ≠ 0 := (Fintype.card_pos (α := Nat.Partition n)).ne'
  have hq0 : q n ≠ 0 := by
    intro hzero
    exact hp0 (by simpa [hzero] using hdivNat)
  have hle := (Nat.factorization_le_iff_dvd hq0 hp0).mpr hdivNat
  have hqEven : 2 ∣ q n := even_iff_two_dvd.mp
    ((OMA.R_oeis_a386703_R1.even_q_iff_nonsquare n).mpr hns)
  have hwitness : ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧
      (p n).factorization ℓ < (q n).factorization ℓ := by
    by_cases h4 : 4 ∣ q n
    · exact h2 n hn h4 (hle 2)
    · exact h1 n hn (by omega) hp
  obtain ⟨ℓ, _, _, hℓ⟩ := hwitness
  exact (not_lt_of_ge (hle ℓ)) hℓ

end OMA.R_oeis_a386703_R1_H2_R1
