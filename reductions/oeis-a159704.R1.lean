import OMAStatements.S_oeis_a159704

-- Reduction oeis-a159704.R1 of the cousin-prime Goldbach conjecture
-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a159704_R1

open OMA.S_oeis_a159704

/-- For the normalized sums congruent to 3 or 4 modulo 5, find a prime
quadruple with both lower endpoints in the same progression modulo 30. -/
def H1 : Prop :=
  ∀ m : ℕ, 5572 ≤ m → m % 3 = 1 → 3 ≤ (2 * m) % 5 →
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧
      (p % 30 = 7 ∨ p % 30 = 19) ∧ p % 30 = q % 30 ∧
      p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime

/-- For the other normalized sums, find a prime quadruple with lower
endpoints in distinct progressions among 7, 13, and 19 modulo 30. -/
def H2 : Prop :=
  ∀ m : ℕ, 5572 ≤ m → m % 3 = 1 → (2 * m) % 5 < 3 →
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧
      (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧
      (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧
      p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a159704.main := by
  intro hSame hMixed n hn
  have hm : ∃ m : ℕ, 5572 ≤ m ∧ m % 3 = 1 ∧ (n = m ∨ n = m + 2 ∨ n = m + 4) := by
    by_cases h₀ : n % 3 = 0
    · exact ⟨n - 2, by omega, by omega, Or.inr (Or.inl (by omega))⟩
    by_cases h₁ : n % 3 = 1
    · exact ⟨n, by omega, h₁, Or.inl rfl⟩
    exact ⟨n - 4, by omega, by omega, Or.inr (Or.inr (by omega))⟩
  obtain ⟨m, hSmall, hMod, hshift⟩ := hm
  have hPair : ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧
      p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
    by_cases h : 3 ≤ (2 * m) % 5
    · obtain ⟨p, q, hlt, hsum, _, _, hp, hp4, hq, hq4⟩ := hSame m hSmall hMod h
      exact ⟨p, q, hlt, hsum, hp, hp4, hq, hq4⟩
    · obtain ⟨p, q, hlt, hsum, _, _, _, hp, hp4, hq, hq4⟩ :=
        hMixed m hSmall hMod (by omega)
      exact ⟨p, q, hlt, hsum, hp, hp4, hq, hq4⟩
  obtain ⟨p, q, hlt, hsum, hp, hp4, hq, hq4⟩ := hPair
  have hpLower : HasCousin p := ⟨hp, p + 4, hp4, Or.inl rfl⟩
  have hpUpper : HasCousin (p + 4) := ⟨hp4, p, hp, Or.inr rfl⟩
  have hqLower : HasCousin q := ⟨hq, q + 4, hq4, Or.inl rfl⟩
  have hqUpper : HasCousin (q + 4) := ⟨hq4, q, hq, Or.inr rfl⟩
  rcases hshift with h | h | h
  · exact ⟨p, q, hp, hq, hlt, by omega, hpLower, hqLower⟩
  · exact ⟨p, q + 4, hp, hq4, by omega, by omega, hpLower, hqUpper⟩
  · exact ⟨p + 4, q + 4, hp4, hq4, by omega, by omega, hpUpper, hqUpper⟩

end OMA.R_oeis_a159704_R1
