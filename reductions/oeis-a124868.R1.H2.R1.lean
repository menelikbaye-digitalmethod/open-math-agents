import OMAReductions.R_oeis_a124868_R1

-- Reduction oeis-a124868.R1.H2.R1 of step oeis-a124868.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a124868_R1_H2_R1

/-- Binary Goldbach above 10000, allowing equal summands. -/
def H1 : Prop := ∀ m : ℕ, Even m → 10000 < m →
  ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a + b = m

/-- A Goldbach partition starting at 3 has a second unordered partition. -/
def H2 : Prop := ∀ r : ℕ, r.Prime → 9997 < r →
  ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ a ≠ 3 ∧ a + b = 3 + r

/-- A large prime is the center of a nonconstant three-term progression
of primes whose first term exceeds 3. -/
def H3 : Prop := ∀ r : ℕ, r.Prime → 5000 < r →
  ∃ d : ℕ, 0 < d ∧ 3 + d < r ∧ (r - d).Prime ∧ (r + d).Prime

theorem main : H1 → H2 → H3 → OMA.R_oeis_a124868_R1.H2 := by
  intro h1 h2 h3 m hm hmLarge
  have finish : ∀ a b : ℕ, a.Prime → b.Prime → a ≤ b → a ≠ 3 → a + b = m →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 < p ∧ p < q ∧ p + q = m := by
    intro a b ha hb hab ha3 hsum
    rcases lt_or_eq_of_le hab with hab | rfl
    · have ha2 : a ≠ 2 := by
        intro heq
        obtain ⟨k, hk⟩ := hm
        obtain ⟨j, hj⟩ := hb.odd_of_ne_two (by omega)
        omega
      have haLower := ha.two_le
      exact ⟨a, b, ha, hb, by omega, hab, hsum⟩
    · obtain ⟨d, hd, hda, hleft, hright⟩ := h3 a ha (by omega)
      exact ⟨a - d, a + d, hleft, hright, by omega, by omega, by omega⟩
  obtain ⟨p, q, hp, hq, hpq, hsum⟩ := h1 m hm hmLarge
  by_cases hp3 : p = 3
  · obtain ⟨a, b, ha, hb, hab, ha3, hsum'⟩ := h2 q hq (by omega)
    exact finish a b ha hb hab ha3 (by omega)
  · exact finish p q hp hq hpq hp3 hsum

end OMA.R_oeis_a124868_R1_H2_R1
