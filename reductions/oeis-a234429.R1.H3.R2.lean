import OMAReductions.R_oeis_a234429_R1

-- Reduction oeis-a234429.R1.H3.R2 of step oeis-a234429.R1.H3
-- Credit: @Alewawa

namespace OMA.R_oeis_a234429_R1_H3_R2

open OMA.S_oeis_a234429 (digitSum)

/-- Each half-open window of length 18 starting at a value congruent to 7 modulo 9
contains a prime-square digit sum in that class. -/
def H1 : Prop :=
  ∀ m : ℕ, 7 ≤ m → m % 9 = 7 →
    ∃ p : ℕ, p.Prime ∧ p ^ 2 % 9 = 7 ∧
      m ≤ digitSum (p ^ 2) ∧ digitSum (p ^ 2) < m + 18

/-- Two realized sums congruent to 7 modulo 9 at distance 18 admit an intermediate
sum in the same class. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ^ 2 % 9 = 7 →
    digitSum (q ^ 2) = digitSum (p ^ 2) + 18 →
    ∃ r : ℕ, r.Prime ∧ r ^ 2 % 9 = 7 ∧
      digitSum (p ^ 2) < digitSum (r ^ 2) ∧ digitSum (r ^ 2) < digitSum (q ^ 2)

private theorem digitSum_mod_nine (n : ℕ) : digitSum n % 9 = n % 9 :=
  (Nat.modEq_nine_digits_sum n).symm

theorem main : H1 → H2 → OMA.R_oeis_a234429_R1.H3 := by
  intro hcover hfill m hm hm9
  obtain ⟨q, hq, hq9, hq_lo, hq_hi⟩ := hcover m (by omega) hm9
  have hq_sum := (digitSum_mod_nine (q ^ 2)).trans hq9
  by_cases hq_eq : digitSum (q ^ 2) = m
  · exact ⟨q, hq, hq_eq⟩
  obtain ⟨p, hp, hp9, hp_lo, hp_hi⟩ := hcover (m - 9) (by omega) (by omega)
  have hp_sum := (digitSum_mod_nine (p ^ 2)).trans hp9
  by_cases hp_eq : digitSum (p ^ 2) = m
  · exact ⟨p, hp, hp_eq⟩
  have hgap : digitSum (q ^ 2) = digitSum (p ^ 2) + 18 := by omega
  obtain ⟨r, hr, hr9, hr_lo, hr_hi⟩ := hfill p q hp hq hp9 hgap
  have hr_sum := (digitSum_mod_nine (r ^ 2)).trans hr9
  exact ⟨r, hr, by omega⟩

end OMA.R_oeis_a234429_R1_H3_R2
