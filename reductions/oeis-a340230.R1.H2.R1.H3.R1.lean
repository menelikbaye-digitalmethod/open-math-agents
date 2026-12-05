import OMAReductions.R_oeis_a340230_R1_H2_R1

/-! The nonsquare composite case reduces to four initial divisors,
a start of the form four times an odd prime, and two neighboring starts that
share an odd anchor with 384 divisors. -/
namespace OMA.R_oeis_a340230_R1_H2_R1_H3_R1
open OMA.S_oeis_a340230

/-- The remaining odd starts with four divisors. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → m % 8 = 5 → m.divisors.card = 4 →
  Good 7 m → 213536830501 ≤ m

/-- The even six-divisor start that remains after excluding twice a prime square. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → Odd p → Good 7 (4 * p) → 213536830501 ≤ 4 * p

/-- For an odd start with six divisors the last entry has 384 divisors. For an
even start with twelve divisors the penultimate entry has the same count. -/
def H3 : Prop := ∀ m : ℕ, 0 < m → ((m % 2 = 1 ∧ m.divisors.card = 6) ∨ (m % 2 = 0 ∧ m.divisors.card = 12)) →
  Good 7 m → 213536830501 ≤ m

/-- Any smaller nonsquare-composite counterexample must have one of these
starting shapes. -/
def H4 : Prop := ∀ m : ℕ, 1 < m → m < 213536830501 → ¬m.Prime → ¬IsSquare m → Good 7 m →
  (m % 8 = 5 ∧ m.divisors.card = 4) ∨
  (m.divisors.card = 6 ∧ ∃ p : ℕ, p.Prime ∧ Odd p ∧ m = 4 * p) ∨
  (m % 2 = 1 ∧ m.divisors.card = 6) ∨ (m % 2 = 0 ∧ m.divisors.card = 12)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a340230_R1_H2_R1.H3 := by
  intro fourDiv fourPrime paired classified m hm hp hn h
  by_contra! small
  rcases classified m hm small hp hn h with ⟨r,k⟩ | ⟨_,p,pr,po,rfl⟩ | anchor
  · exact (not_le.mpr small) (fourDiv m (by omega) r k h)
  · exact (not_le.mpr small) (fourPrime p pr po h)
  · exact (not_le.mpr small) (paired m (by omega) anchor h)

end OMA.R_oeis_a340230_R1_H2_R1_H3_R1
