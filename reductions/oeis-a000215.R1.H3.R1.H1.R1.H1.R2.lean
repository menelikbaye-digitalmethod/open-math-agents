import OMAReductions.R_oeis_a000215_R1_H3_R1_H1_R1

-- Reduction oeis-a000215.R1.H3.R1.H1.R1.H1.R2 of step oeis-a000215.R1.H3.R1.H1.R1.H1
-- Credit: @joe-salamy-2
-- Refines R1 (PR 163960): a composite m = 16 t^2 + 1 splits by its prime structure into
--   H1  m is a perfect square (every even prime power is one; (4t)^2 < m < (4t+1)^2),
--   H2  m = q^e with e odd and 3 <= e (Lebesgue's equation (4t)^2 + 1 = q^e),
--   H3  m has two distinct prime divisors.
-- H1 is closed by the square gap; H3 is where q, r | (4t)^2 + 1 must be combined with
-- q, r | 2^(4t) - 1.

namespace OMA.R_oeis_a000215_R1_H3_R1_H1_R1_H1_R2

/-- `16 t^2 + 1` is never a perfect square. -/
def H1 : Prop := ∀ t : ℕ, Odd t → 1 < t → ∀ s : ℕ, 16 * t ^ 2 + 1 ≠ s ^ 2

/-- `16 t^2 + 1` is never an odd prime power of exponent at least three. -/
def H2 : Prop := ∀ t : ℕ, Odd t → 1 < t → ∀ q e : ℕ, q.Prime → 3 ≤ e → Odd e →
  16 * t ^ 2 + 1 ≠ q ^ e

/-- A composite `m` with two distinct prime divisors does not divide `2^(4t) - 1`. -/
def H3 : Prop := ∀ t : ℕ, Odd t → 1 < t → ∀ q r : ℕ, q.Prime → r.Prime → q ≠ r →
  q ∣ 16 * t ^ 2 + 1 → r ∣ 16 * t ^ 2 + 1 → ¬ (16 * t ^ 2 + 1 ∣ 2 ^ (4 * t) - 1)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000215_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 h3 t ht hgt hnp hdvd
  have hm0 : 16 * t ^ 2 + 1 ≠ 0 := by positivity
  have hm1 : 16 * t ^ 2 + 1 ≠ 1 := by nlinarith
  have hodd : Odd (16 * t ^ 2 + 1) := ⟨8 * t ^ 2, by ring⟩
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hm1
  obtain ⟨a, s, hps, heq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 p hp.ne_one
  have hp2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨c, hc⟩ := (even_iff_two_dvd.mpr hpdvd : Even (16 * t ^ 2 + 1))
    obtain ⟨k, hk⟩ := hodd
    omega
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at heq
    exact hps (heq ▸ hpdvd)
  by_cases hs : s = 1
  · have hma : 16 * t ^ 2 + 1 = p ^ a := by rw [heq, hs, mul_one]
    have ha2 : 2 ≤ a := by
      rcases Nat.lt_or_ge a 2 with h | h
      · interval_cases a
        · exact absurd rfl ha0
        · exact absurd (by rw [hma, pow_one]; exact hp) hnp
      · exact h
    rcases Nat.even_or_odd a with ⟨b, hb⟩ | ⟨b, hb⟩
    · exact h1 t ht hgt (p ^ b) (by rw [hma, hb, pow_add, pow_two])
    · exact h2 t ht hgt p a hp (by omega) ⟨b, hb⟩ hma
  · obtain ⟨r, hr, hrds⟩ := Nat.exists_prime_and_dvd hs
    have hrm : r ∣ 16 * t ^ 2 + 1 := by
      rw [heq]
      exact hrds.trans (dvd_mul_left s (p ^ a))
    have hrp : p ≠ r := by
      rintro rfl
      exact hps hrds
    exact h3 t ht hgt p r hp hr hrp hpdvd hrm hdvd

end OMA.R_oeis_a000215_R1_H3_R1_H1_R1_H1_R2
