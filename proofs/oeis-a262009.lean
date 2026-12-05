import OMAStatements.S_oeis_a262009
import Mathlib

-- Write n = 2^v m with m odd. The d = 1 term is 2^(2v+1) m^2 and every other term is
-- divisible by 2^(2v+2), so a(n) = 2^(2v+1) (m^2 + 2K) with m^2 + 2K odd.

open OMA.S_oeis_a262009

theorem OMA.solution : type_of% @OMA.S_oeis_a262009.main := by
  intro n hn
  have V : ∀ k m, Odd m → padicValNat 2 (2 ^ k * m) = k := fun k m h => by
    rw [padicValNat.mul (by positivity) h.pos.ne', padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd h.not_two_dvd_nat, add_zero]
  obtain ⟨v, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have T : ∀ d ∈ (2 ^ v * m).divisors.erase 1,
      2 ^ (2 * v + 2) ∣ 2 ^ (d ^ 2) * ((2 ^ v * m) ^ 2 / d ^ 2) := fun d hd => by
    obtain ⟨hd1, hd⟩ := Finset.mem_erase.1 hd
    have hd0 := Nat.pos_of_mem_divisors hd
    obtain ⟨u, hu⟩ := Nat.dvd_of_mem_divisors hd
    have hu0 : u ≠ 0 := by rintro rfl; simp [hm.pos.ne'] at hu
    have := congrArg (padicValNat 2) hu
    rw [V _ _ hm, padicValNat.mul hd0.ne' hu0] at this
    have := Nat.lt_two_pow_self (n := padicValNat 2 d)
    have := Nat.le_of_dvd hd0 (pow_padicValNat_dvd (p := 2) (n := d))
    rw [hu, mul_pow, Nat.mul_div_cancel_left _ (by positivity), padicValNat_dvd_iff_le (by positivity),
      padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow, padicValNat.pow]
    nlinarith [(by omega : 2 ≤ d)]
  obtain ⟨K, hK⟩ := Finset.dvd_sum T
  have ha : a (2 ^ v * m) = 2 ^ (2 * v + 1) * (m ^ 2 + 2 * K) := by
    rw [a, ← Finset.add_sum_erase _ _ (Nat.one_mem_divisors.2 (by positivity)), hK]
    simp only [one_pow, pow_one, Nat.div_one]
    ring
  have ho : Odd (m ^ 2 + 2 * K) := hm.pow.add_even (even_two_mul K)
  refine ⟨?_, _, ho, ?_⟩ <;> simp only [A037227, ha, V _ _ hm, V _ _ ho]
