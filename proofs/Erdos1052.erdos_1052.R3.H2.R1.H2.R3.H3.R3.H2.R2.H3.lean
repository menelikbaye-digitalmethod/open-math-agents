import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R2

-- Credit: @quenzburn
-- Proof adapted from the merged proof of Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R3.H2.R3.H3 (credit there: see that file); same statement.
-- Proof adapted from the merged proof of Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R1.H1.R3.H3 (credit there: @cristian-frunze, PR #67737); same statement.
import Mathlib

-- Step Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R3.H2.R2.H3 (reduction head cd49294515): if a >= 1 and p, r are
-- distinct primes with p * r | 2^a + 1, then 3 <= min p r and (min p r)^2 < 2^a + 1.
-- 2^a + 1 is odd, so neither prime is 2, hence both are at least 3. And p * r <= 2^a + 1 while
-- (min p r)^2 < p * r because p and r differ.

namespace Erdos1052OddPair

theorem odd_prime_of_dvd (a q : ℕ) (ha : 1 ≤ a) (hq : q.Prime) (hdvd : q ∣ 2 ^ a + 1) : 3 ≤ q := by
  have hodd : Odd (2 ^ a + 1) := ((Nat.even_pow' (by omega)).mpr even_two).add_one
  have h1 : (2 ^ a + 1) % 2 = 1 := Nat.odd_iff.mp hodd
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h0 : (2 ^ a + 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    omega
  have := hq.two_le
  omega

theorem pair_bound (a p r : ℕ) (ha : 1 ≤ a) (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r)
    (hdvd : p * r ∣ 2 ^ a + 1) : 3 ≤ min p r ∧ (min p r) ^ 2 < 2 ^ a + 1 := by
  have hp3 : 3 ≤ p := odd_prime_of_dvd a p ha hp (dvd_trans (Dvd.intro r rfl) hdvd)
  have hr3 : 3 ≤ r := odd_prime_of_dvd a r ha hr (dvd_trans (Dvd.intro_left p rfl) hdvd)
  have hle : p * r ≤ 2 ^ a + 1 := Nat.le_of_dvd (by positivity) hdvd
  refine ⟨le_min hp3 hr3, ?_⟩
  rcases lt_or_gt_of_ne hpr with h | h
  · rw [min_eq_left h.le]
    have : p * p < p * r := Nat.mul_lt_mul_of_pos_left h (by omega)
    rw [sq]
    omega
  · rw [min_eq_right h.le]
    have : r * r < p * r := Nat.mul_lt_mul_of_pos_right h (by omega)
    rw [sq]
    omega

end Erdos1052OddPair

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R3_H2_R2.H3 :=
  fun a p r ha hp hr hpr hdvd => Erdos1052OddPair.pair_bound a p r ha hp hr hpr hdvd
