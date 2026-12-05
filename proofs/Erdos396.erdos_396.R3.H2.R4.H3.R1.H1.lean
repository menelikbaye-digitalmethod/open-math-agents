import OMAReductions.R_Erdos396_erdos_396_R3_H2_R4_H3_R1
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R4.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R4.H3.R1
-- Credit: @Hankyone

open Finset

namespace OMA.E396R4H3R1H1

/-- Kummer's theorem for the central binomial coefficient, in the carry-count form of the project:
the exponent of `p` in `C(2N, N)` is the number of `j ≥ 1` with `p ^ j ≤ 2 * (N % p ^ j)`. -/
lemma kummer_centralBinom (p : ℕ) [Fact p.Prime] (N : ℕ) :
    padicValNat p N.centralBinom =
      ((Ico 1 (2 * N + 1)).filter fun j => p ^ j ≤ 2 * (N % p ^ j)).card := by
  have h2 : 2 * N - N = N := by omega
  rw [Nat.centralBinom_eq_two_mul_choose,
    padicValNat_choose (by omega : N ≤ 2 * N) (Nat.lt_succ_of_le (Nat.log_le_self p (2 * N))), h2]
  simp only [two_mul]

end OMA.E396R4H3R1H1

open OMA.E396R4H3R1H1 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R1.H1 := by
  intro N p hp _ hdvd
  have : Fact p.Prime := Fact.mk hp
  rw [← kummer_centralBinom p N]
  exact (padicValNat_dvd_iff_le (Nat.centralBinom_ne_zero N)).mp
    (dvd_trans pow_padicValNat_dvd hdvd)

