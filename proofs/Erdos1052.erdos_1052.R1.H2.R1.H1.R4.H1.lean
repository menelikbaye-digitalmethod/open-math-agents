import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4
import Mathlib
-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R4.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R4
-- Credit: @weed1231
-- Uses the balance equation prod_eq_two_mul of the merged reduction Erdos1052.erdos_1052.R1.H2.R1
-- by adammcarter.  The divisibility argument follows our earlier proof of
-- Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3.H1.

namespace OMA.Weed1052OddPartBound

-- The factor 1 + 2^a of the prime 2 is odd and divides 2^(a+1) * (odd part), so it divides
-- the odd part.
theorem two_pow_add_one_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) :
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n := by
  have hprod := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat ha, hn0⟩
  have hf : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  rw [← Finset.mul_prod_erase _ _ h2mem, hf] at hprod
  have hsplit : n = 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) :=
    (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
  have hdvd : 2 ^ padicValNat 2 n + 1 ∣ 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
    refine ⟨∏ x ∈ n.primeFactors.erase 2, (1 + x ^ n.factorization x), ?_⟩
    rw [pow_succ, mul_comm (2 ^ padicValNat 2 n) 2, mul_assoc, ← hsplit, ← hprod, add_comm]
  have hodd : Odd (2 ^ padicValNat 2 n + 1) :=
    (Nat.even_pow.mpr ⟨even_two, ha.ne'⟩).add_one
  have hcop : Nat.Coprime (2 ^ padicValNat 2 n + 1) (2 ^ (padicValNat 2 n + 1)) :=
    Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hodd)
  exact hcop.dvd_of_dvd_mul_left hdvd

theorem lt_odd_part {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    padicValNat 2 n < n / 2 ^ padicValNat 2 n := by
  have hpos : 0 < n / 2 ^ padicValNat 2 n :=
    Nat.div_pos (Nat.le_of_dvd hn.2 pow_padicValNat_dvd) (by positivity)
  by_cases ha : padicValNat 2 n = 0
  · omega
  have hle := Nat.le_of_dvd hpos (two_pow_add_one_dvd hn (Nat.pos_of_ne_zero ha))
  have hlt : padicValNat 2 n < 2 ^ padicValNat 2 n := Nat.lt_two_pow_self
  omega

end OMA.Weed1052OddPartBound

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R4.H1 := by
  intro n hn
  exact OMA.Weed1052OddPartBound.lt_odd_part hn
