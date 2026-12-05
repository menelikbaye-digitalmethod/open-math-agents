import OMAReductions.R_Erdos1113_erdos_1113_R1
import Mathlib

-- Reduction Erdos1113.erdos_1113.R1.H2.R1 of step Erdos1113.erdos_1113.R1.H2
-- Credit: @Alewawa

namespace OMA.R_Erdos1113_erdos_1113_R1_H2_R1

open scoped BigOperators

private def seed : ℕ := 44745755 ^ 4 * 2 ^ 214

private def sieveModulus : ℕ :=
  28175030690878621283 * 1510812110108891689109077 * 2857168592362399043023

/-- At `u = 53`, each prime divisor has an order of `16` sharing a factor with the modulus. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ seed + 1 → ¬ (orderOf (16 : ZMod p)).Coprime sieveModulus

/-- Sieve only primes whose orders share a factor with the specified modulus. -/
def H2 : Prop :=
  ∀ B m : ℕ, m.Coprime sieveModulus → ∃ t : ℕ, ∀ p : ℕ,
    p.Prime → p ≤ B → ¬ (orderOf (16 : ZMod p)).Coprime sieveModulus →
    ¬ p ∣ seed * 16 ^ (m * t) + 1

theorem main : H1 → H2 → OMA.R_Erdos1113_erdos_1113_R1.H2 := by
  intro hseed hsieve B
  classical
  let S := (Finset.range (B + 1)).filter
    (fun p => p.Prime ∧ (orderOf (16 : ZMod p)).Coprime sieveModulus)
  let m := ∏ p ∈ S, orderOf (16 : ZMod p)
  have hm : m.Coprime sieveModulus :=
    Nat.Coprime.prod_left fun p hp => (Finset.mem_filter.mp hp).2.2
  obtain ⟨t, ht⟩ := hsieve B m hm
  refine ⟨53 + m * t, ?_⟩
  intro p hp hpB
  have hexp : 4 * (53 + m * t) + 2 = 214 + 4 * (m * t) := by omega
  have hvalue : (44745755 : ℕ) ^ 4 * 2 ^ (4 * (53 + m * t) + 2) + 1 =
      seed * 16 ^ (m * t) + 1 := by
    rw [hexp, pow_add, pow_mul]
    rw [← Nat.mul_assoc]
    rfl
  rw [hvalue]
  by_cases hcop : (orderOf (16 : ZMod p)).Coprime sieveModulus
  · have hpS : p ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hcop⟩
    obtain ⟨k, hk⟩ : orderOf (16 : ZMod p) ∣ m :=
      Finset.dvd_prod_of_mem (fun a => orderOf (16 : ZMod a)) hpS
    have hperiod : (16 : ℕ) ^ (m * t) ≡ 1 [MOD p] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      push_cast
      rw [hk, mul_assoc, pow_mul, pow_orderOf_eq_one, one_pow]
    have hcongr : seed * 16 ^ (m * t) + 1 ≡ seed + 1 [MOD p] := by
      simpa only [mul_one] using (hperiod.mul_left seed).add_right 1
    intro hd
    have hdSeed : p ∣ seed + 1 := Nat.modEq_zero_iff_dvd.mp
      (hcongr.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
    exact hseed p hp hdSeed hcop
  · exact ht p hp hpB hcop

end OMA.R_Erdos1113_erdos_1113_R1_H2_R1
