import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H2_R1_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R3.H2.R1.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H2.R3.H2.R1.H1.R2
-- Credit: @cristianuibar

open Finset

namespace V2Budget

lemma ne_two (c a : ℕ) (S : Finset ℕ) (ha : 1 ≤ a) (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) :
    ∀ p ∈ S, p ≠ 2 := by
  intro p hp rfl
  exact (hS 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)

theorem solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H2_R1_H1_R2.H1 := by
  intro c a S hc ha hS h
  have ha1 : 1 ≤ a := by omega
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.2 hc) ⟨0, rfl⟩
  have hc2 : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by
    rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hc)
  have hne := ne_two c a S ha1 hS
  have hu : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) ≠ 0 :=
    prod_ne_zero_iff.2 fun q _ => by omega
  have hX : (∏ p ∈ S, (1 + p)) ≠ 0 := prod_ne_zero_iff.2 fun q _ => by omega
  have hY : (∏ p ∈ S, p) ≠ 0 := prod_ne_zero_iff.2 fun q hq => (hS q hq).1.ne_zero
  have hY2 : (∏ p ∈ S, p).factorization 2 = 0 := by
    rw [Nat.factorization_prod (fun q hq => (hS q hq).1.ne_zero), Finset.sum_apply']
    refine sum_eq_zero ?_
    intro q hq
    rw [(hS q hq).1.factorization, Finsupp.single_apply, if_neg (hne q hq)]
  have hR : (2 * (2 ^ a * c) * ∏ p ∈ S, p).factorization 2 = a + 1 := by
    rw [Nat.factorization_mul (by positivity) hY, Nat.factorization_mul (by norm_num) (by positivity),
      Nat.factorization_mul (by positivity) hc0]
    simp only [Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_one, hc2, hY2]
    ring
  have hL :
      ((∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
        (∏ p ∈ S, (1 + p))).factorization 2 =
      (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)).factorization 2 +
        (∏ p ∈ S, (1 + p)).factorization 2 := by
    rw [Nat.factorization_mul hu hX, Finsupp.add_apply]
  rw [← hL, h, hR]

end V2Budget

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3_H2_R1_H1_R2.H1 :=
  V2Budget.solution
