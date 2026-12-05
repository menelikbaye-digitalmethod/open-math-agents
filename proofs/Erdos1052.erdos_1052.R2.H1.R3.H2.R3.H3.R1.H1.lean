import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R1
import Mathlib

/-!
# Two-adic balance of a unitary perfect number

For a unitary perfect `n = 2^a m` with `a ≥ 1` and `m` odd, the unitary divisor sum factors as
`(1 + 2^a) ∏ (1 + p^e) = 2 n`, with an odd first factor. Taking the two-adic valuation gives the
exact balance `∑ v_2(1 + p^e) = a + 1`, and coprimality with `2` gives `2^a + 1 ∣ n`. An odd
square is `1 mod 8`, so a component with even exponent contributes exactly one factor `2`.
-/

namespace OMA.Helpers

theorem upn1052_two_adic_even_component {p e : ℕ} (hp : Odd p) (he : Even e) :
    (1 + p ^ e).factorization 2 = 1 := by
  obtain ⟨k, rfl⟩ := he
  have hq : Odd (p ^ k) := hp.pow
  obtain ⟨t, ht⟩ := hq
  have hsq : p ^ (k + k) = (p ^ k) ^ 2 := by rw [← pow_mul]; ring_nf
  have h8 : 1 + p ^ (k + k) = 2 * (2 * (t * t + t) + 1) := by
    rw [hsq, ht]; ring
  rw [h8, Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
    Nat.prime_two.factorization_self]
  have hodd : ¬ 2 ∣ 2 * (t * t + t) + 1 := by omega
  rw [Nat.factorization_eq_zero_of_not_dvd hodd]

theorem upn1052_two_adic_balance (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 1 ≤ n.factorization 2) :
    (2 ^ n.factorization 2 + 1) ∣ n ∧
    (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) =
      n.factorization 2 + 1 ∧
    ∀ p ∈ n.primeFactors.erase 2, Even (n.factorization p) →
      (1 + p ^ n.factorization p).factorization 2 = 1 := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hsplit := (Finset.mul_prod_erase n.primeFactors
    (fun p => 1 + p ^ n.factorization p) h2).trans hsum
  beta_reduce at hsplit
  have hodd2 : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    obtain ⟨b, hb⟩ : ∃ b, n.factorization 2 = b + 1 := ⟨n.factorization 2 - 1, by omega⟩
    rw [hb, pow_succ]; omega
  have hne : ∀ p ∈ n.primeFactors.erase 2, 1 + p ^ n.factorization p ≠ 0 :=
    fun _ _ => by omega
  refine ⟨?_, ?_, ?_⟩
  · have hd : (1 + 2 ^ n.factorization 2) ∣ 2 * n := ⟨_, hsplit.symm⟩
    have hcop : Nat.Coprime (1 + 2 ^ n.factorization 2) 2 :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd2).symm
    rw [add_comm]
    exact hcop.dvd_of_dvd_mul_left hd
  · have hf := congrArg (fun m => m.factorization 2) hsplit
    rw [Nat.factorization_mul (by omega) (Finset.prod_ne_zero_iff.mpr hne), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hodd2, zero_add, Nat.factorization_prod hne,
      Finsupp.finsetSum_apply, Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self] at hf
    omega
  · intro p hp he
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
    exact upn1052_two_adic_even_component (hpp.odd_of_ne_two (Finset.mem_erase.mp hp).1) he

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R1.H1 :=
  fun n hn ha => OMA.Helpers.upn1052_two_adic_balance n hn ha
-- Re-run after the statement or reduction merged upstream.
