import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R3

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R3_H2_R2

open Polynomial

/-- Count only small common prime factors of the cyclotomic value and the
exponent-one part of a unitary perfect number. -/
def H1 : Prop :=
  ∃ k B : ℕ, 0 < k ∧ ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ d : ℕ,
    d ∣ 2 * n.factorization 2 → ¬ d ∣ n.factorization 2 →
    (n.primeFactors.filter fun p => n.factorization p = 1 ∧
      p ∣ ((cyclotomic d ℤ).eval 2).natAbs ∧ p ^ k < 2 ^ d).card ≤ B

/-- Distinct primes of order d have product dividing the Mersenne number. -/
def H2 : Prop :=
  ∀ d : ℕ, 0 < d → ∀ s : Finset ℕ,
    (∀ p ∈ s, p.Prime ∧ orderOf (2 : ZMod p) = d) →
    (∏ p ∈ s, p) ∣ 2 ^ d - 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R3.H2 := by
  rintro ⟨k, B, hk, hB⟩ hprod
  refine ⟨B + k, fun n hn d hd hnd => ?_⟩
  have hpos : 0 < d := by
    by_contra! h
    have : d = 0 := by omega
    subst d
    simp_all
  let s := n.primeFactors.filter fun p =>
    n.factorization p = 1 ∧ orderOf (2 : ZMod p) = d
  let large := s.filter fun p => ¬ p ^ k < 2 ^ d
  have small : (s.filter fun p => p ^ k < 2 ^ d).card ≤ B := by
    apply le_trans _ (hB n hn d hd hnd)
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hs, hlt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp, he, ho⟩ := Finset.mem_filter.mp hs
    refine Finset.mem_filter.mpr ⟨hp, he, ?_, hlt⟩
    rw [← ho]
    exact OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R3.dvd_cyclotomic_at_order
      (Nat.prime_of_mem_primeFactors hp) (ho.symm ▸ hpos)
  have hdvd := hprod d hpos large (by
    intro p hp
    obtain ⟨hp, _, ho⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors hp, ho⟩)
  have hbase : 1 < 2 ^ d := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hpos.ne'
  have hupper : (∏ p ∈ large, p) ≤ 2 ^ d :=
    (Nat.le_of_dvd (by omega) hdvd).trans (Nat.sub_le _ _)
  have hlower : (2 ^ d) ^ large.card ≤ (∏ p ∈ large, p) ^ k := by
    rw [← Finset.prod_pow]
    simpa using (Finset.prod_le_prod' (s := large) (f := fun _ => 2 ^ d)
      (g := fun p => p ^ k) fun p hp => le_of_not_gt (Finset.mem_filter.mp hp).2)
  have hlarge : large.card ≤ k := (pow_le_pow_iff_right₀ hbase).mp
    (hlower.trans (Nat.pow_le_pow_left hupper k))
  have hsum := Finset.card_filter_add_card_filter_not (s := s) (fun p => p ^ k < 2 ^ d)
  change s.card ≤ B + k
  change (s.filter _).card + large.card = s.card at hsum
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R3_H2_R2
