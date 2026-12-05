import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H2_R2

-- Fermat descends the shift to x = q^(e/p). The quotient of x^p+1
-- by x+1 has p-adic valuation one and exceeds p when p > 3.
-- A different prime factor of the quotient gives x order 2p.
def H1 : Prop :=
  ∀ p q e : ℕ, p.Prime → 3 < p → 1 < q → 0 < e → p ∣ e → p ∣ q ^ e + 1 →
    p ∣ q ^ (e / p) + 1 ∧ ∃ r : ℕ, r.Prime ∧ 2 * p ∣ r - 1 ∧ r ∣ q ^ e + 1

-- Count primes in reduced shifts whose exponent incidence is accompanied
-- by a larger prime of n in the residue class one modulo 2p.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => 3 < p ∧
      (∃ q ∈ n.primeFactors, p ∣ n.factorization q ∧ p ∣ q ^ (n.factorization q / p) + 1) ∧
      ∃ r ∈ n.primeFactors, 2 * p ∣ r - 1)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2.H2 := by
  rintro hloc ⟨B, hB⟩
  refine ⟨B + 1, fun n hn => ?_⟩
  let S := n.primeFactors.filter (fun p => 3 < p ∧
    (∃ q ∈ n.primeFactors, p ∣ n.factorization q ∧ p ∣ q ^ (n.factorization q / p) + 1) ∧
    ∃ r ∈ n.primeFactors, 2 * p ∣ r - 1)
  apply le_trans _ ((Finset.card_insert_le 3 S).trans (Nat.add_le_add_right (hB n hn) 1))
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hm, hp2, q, hq, hs, he⟩ := Finset.mem_filter.mp hp
  have hpp := Nat.prime_of_mem_primeFactors hm
  have hqp := Nat.prime_of_mem_primeFactors hq
  by_cases h3 : 3 < p
  · obtain ⟨hsmall, r, hr, hmod, hd⟩ := hloc p q _ hpp h3 hqp.one_lt
      (hqp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hq)) he hs
    have hprod := Finset.dvd_prod_of_mem (fun i => 1 + i ^ n.factorization i) hq
    rw [OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn, Nat.add_comm] at hprod
    have hr2 : ¬ r ∣ 2 := by
      intro h
      have hreq := ((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hr.ne_one
      subst r
      simp at hmod
    have hrn := (hr.dvd_mul.mp (hd.trans hprod)).resolve_left hr2
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨hm, h3, ⟨q, hq, he, hsmall⟩, r, Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩, hmod⟩)
  · have := hpp.two_le
    have : p = 3 := by omega
    exact Finset.mem_insert.mpr (Or.inl this)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H2_R2
