import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R2_H2_R2

/-- Uniformly bound orders along odd prime divisors of the successor of a
full prime-power component, for bases congruent to one modulo four. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, p % 4 = 1 →
    ∀ r ∈ n.primeFactors, r ≠ 2 → r ∣ 1 + p ^ n.factorization p →
      orderOf (p : ZMod r) ≤ B

/-- The primitive divisor at index twice a has order twice a and divides
the plus factor. The lower bound avoids the exceptional small indices. -/
def H2 : Prop :=
  ∀ p a : ℕ, p.Prime → p % 4 = 1 → 4 ≤ a →
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ 1 + p ^ a ∧ orderOf (p : ZMod r) = 2 * a

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R2.H2 := by
  rintro ⟨B, hB⟩ hprim
  refine ⟨max 3 B, ?_⟩
  intro n hn p hp hmod hsq
  have hn0 : n ≠ 0 := hn.2.ne'
  have hpn : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq, hn0⟩
  let T := n.primeFactors.filter (fun q => q ≠ 2 ∧ Even (n.factorization q) ∧
    p ∣ 1 + q ^ n.factorization q)
  change T.card ≤ _
  have hd := OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R2.pow_card_dvd hn hp
    (by omega : p ≠ 2) T (Finset.filter_subset _ _)
    (fun q hq => (Finset.mem_filter.mp hq).2.2.2)
  have hc := (hp.pow_dvd_iff_le_factorization hn0).mp hd
  by_cases ha : 4 ≤ n.factorization p
  · obtain ⟨r, hr, hr2, hrplus, hord⟩ := hprim p _ hp hmod ha
    have hrprod : r ∣ 2 * n := by
      rw [← OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn]
      exact hrplus.trans (Finset.dvd_prod_of_mem _ hpn)
    have hrn := ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).dvd_of_dvd_mul_left hrprod
    have hb := hB n hn p hpn hmod r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0⟩) hr2 hrplus
    omega
  · omega

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R2_H2_R2
