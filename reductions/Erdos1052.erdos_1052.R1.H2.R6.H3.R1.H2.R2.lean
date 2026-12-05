import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1_H2_R2

-- For j from 2 through e+1, Bang's theorem supplies a prime of order
-- 2*b*q^j for the base 2. These orders distinguish the primes. Each
-- divides the top term because the remaining power of q is odd.
-- Starting at j = 2 avoids the exceptional order 6.
def H1 : Prop :=
  ∀ b q e : ℕ, 0 < b → q.Prime → q ≠ 2 →
    e ≤ ((2 ^ (q ^ (e + 1) * b) + 1).primeFactors.filter
      (fun p => q ∣ p - 1)).card

-- Only primes congruent to one modulo q need to be counted. This bound
-- also follows from bounded tower height: bounded height bounds the
-- two-adic exponent, which bounds the total number of prime factors.
def H2 : Prop :=
  ∀ b q : ℕ, ∃ C : ℕ, ∀ e n : ℕ, q ∈ (2 ^ b + 1).primeFactors → ¬ q ∣ b →
    Erdos1052.IsUnitaryPerfect n → padicValNat 2 n = q ^ (e + 1) * b →
    (n.primeFactors.filter (fun p => q ∣ p - 1)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1.H2 := by
  intro lower upper b q
  obtain ⟨C, hC⟩ := upper b q
  refine ⟨C, ?_⟩
  intro e n hq hqb hn ha
  have hb : 0 < b := Nat.pos_of_ne_zero (fun h => hqb (h ▸ dvd_zero q))
  have hp := Nat.prime_of_mem_primeFactors hq
  have hodd : Odd (2 ^ b + 1) := (Nat.even_pow.mpr ⟨even_two, hb.ne'⟩).add_one
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact hodd.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
  have hapos : 0 < padicValNat 2 n := ha ▸ Nat.mul_pos (pow_pos hp.pos _) hb
  have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, dvd_of_one_le_padicValNat hapos, hn.2.ne'⟩
  have hd : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, add_comm,
      ← Nat.factorization_def n Nat.prime_two]
    exact Finset.dvd_prod_of_mem _ hmem
  have hc : Nat.Coprime (2 ^ padicValNat 2 n + 1) 2 :=
    Nat.coprime_two_right.mpr ((Nat.even_pow.mpr ⟨even_two, hapos.ne'⟩).add_one)
  have hsub := Nat.primeFactors_mono (hc.dvd_of_dvd_mul_left hd) hn.2.ne'
  rw [ha] at hsub
  exact (lower b q e hb hp hq2).trans
    ((Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hC e n hq hqb hn ha))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1_H2_R2
