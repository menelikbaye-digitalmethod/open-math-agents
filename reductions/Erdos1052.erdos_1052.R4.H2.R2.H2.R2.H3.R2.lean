import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H3_R2

/-- Take d to be half the multiplicative order of q modulo p. The
Wieferich congruence ensures that this order persists modulo p squared. -/
def H1 : Prop :=
  ∀ p q e : ℕ, p.Prime → p ≠ 2 → q.Prime → e ≠ 0 →
    p ∣ q ^ e + 1 → p ^ 2 ∣ q ^ (p - 1) - 1 →
    ∃ d : ℕ, d ∣ e ∧ Odd (e / d) ∧ 2 * d ∣ p - 1 ∧ p ^ 2 ∣ q ^ d + 1

/-- Bound the distinct odd primes occurring as square divisors of the
shorter shifts whose doubled exponent divides p minus one. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧
      ∃ q ∈ n.primeFactors, ∃ d ∈ (n.factorization q).divisors,
        Odd (n.factorization q / d) ∧ 2 * d ∣ p - 1 ∧ p ^ 2 ∣ q ^ d + 1)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2.H3 := by
  rintro h ⟨C, hC⟩
  refine ⟨C, fun n hn => le_trans (Finset.card_le_card ?_) (hC n hn)⟩
  intro p hp
  obtain ⟨hpn, hp2, q, hqn, hs, hw⟩ := Finset.mem_filter.mp hp
  have hq := Nat.prime_of_mem_primeFactors hqn
  have he := (hq.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hqn)).ne'
  obtain ⟨d, hd, hodd, horder, hsq⟩ := h p q _ (Nat.prime_of_mem_primeFactors hpn) hp2 hq he hs hw
  exact Finset.mem_filter.mpr ⟨hpn, hp2, q, hqn, d, Nat.mem_divisors.mpr ⟨hd, he⟩, hodd, horder, hsq⟩

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H3_R2
