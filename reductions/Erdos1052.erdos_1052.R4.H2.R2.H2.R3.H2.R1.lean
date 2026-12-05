import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R3

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R3_H2_R1

/-- Deleting boundedly many sources leaves terms with pairwise coprime odd parts. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∃ S : Finset ℕ, S ⊆ n.primeFactors ∧ S.card ≤ A ∧
      ∀ q ∈ n.primeFactors, ∀ r ∈ n.primeFactors, q ≠ r → q ∉ S → r ∉ S →
        ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (1 + q ^ n.factorization q)
          (1 + r ^ n.factorization r) → p = 2

/-- Uniform bound for the number of distinct odd prime divisors of a single term. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q ∈ n.primeFactors,
    ((1 + q ^ n.factorization q).primeFactors.erase 2).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R3.H2 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨A * B, ?_⟩
  intro n hn
  obtain ⟨S, hs, hcard, hrest⟩ := ha n hn
  let F := fun q : ℕ => (1 + q ^ n.factorization q).primeFactors.erase 2
  apply le_trans (b := (S.biUnion F).card)
  · apply Finset.card_le_card
    intro p hp
    obtain ⟨hpn, hodd, q, hq, r, hr, hne, hd⟩ := Finset.mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hpn
    have hmem (s : ℕ) (hdiv : p ∣ 1 + s ^ n.factorization s) : p ∈ F s :=
      Finset.mem_erase.mpr ⟨hodd, Nat.mem_primeFactors.mpr ⟨hprime, hdiv, by omega⟩⟩
    apply Finset.mem_biUnion.mpr
    by_cases hqs : q ∈ S
    · exact ⟨q, hqs, hmem q (hd.trans (Nat.gcd_dvd_left _ _))⟩
    by_cases hrs : r ∈ S
    · exact ⟨r, hrs, hmem r (hd.trans (Nat.gcd_dvd_right _ _))⟩
    exact (hodd (hrest q hq r hr hne hqs hrs p hprime hd)).elim
  · calc
      _ ≤ ∑ q ∈ S, (F q).card := Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ S, B := Finset.sum_le_sum fun q hq => hb n hn q (hs hq)
      _ = S.card * B := by simp
      _ ≤ A * B := Nat.mul_le_mul_right B hcard

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R3_H2_R1
