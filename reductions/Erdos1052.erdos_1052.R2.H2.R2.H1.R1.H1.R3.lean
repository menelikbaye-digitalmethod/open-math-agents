import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R3 of step H1 of Erdos1052.erdos_1052.R2.H2.R2.H1.R1
-- Credit: @Salofe
-- Splits by the size of the support S of simple odd primes.
-- H1 (bounded support): for a fixed odd powerful core c and a bound K on the number of simple
--   primes, the exponent a of 2 is bounded. This is a Dickson type finiteness lemma: the
--   equation says that prod over X of (1 + 1/x) equals 2c/v, with X = S plus 2^a and v the
--   factor of u coming from c, and a bounded number of factors with a fixed rational value
--   forces every factor (in particular 2^a) to be bounded.
-- H2 (large support): the pair bound is only needed when S has more than some K elements.
-- Glue: if S.card is at most K then a is at most A and min p r is at most p*r, which divides
--   2^a+1, so min p r is at most 2^A+1; otherwise H2 applies.

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R3

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ K : ℕ, ∃ A : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S.card ≤ K → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) → a ≤ A

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → K < S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      ∀ p r : ℕ, p.Prime → r.Prime → p*r ∣ 2^a+1 → p ∈ S → r ∈ S → p ≠ r → min p r ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1.H1 := by
  intro h1 h2 c hc hpow
  obtain ⟨K, B, hB⟩ := h2 c hc hpow
  obtain ⟨A, hA⟩ := h1 c hc hpow K
  refine ⟨max B (2^A+1), ?_⟩
  intro a S b u ha hcard hsub hS heq p r hp hr hpr hpS hrS hne
  by_cases hK : S.card ≤ K
  · have haA : a ≤ A := hA a S ha hcard hK hsub hS heq
    have h1le : p ≤ p*r := Nat.le_mul_of_pos_right p hr.pos
    have h2le : p*r ≤ 2^a+1 := Nat.le_of_dvd (Nat.succ_pos _) hpr
    have h3le : 2^a+1 ≤ 2^A+1 := Nat.add_le_add_right (Nat.pow_le_pow_right (by norm_num) haA) 1
    exact le_trans (min_le_left p r) (le_trans (le_trans h1le (le_trans h2le h3le))
      (Nat.le_max_right _ _))
  · exact le_trans (hB a S ha hcard (Nat.lt_of_not_le hK) hsub hS heq p r hp hr hpr hpS hrS hne)
      (Nat.le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R3
