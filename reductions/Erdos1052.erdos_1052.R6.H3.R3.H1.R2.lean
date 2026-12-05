import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R3

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H1_R2

open scoped BigOperators

-- Remove any two distinct prime components from the unitary divisor identity.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q →
    let S := (n.primeFactors.erase p).erase q
    (1 + p ^ n.factorization p) * (1 + q ^ n.factorization q) *
        (∏ r ∈ S, (1 + r ^ n.factorization r)) =
      2 * p ^ n.factorization p * q ^ n.factorization q *
        (∏ r ∈ S, r ^ n.factorization r)

-- The remaining prime powers are coprime to 30. Their abundancy determines
-- the missing power of two once the even exponent at five is fixed.
def H2 : Prop :=
  ∃ A : ℕ, ∀ (S : Finset ℕ) (e : ℕ → ℕ) (a b : ℕ),
    50 ≤ a → a % 4 = 2 → 0 < b → Even b →
    (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ 0 < e p ∧ p ^ e p % 3 = 1) →
    (1 + 2 ^ a) * (1 + 5 ^ b) * (∏ p ∈ S, (1 + p ^ e p)) =
      2 * 2 ^ a * 5 ^ b * (∏ p ∈ S, p ^ e p) → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R3.H1 := by
  intro hprod
  rintro ⟨A, hA⟩
  refine ⟨A, ?_⟩
  intro n hn ha hmod hthree h25 hb _ hres _ _
  have htwo := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, OMA.R_Erdos1052_erdos_1052_R6_H3_R3.two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hfive : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, dvd_trans (by decide : 5 ∣ 25) h25, hn.2.ne'⟩
  have hpos (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
  apply hA ((n.primeFactors.erase 2).erase 5) n.factorization _ _ ha hmod (hpos 5 hfive) hb
  · intro p hp
    obtain ⟨hp5, hp⟩ := Finset.mem_erase.mp hp
    obtain ⟨hp2, hp⟩ := Finset.mem_erase.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hp, hp2,
      fun he => hthree (he ▸ Nat.dvd_of_mem_primeFactors hp), hp5, hpos p hp, hres p hp hp2⟩
  · exact hprod n hn 2 htwo 5 hfive (by decide)

end OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H1_R2
