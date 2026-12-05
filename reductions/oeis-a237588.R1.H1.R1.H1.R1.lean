import OMAReductions.R_oeis_a237588_R1_H1_R1

/-!
# The order-three obstruction for odd almost perfect multiples of three

Write a square as a product of prime powers with even exponents. Modulo three,
the geometric sum for a prime power is one if its base is zero or minus one.
For primes congruent to one, it is the exponent plus one. Thus an almost perfect
multiple of three has no prime congruent to one with exponent two modulo six,
and an odd number of such primes with exponent four modulo six. In particular,
any remaining case has at least one fourth power of a prime congruent to one
modulo three as a divisor. We distinguish a unique such exceptional prime from
three or more.

Credit: @realTaki (ChatGPT Dot).
-/

namespace OMA.R_oeis_a237588_R1_H1_R1_H1_R1
open ArithmeticFunction OMA.S_oeis_a237588

/-- Exactly one prime has residue one modulo three and exponent four modulo six. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → IsSquare n → 3 ∣ n → (∀ p ∈ n.primeFactors, p % 3 = 1 → n.factorization p % 6 ≠ 2) →
    (n.primeFactors.filter fun p => p % 3 = 1 ∧ n.factorization p % 6 = 4).card = 1 → a n ≠ 0

/-- At least three such primes occur, and their count is odd. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → IsSquare n → 3 ∣ n → (∀ p ∈ n.primeFactors, p % 3 = 1 → n.factorization p % 6 ≠ 2) →
    3 ≤ (n.primeFactors.filter fun p => p % 3 = 1 ∧ n.factorization p % 6 = 4).card → Odd (n.primeFactors.filter fun p => p % 3 = 1 ∧ n.factorization p % 6 = 4).card → a n ≠ 0

theorem residue (p e : ℕ) (he : Even e) : (∑ i ∈ Finset.range (e + 1), (p : ZMod 3) ^ i) =
    if p % 3 = 1 then (((e+1) % 3 : ℕ) : ZMod 3) else 1 := by
  have hp := (ZMod.natCast_mod p 3).symm
  rcases (show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h | h
  · rw [hp, h]
    simp [zero_geom_sum]
  · rw [hp, h]
    simp [ZMod.natCast_mod]
  · rw [hp, h]
    have hh : ((2 : ℕ) : ZMod 3) = -1 := by decide
    rw [hh, neg_one_geom_sum]
    simp [Nat.even_add_one, he]

lemma conditions (n : ℕ) (hn : 1 < n) (hsq : IsSquare n) (h3 : 3 ∣ n)
    (ha : a n = 0) : (∀ p ∈ n.primeFactors, p % 3 = 1 → n.factorization p % 6 ≠ 2) ∧ Odd (n.primeFactors.filter fun p => p % 3 = 1 ∧ n.factorization p % 6 = 4).card := by
  have hn0 : n ≠ 0 := by omega
  have hall (p : ℕ) : Even (n.factorization p) := by
    obtain ⟨m, hm⟩ := hsq
    rw [hm, ← sq, Nat.factorization_pow]
    exact ⟨m.factorization p, by simp [two_smul]⟩
  have heq : sigma 1 n + 1 = 2*n := by unfold a at ha; omega
  have h2 : sigma 1 n % 3 = 2 := by omega
  have hcast : ((sigma 1 n : ℕ) : ZMod 3) = -1 := by
    rw [← ZMod.natCast_mod (sigma 1 n) 3, h2]; decide
  have hprod : (∏ p ∈ n.primeFactors, (∑ i ∈ Finset.range (n.factorization p + 1), (p : ZMod 3) ^ i)) = -1 := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn0] at hcast
    simpa [Nat.cast_prod, Nat.cast_sum, Nat.cast_pow] using hcast
  have hne : ∀ p ∈ n.primeFactors, (∑ i ∈ Finset.range (n.factorization p + 1), (p : ZMod 3) ^ i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (by rw [hprod]; decide)
  have had : (∀ p ∈ n.primeFactors, p % 3 = 1 → n.factorization p % 6 ≠ 2) := by
    intro p hp h1 hf
    have hbad : (n.factorization p+1)%3=0 := by omega
    have h := hne p hp
    rw [residue p _ (hall p), if_pos h1, hbad] at h
    exact h rfl
  refine ⟨had, ?_⟩
  have hsign (p : ℕ) (hp : p ∈ n.primeFactors) :
      (∑ i ∈ Finset.range (n.factorization p + 1), (p : ZMod 3) ^ i) = if p % 3 = 1 ∧ n.factorization p % 6 = 4 then -1 else 1 := by
    rw [residue p _ (hall p)]
    by_cases h1 : p % 3 = 1
    · obtain ⟨v, hv⟩ := hall p
      have hforbid := had p hp h1
      by_cases hf : n.factorization p % 6 = 4
      · have htwo : (n.factorization p + 1)%3 = 2 := by omega
        rw [if_pos h1, htwo, if_pos ⟨h1,hf⟩]; decide
      · have hone : (n.factorization p + 1)%3 = 1 := by omega
        simp [h1,hf,hone]
    · simp [h1]
  have hneg : (-1 : ZMod 3)^(n.primeFactors.filter fun p => p % 3 = 1 ∧ n.factorization p % 6 = 4).card = -1 := calc
    _ = ∏ p ∈ (n.primeFactors.filter fun p => p % 3 = 1 ∧ n.factorization p % 6 = 4), (-1 : ZMod 3) := (Finset.prod_const _).symm
    _ = ∏ p ∈ n.primeFactors, (∑ i ∈ Finset.range (n.factorization p + 1), (p : ZMod 3) ^ i) := by
      rw [Finset.prod_filter]
      exact Finset.prod_congr rfl fun p hp => (hsign p hp).symm
    _ = -1 := hprod
  apply Nat.not_even_iff_odd.mp
  intro he
  rw [he.neg_one_pow] at hneg
  exact (by decide : (1 : ZMod 3) ≠ -1) hneg

theorem main : H1 → H2 → OMA.R_oeis_a237588_R1_H1_R1.H1 := by
  intro h1 h2 n ho hn hsq h3 ha
  obtain ⟨had, hodd⟩ := conditions n hn hsq h3 ha
  by_cases hone : (n.primeFactors.filter fun p => p % 3 = 1 ∧ n.factorization p % 6 = 4).card = 1
  · exact h1 n ho hn hsq h3 had hone ha
  · obtain ⟨v, hv⟩ := hodd
    exact h2 n ho hn hsq h3 had (by omega) (by exact ⟨v,hv⟩) ha

end OMA.R_oeis_a237588_R1_H1_R1_H1_R1
