import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R3

/- For a positive exponent a, a prime dividing 2^a + 1 cannot be 7 modulo 8.
Indeed, 2 is then a quadratic residue and the group of squares has odd order.
Thus for every such prime p, the valuation of 1 + p^e is at most two:
an even exponent gives 2 modulo 8 for odd p, and an odd exponent gives 1 + p
modulo 8. Apply this to the product formula for the unitary divisor sum. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    let S := (2 ^ a + 1).primeFactors
    a ≤ 2 * S.card +
      ∑ p ∈ n.primeFactors \ S, padicValNat 2 (p ^ n.factorization p + 1)

/- At most six primes are below 16. The product of the distinct prime
divisors of 2^a + 1 divides it, so each prime beyond the first six costs
at least four bits in that product. -/
def H2 : Prop :=
  ∀ a : ℕ, 4 * (2 ^ a + 1).primeFactors.card ≤ a + 25

/- Bound just the valuation supplied by the prime powers whose bases
do not divide 2^a + 1. The largest prime is excluded by hypothesis. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n P : ℕ, Erdos1052.IsUnitaryPerfect n → P ∈ n.primeFactors →
    (∀ q ∈ n.primeFactors, q ≤ P) → P ∣ 2 ^ padicValNat 2 n + 1 →
    (∑ p ∈ n.primeFactors \ (2 ^ padicValNat 2 n + 1).primeFactors,
      padicValNat 2 (p ^ n.factorization p + 1)) ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14.H2 := by
  intro hbudget hcount hrest
  obtain ⟨B, hB⟩ := hrest
  refine ⟨2 * B + 25, ?_⟩
  intro n P hn hP hmax hd
  have hb := hbudget n hn
  dsimp only at hb
  have hc := hcount (padicValNat 2 n)
  have hr := hB n P hn hP hmax hd
  omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R3
