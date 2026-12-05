import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R1
import Mathlib

/-!
H1 counts support-prime divisors: for positive n, a finite set of primes
dividing n has at most n.primeFactors.card elements. H2 retains a uniform
bound on the number of distinct prime factors of the successor 1+p for
vertices reachable from a seed. The graph children of p form a subset of
those prime divisors, so H1 transfers the arithmetic bound to out-degree.
The arithmetic core counts all successor primes, including those outside
the support; this is a sufficient stronger core, not an equivalence claim.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (S : Finset ℕ) (n : ℕ), 0 < n → (∀ p ∈ S, p.Prime) →
    (S.filter (fun p => p ∣ n)).card ≤ n.primeFactors.card

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ D : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p)
      ∀ r ∈ S, r ∣ 2 ^ a + 1 → ∀ p ∈ S, reaches r p →
        (1 + p).primeFactors.card ≤ D

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R1.H1 := by
  intro hdiv hcore c hc hpower
  obtain ⟨D, hD⟩ := hcore c hc hpower
  refine ⟨D, ?_⟩
  intro a S b u ha hsize hinter hsupport hbalance reaches r hr hseed p hp hreach
  exact (hdiv S (1 + p) (by omega) (fun q hq => (hsupport q hq).1)).trans
    (hD a S ha hsize hinter hsupport hbalance r hr hseed p hp hreach)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R1_H1_R1
