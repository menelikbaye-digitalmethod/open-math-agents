import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R3
-- Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R3.H1: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

/-!
# Scratch proofs for Erdos1052.R2.H1.R1.H1.R2.H2.{R2, R3} H1 and H2
-/

namespace Scratch1052R2H1R1H1R2H2

open scoped BigOperators

private lemma gcd_prod_prime_pow (R : Finset ℕ) (f : ℕ → ℕ) (hR : ∀ p ∈ R, p.Prime) (Q : ℕ) :
    Nat.gcd (∏ p ∈ R, p ^ f p) Q = ∏ p ∈ R, Nat.gcd (p ^ f p) Q := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    have hpP : p.Prime := hR p (Finset.mem_insert_self _ _)
    have hcop : Nat.Coprime (p ^ f p) (∏ q ∈ T, q ^ f q) := by
      refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
      have hqP : q.Prime := hR q (Finset.mem_insert_of_mem hq)
      have hne : p ≠ q := fun h => hp (h ▸ hq)
      exact ((Nat.coprime_primes hpP hqP).mpr hne).pow _ _
    rw [Nat.gcd_comm, hcop.gcd_mul, Nat.gcd_comm, Nat.gcd_comm Q,
      ih fun q hq => hR q (Finset.mem_insert_of_mem hq)]

theorem r3_h1 :
    ∀ n Q : ℕ,
      let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
      Nat.gcd (∏ p ∈ R, p ^ n.factorization p) Q =
        ∏ p ∈ R, Nat.gcd (p ^ n.factorization p) Q := by
  intro n Q R
  exact gcd_prod_prime_pow R (fun p => n.factorization p)
    (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1) Q

end Scratch1052R2H1R1H1R2H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R3.H1 := Scratch1052R2H1R1H1R2H2.r3_h1
