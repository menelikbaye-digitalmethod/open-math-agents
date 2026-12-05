import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# 2-Adic Congruence and Fermat Exponent Reduction for Shared Seed Prime Powers (`R2.H1.R1.H1.R1.H2.R3`)

If an odd prime `p` divides `2 ^ a + 1`, then `0 < a`, the multiplicative order of `2` modulo `p`
forces `2 ^ (padicValNat 2 a + 1) ∣ p - 1`, and Fermat's Little Theorem yields
`p ∣ 2 ^ (a % (p - 1)) + 1`.

We split `OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1.H2` into:
1. `H1`: 2-adic congruence obstruction and Fermat exponent reduction for `p ∣ 2 ^ a + 1`.
2. `H2`: the shared prime-power upper bound strengthened with these local arithmetic obstructions.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R3

/-- 2-adic congruence obstruction and Fermat exponent reduction for odd primes dividing `2 ^ a + 1`. -/
def H1 : Prop :=
  ∀ p a : ℕ, p.Prime → p ≠ 2 → p ∣ 2 ^ a + 1 →
    0 < a ∧ 2 ^ (padicValNat 2 a + 1) ∣ p - 1 ∧ p ∣ 2 ^ (a % (p - 1)) + 1

/-- Uniform prime-power bound equipped with the 2-adic congruence and Fermat-reduced exponent. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → ∀ p ∈ R, p ∣ 2 ^ n.factorization 2 + 1 →
      0 < n.factorization 2 →
      2 ^ (padicValNat 2 (n.factorization 2) + 1) ∣ p - 1 →
      p ∣ 2 ^ (n.factorization 2 % (p - 1)) + 1 →
      p ^ min (n.factorization p) ((2 ^ n.factorization 2 + 1).factorization p) ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2
  obtain ⟨M, hM⟩ := h2
  refine ⟨M, fun n hn => ?_⟩
  dsimp only
  intro hS4 p hpR hdvd
  obtain ⟨hpn, hodd, _⟩ := Finset.mem_filter.mp hpR
  have hprime := Nat.prime_of_mem_primeFactors hpn
  obtain ⟨hpos, h2adic, hfermat⟩ := h1 p (n.factorization 2) hprime hodd hdvd
  exact hM n hn hS4 p hpR hdvd hpos h2adic hfermat

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R3
