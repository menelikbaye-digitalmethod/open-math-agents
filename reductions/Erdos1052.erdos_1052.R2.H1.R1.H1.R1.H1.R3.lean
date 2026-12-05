import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# 2-Adic Congruence and Fermat Exponent Reduction for Seed Core Support (`R2.H1.R1.H1.R1.H1.R3`)

If an odd prime `p` divides `2 ^ a + 1`, then `0 < a`, the multiplicative order of `2` modulo `p`
forces `2 ^ (padicValNat 2 a + 1) ∣ p - 1`, and Fermat's Little Theorem reduces the exponent to
`p ∣ 2 ^ (a % (p - 1)) + 1`.

We split `OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1.H1` into:
1. `H1`: for every odd prime `p` dividing `2 ^ a + 1`, we have `0 < a`,
   `2 ^ (padicValNat 2 a + 1) ∣ p - 1`, and `p ∣ 2 ^ (a % (p - 1)) + 1`.
2. `H2`: the equivalent uniform bound on the repeated odd primes in `R` dividing `2 ^ v_2(n) + 1`
   intersected with these local congruence obstructions.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R3

/-- 2-adic congruence obstruction and Fermat exponent reduction for odd primes dividing `2 ^ a + 1`. -/
def H1 : Prop :=
  ∀ p a : ℕ, p.Prime → p ≠ 2 → p ∣ 2 ^ a + 1 →
    0 < a ∧ 2 ^ (padicValNat 2 a + 1) ∣ p - 1 ∧ p ∣ 2 ^ (a % (p - 1)) + 1

/-- Uniform support-size bound strengthened by the 2-adic and Fermat obstructions on `2 ^ v_2(n) + 1`. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    (R.filter (fun p =>
      0 < n.factorization 2 ∧
      2 ^ (padicValNat 2 (n.factorization 2) + 1) ∣ p - 1 ∧
      p ∣ 2 ^ (n.factorization 2 % (p - 1)) + 1 ∧
      p ∣ 2 ^ n.factorization 2 + 1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2
  obtain ⟨K, hK⟩ := h2
  refine ⟨K, fun n hn => ?_⟩
  dsimp only
  intro hS4
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  have hsub :
      R.filter (fun p => p ∣ 2 ^ n.factorization 2 + 1) ⊆
        R.filter (fun p =>
          0 < n.factorization 2 ∧
          2 ^ (padicValNat 2 (n.factorization 2) + 1) ∣ p - 1 ∧
          p ∣ 2 ^ (n.factorization 2 % (p - 1)) + 1 ∧
          p ∣ 2 ^ n.factorization 2 + 1) := by
    intro p hp
    obtain ⟨hpR, hdvd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpn, hodd, _⟩ := Finset.mem_filter.mp hpR
    have hprime := Nat.prime_of_mem_primeFactors hpn
    obtain ⟨hpos, h2adic, hfermat⟩ := h1 p (n.factorization 2) hprime hodd hdvd
    exact Finset.mem_filter.mpr ⟨hpR, hpos, h2adic, hfermat, hdvd⟩
  exact (Finset.card_le_card hsub).trans (hK n hn hS4)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R3
