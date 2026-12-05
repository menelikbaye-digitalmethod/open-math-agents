import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# 2-Adic Congruence Obstruction and Euler-Totient Reduction for Erdős 1052 (`R2.H1.R2.H1.R1.H1.R3`)

If an odd prime `p` satisfies `p ^ 2 ∣ 1 + q ^ e`, then `q` is coprime to `p ^ 2` and
has multiplicative order modulo `p` dividing `2 * e` but not `e`. Comparing `2`-adic
valuations forces `2 ^ (padicValNat 2 e + 1) ∣ p - 1`, while Euler's theorem modulo
`p ^ 2` reduces the exponent `e` to `e % (p * (p - 1))`.

We split `OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1.H1` into:
1. `H1`: for every odd prime `p` with `p ^ 2 ∣ 1 + q ^ e`, both
   `2 ^ (padicValNat 2 e + 1) ∣ p - 1` and `p ^ 2 ∣ 1 + q ^ (e % (p * (p - 1)))` hold.
2. `H2`: the odd-prime upper bound equipped with both local arithmetic obstructions.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R3

/-- 2-adic congruence obstruction and Euler-totient exponent reduction for `p ^ 2 ∣ 1 + q ^ e`. -/
def H1 : Prop :=
  ∀ p q e : ℕ, p.Prime → p ≠ 2 → p ^ 2 ∣ 1 + q ^ e →
    2 ^ (padicValNat 2 e + 1) ∣ p - 1 ∧ p ^ 2 ∣ 1 + q ^ (e % (p * (p - 1)))

/-- Odd-prime upper bound strengthened with the 2-adic congruence and Euler-reduced exponent. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors,
      p ^ 2 ∣ 1 + q ^ n.factorization q →
      2 ^ (padicValNat 2 (n.factorization q) + 1) ∣ p - 1 →
      p ^ 2 ∣ 1 + q ^ (n.factorization q % (p * (p - 1))) → p ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1.H1 := by
  intro h1 h2
  obtain ⟨A, hA⟩ := h2
  refine ⟨A, fun n hn hcard p hp hodd q hq hdvd => ?_⟩
  obtain ⟨h2adic, heuler⟩ := h1 p q (n.factorization q) hp hodd hdvd
  exact hA n hn hcard p hp hodd q hq hdvd h2adic heuler

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R3
