import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# 2-Adic Congruence and Fermat Base-Level Obstruction for Depth Bound (`R2.H1.R2.H2.R1.H2.R3`)

If an odd prime power `p ^ k` (`1 ≤ k`) divides `1 + q ^ r`, then `p ∣ 1 + q ^ r`, which forces:
1. `0 < r` (since `p ∤ 2`),
2. `2 ^ (padicValNat 2 r + 1) ∣ p - 1` (by comparing 2-adic valuations of `orderOf (q : ZMod p)`), and
3. `p ∣ 1 + q ^ (r % (p - 1))` (by Fermat's Little Theorem).

We split `OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1.H2` into:
1. `H1`: these three necessary local obstructions for any prime-power divisibility `p ^ k ∣ 1 + q ^ r`.
2. `H2`: the depth-exclusion bound restricted to prime powers passing all three local obstructions.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R3

/-- Necessary local 2-adic and Fermat obstructions for `p ^ k ∣ 1 + q ^ r` (`1 ≤ k`, odd prime `p`). -/
def H1 : Prop :=
  ∀ p k q r : ℕ, p.Prime → p ≠ 2 → 1 ≤ k → p ^ k ∣ 1 + q ^ r →
    0 < r ∧ 2 ^ (padicValNat 2 r + 1) ∣ p - 1 ∧ p ∣ 1 + q ^ (r % (p - 1))

/-- Uniform depth-exclusion bound conditioned on the local 2-adic and Fermat obstructions. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors, q ≠ p →
      let r := n.factorization q % Nat.totient (p ^ (D + 1))
      0 < r → 2 ^ (padicValNat 2 r + 1) ∣ p - 1 → p ∣ 1 + q ^ (r % (p - 1)) →
      ¬ p ^ (D + 1) ∣ 1 + q ^ r

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨D, hD⟩ := h2
  refine ⟨D, fun n hn hcard p hp hodd q hq hqp hdvd => ?_⟩
  obtain ⟨hpos, h2adic, hfermat⟩ :=
    h1 p (D + 1) q (n.factorization q % Nat.totient (p ^ (D + 1))) hp hodd (Nat.succ_pos D) hdvd
  exact hD n hn hcard p hp hodd q hq hqp hpos h2adic hfermat hdvd

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R3
