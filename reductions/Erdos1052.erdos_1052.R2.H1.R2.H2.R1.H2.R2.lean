import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Prime-Power Multiplicative-Order Parity Reduction for Depth Bound (`R2.H1.R2.H2.R1.H2.R2`)

For an odd prime `p` and exponent `k ≥ 1`, the congruence `p ^ k ∣ 1 + q ^ r` holds if and
only if `(q : ZMod (p ^ k))` has nonzero multiplicative order dividing `2 * r` but not `r`.

We split `OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1.H2` into:
1. `H1`: exact prime-power multiplicative-order parity characterization of `p ^ k ∣ 1 + q ^ r`.
2. `H2`: the equivalent uniform depth bound phrased directly via `orderOf (q : ZMod (p ^ (D + 1)))`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R2

/-- Exact multiplicative-order parity characterization of `p ^ k ∣ 1 + q ^ r` for odd primes `p` and `1 ≤ k`. -/
def H1 : Prop :=
  ∀ p k q r : ℕ, p.Prime → p ≠ 2 → 1 ≤ k →
    (p ^ k ∣ 1 + q ^ r ↔
      orderOf (q : ZMod (p ^ k)) ≠ 0 ∧
      orderOf (q : ZMod (p ^ k)) ∣ 2 * r ∧
      ¬ orderOf (q : ZMod (p ^ k)) ∣ r)

/-- Equivalent uniform depth bound phrased through multiplicative order in `ZMod (p ^ (D + 1))`. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors, q ≠ p →
      ¬ (orderOf (q : ZMod (p ^ (D + 1))) ≠ 0 ∧
         orderOf (q : ZMod (p ^ (D + 1))) ∣ 2 * (n.factorization q % Nat.totient (p ^ (D + 1))) ∧
         ¬ orderOf (q : ZMod (p ^ (D + 1))) ∣ (n.factorization q % Nat.totient (p ^ (D + 1))))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨D, hD⟩ := h2
  refine ⟨D, fun n hn hcard p hp hodd q hq hqp hdvd => ?_⟩
  exact hD n hn hcard p hp hodd q hq hqp
    ((h1 p (D + 1) q (n.factorization q % Nat.totient (p ^ (D + 1))) hp hodd (Nat.succ_pos D)).mp hdvd)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R2
