import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Multiplicative-Order Parity Reduction for Mod-`p` Source Count (`R2.H1.R2.H2.R1.H1.R1`)

For an odd prime `p`, the reduced congruence `p ∣ 1 + q ^ r` holds if and only if
`(q : ZMod p)` has nonzero multiplicative order dividing `2 * r` but not dividing `r`.

We split `OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1.H1` into:
1. `H1`: exact equivalence between `p ∣ 1 + q ^ r` and the multiplicative-order parity
   condition in `ZMod p`.
2. `H2`: the equivalent uniform bound on the number of prime-power sources phrased via
   `orderOf (q : ZMod p)`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R1

open scoped Classical

/-- Exact multiplicative-order parity characterization of `p ∣ 1 + q ^ r` for odd primes `p`. -/
def H1 : Prop :=
  ∀ p q r : ℕ, p.Prime → p ≠ 2 →
    (p ∣ 1 + q ^ r ↔
      orderOf (q : ZMod p) ≠ 0 ∧
      orderOf (q : ZMod p) ∣ 2 * r ∧
      ¬ orderOf (q : ZMod p) ∣ r)

/-- Equivalent uniform source-count bound phrased through multiplicative orders in `ZMod p`. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
      (n.primeFactors.filter (fun q => q ≠ p ∧
        orderOf (q : ZMod p) ≠ 0 ∧
        orderOf (q : ZMod p) ∣ 2 * (n.factorization q % (p - 1)) ∧
        ¬ orderOf (q : ZMod p) ∣ (n.factorization q % (p - 1)))).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1.H1 := by
  intro h1 h2
  obtain ⟨K, hK⟩ := h2
  refine ⟨K, fun n hn hcard p hp hodd => ?_⟩
  have hsub :
      n.primeFactors.filter (fun q => q ≠ p ∧ p ∣ 1 + q ^ (n.factorization q % (p - 1))) ⊆
        n.primeFactors.filter (fun q => q ≠ p ∧
          orderOf (q : ZMod p) ≠ 0 ∧
          orderOf (q : ZMod p) ∣ 2 * (n.factorization q % (p - 1)) ∧
          ¬ orderOf (q : ZMod p) ∣ (n.factorization q % (p - 1))) := by
    intro q hq
    obtain ⟨hqn, hqp, hdvd⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hqn, hqp, (h1 p q (n.factorization q % (p - 1)) hp hodd).mp hdvd⟩
  exact (Finset.card_le_card hsub).trans (hK n hn (by convert hcard) p hp hodd)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R1
