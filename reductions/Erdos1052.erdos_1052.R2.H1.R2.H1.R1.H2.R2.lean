import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Multiplicative-Order Parity Reduction mod `p` for Erdős 1052 (`R2.H1.R2.H1.R1.H2.R2`)

For an odd prime `p`, the divisibility `p ∣ 1 + q ^ e` holds if and only if
`q ^ e ≡ -1 [MOD p]`, which in the field `ZMod p` is equivalent to `(q : ZMod p)` having
nonzero multiplicative order dividing `2 * e` but not dividing `e`.

We split `OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1.H2` into:
1. `H1`: exact equivalence between `p ∣ 1 + q ^ e` and the multiplicative-order parity
   condition `orderOf (q : ZMod p) ≠ 0 ∧ orderOf (q : ZMod p) ∣ 2 * e ∧ ¬ orderOf (q : ZMod p) ∣ e`.
2. `H2`: the equivalent common-prime-divisor bound phrased via multiplicative orders in `ZMod p`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2

/-- Exact multiplicative-order parity characterization of `p ∣ 1 + q ^ e` for odd primes `p`. -/
def H1 : Prop :=
  ∀ p q e : ℕ, p.Prime → p ≠ 2 →
    (p ∣ 1 + q ^ e ↔
      orderOf (q : ZMod p) ≠ 0 ∧
      orderOf (q : ZMod p) ∣ 2 * e ∧
      ¬ orderOf (q : ZMod p) ∣ e)

/-- Equivalent odd common-divisor bound phrased through multiplicative orders in `ZMod p`. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors, ∀ r ∈ n.primeFactors,
      q ≠ r →
      orderOf (q : ZMod p) ≠ 0 →
      orderOf (q : ZMod p) ∣ 2 * n.factorization q →
      ¬ orderOf (q : ZMod p) ∣ n.factorization q →
      orderOf (r : ZMod p) ≠ 0 →
      orderOf (r : ZMod p) ∣ 2 * n.factorization r →
      ¬ orderOf (r : ZMod p) ∣ n.factorization r → p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1.H2 := by
  intro h1 h2
  obtain ⟨B, hB⟩ := h2
  refine ⟨B, fun n hn hcard p hp hodd q hq r hr hqr hq_dvd hr_dvd => ?_⟩
  obtain ⟨hq0, hq2, hqn⟩ := (h1 p q (n.factorization q) hp hodd).mp hq_dvd
  obtain ⟨hr0, hr2, hrn⟩ := (h1 p r (n.factorization r) hp hodd).mp hr_dvd
  exact hB n hn hcard p hp hodd q hq r hr hqr hq0 hq2 hqn hr0 hr2 hrn

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2
