import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Multiplicative-Order Parity Reduction mod `p ^ 2` for Erdős 1052 (`R2.H1.R2.H1.R1.H1.R2`)

For an odd prime `p`, the congruence `p ^ 2 ∣ 1 + q ^ e` holds if and only if
`q ^ e ≡ -1 [MOD p ^ 2]`, which is equivalent to `(q : ZMod (p ^ 2))` having nonzero
multiplicative order dividing `2 * e` but not dividing `e` (since `-1` is the unique
element of order `2` in `(ZMod (p ^ 2))ˣ`).

We split `OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1.H1` into:
1. `H1`: exact equivalence between `p ^ 2 ∣ 1 + q ^ e` and the multiplicative-order
   parity condition `orderOf (q : ZMod (p ^ 2)) ≠ 0 ∧ orderOf _ ∣ 2 * e ∧ ¬ orderOf _ ∣ e`.
2. `H2`: the equivalent upper bound on odd primes `p` phrased via multiplicative order
   in `ZMod (p ^ 2)`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2

/-- Exact multiplicative-order parity characterization of `p ^ 2 ∣ 1 + q ^ e` for odd primes `p`. -/
def H1 : Prop :=
  ∀ p q e : ℕ, p.Prime → p ≠ 2 →
    (p ^ 2 ∣ 1 + q ^ e ↔
      orderOf (q : ZMod (p ^ 2)) ≠ 0 ∧
      orderOf (q : ZMod (p ^ 2)) ∣ 2 * e ∧
      ¬ orderOf (q : ZMod (p ^ 2)) ∣ e)

/-- Equivalent odd-prime bound phrased through multiplicative order in `ZMod (p ^ 2)`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors,
      orderOf (q : ZMod (p ^ 2)) ≠ 0 →
      orderOf (q : ZMod (p ^ 2)) ∣ 2 * n.factorization q →
      ¬ orderOf (q : ZMod (p ^ 2)) ∣ n.factorization q → p ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1.H1 := by
  intro h1 h2
  obtain ⟨A, hA⟩ := h2
  refine ⟨A, fun n hn hcard p hp hodd q hq hdvd => ?_⟩
  obtain ⟨hne0, hd2, hnd⟩ := (h1 p q (n.factorization q) hp hodd).mp hdvd
  exact hA n hn hcard p hp hodd q hq hne0 hd2 hnd

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2
