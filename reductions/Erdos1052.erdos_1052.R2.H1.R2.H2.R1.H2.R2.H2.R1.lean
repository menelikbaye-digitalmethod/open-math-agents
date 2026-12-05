import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R2
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorization.Basic

/-!
# 2-Adic Order Valuation & Totient Divisibility for Depth Bound (`R2.H1.R2.H2.R1.H2.R2.H2.R1`)

For an odd prime `p`, prime `q ≠ p`, exponent `k ≥ 1`, and `d = orderOf (q : ZMod (p ^ k))`:
if `d ≠ 0`, `d ∣ 2 * r`, and `¬ d ∣ r`, then:
1. `0 < r`,
2. `d ∣ p ^ (k - 1) * (p - 1)` (Euler-Lagrange totient bound for `(ZMod (p ^ k))ˣ`),
3. `padicValNat 2 d = padicValNat 2 r + 1`, and
4. `ordCompl[2] d ∣ ordCompl[2] r`.

We split `OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R2.H2` into:
1. `H1`: these exact 2-adic valuation, odd-part, and totient divisibility invariants.
2. `H2`: the depth bound conditioned on those structural order properties.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R2_H2_R1

/-- Structural totient and 2-adic parity invariants for `orderOf (q : ZMod (p ^ k))`. -/
def H1 : Prop :=
  ∀ p k q r : ℕ, p.Prime → p ≠ 2 → q.Prime → q ≠ p → 1 ≤ k →
    orderOf (q : ZMod (p ^ k)) ≠ 0 →
    orderOf (q : ZMod (p ^ k)) ∣ 2 * r →
    ¬ orderOf (q : ZMod (p ^ k)) ∣ r →
    0 < r ∧
    orderOf (q : ZMod (p ^ k)) ∣ p ^ (k - 1) * (p - 1) ∧
    padicValNat 2 (orderOf (q : ZMod (p ^ k))) = padicValNat 2 r + 1 ∧
    ordCompl[2] (orderOf (q : ZMod (p ^ k))) ∣ ordCompl[2] r

/-- Uniform depth bound conditioned on totient divisibility and 2-adic valuation parity of `orderOf`. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors, q ≠ p →
      let r := n.factorization q % Nat.totient (p ^ (D + 1))
      let d := orderOf (q : ZMod (p ^ (D + 1)))
      d ≠ 0 → d ∣ 2 * r → ¬ d ∣ r →
      0 < r → d ∣ p ^ D * (p - 1) →
      padicValNat 2 d = padicValNat 2 r + 1 →
      ordCompl[2] d ∣ ordCompl[2] r →
      False

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R2.H2 := by
  intro h1 h2
  obtain ⟨D, hD⟩ := h2
  refine ⟨D, fun n hn hcard p hp hodd q hq hqp hcond => ?_⟩
  rcases hcond with ⟨hne, hd2, hnd⟩
  have hqp_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  obtain ⟨hpos, htot, hv2, hodd_part⟩ :=
    h1 p (D + 1) q (n.factorization q % Nat.totient (p ^ (D + 1)))
      hp hodd hqp_prime hqp (Nat.succ_pos D) hne hd2 hnd
  have htot' : orderOf (q : ZMod (p ^ (D + 1))) ∣ p ^ D * (p - 1) := by
    simpa only [Nat.add_sub_cancel] using htot
  exact hD n hn hcard p hp hodd q hq hqp hne hd2 hnd hpos htot' hv2 hodd_part

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R2_H2_R1
