import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R3
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Lifting-the-Exponent `p`-Adic Valuation Descent for Depth Bound (`R2.H1.R2.H2.R1.H2.R3.H2.R1`)

For an odd prime `p`, exponent `k ≥ 1`, and `0 < r < Nat.totient (p ^ k)` with `p ^ k ∣ 1 + q ^ r`,
lifting-the-exponent forces:
1. `padicValNat p r < k`,
2. `¬ p ∣ ordCompl[p] r`, and
3. `p ^ (k - padicValNat p r) ∣ 1 + q ^ (ordCompl[p] r)`.

We split `OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R3.H2` into:
1. `H1`: these local `p`-adic lifting invariants for `p ^ k ∣ 1 + q ^ r`.
2. `H2`: the depth-exclusion bound conditioned on these additional `p`-adic lifting invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R3_H2_R1

/-- Local lifting-the-exponent invariants for `p ^ k ∣ 1 + q ^ r` (`p ≠ 2`, `0 < r < φ(p ^ k)`). -/
def H1 : Prop :=
  ∀ p k q r : ℕ, p.Prime → p ≠ 2 → 1 ≤ k → 0 < r → r < Nat.totient (p ^ k) →
    p ^ k ∣ 1 + q ^ r →
    padicValNat p r < k ∧ ¬ p ∣ ordCompl[p] r ∧
      p ^ (k - padicValNat p r) ∣ 1 + q ^ (ordCompl[p] r)

/-- Uniform depth-exclusion bound conditioned on local 2-adic, Fermat, and `p`-adic LTE invariants. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors, q ≠ p →
      let r := n.factorization q % Nat.totient (p ^ (D + 1))
      0 < r → 2 ^ (padicValNat 2 r + 1) ∣ p - 1 → p ∣ 1 + q ^ (r % (p - 1)) →
      padicValNat p r < D + 1 → ¬ p ∣ ordCompl[p] r →
      p ^ (D + 1 - padicValNat p r) ∣ 1 + q ^ (ordCompl[p] r) →
      ¬ p ^ (D + 1) ∣ 1 + q ^ r

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R3.H2 := by
  intro h1 h2
  obtain ⟨D, hD⟩ := h2
  refine ⟨D, fun n hn hcard p hp hodd q hq hqp hpos h2adic hfermat hdvd => ?_⟩
  have htot : 0 < Nat.totient (p ^ (D + 1)) :=
    Nat.totient_pos.mpr (pow_pos hp.pos (D + 1))
  have hr_lt : n.factorization q % Nat.totient (p ^ (D + 1)) < Nat.totient (p ^ (D + 1)) :=
    Nat.mod_lt _ htot
  obtain ⟨hv, hcop, hlte⟩ :=
    h1 p (D + 1) q (n.factorization q % Nat.totient (p ^ (D + 1))) hp hodd (Nat.succ_pos D) hpos hr_lt hdvd
  exact hD n hn hcard p hp hodd q hq hqp hpos h2adic hfermat hv hcop hlte hdvd

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R3_H2_R1
