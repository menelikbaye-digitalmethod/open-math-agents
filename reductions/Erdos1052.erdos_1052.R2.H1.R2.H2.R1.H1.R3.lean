import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# 2-Adic Valuation Congruence Obstruction for Mod-`p` Source Count (`R2.H1.R2.H2.R1.H1.R3`)

If an odd prime `p` divides `1 + q ^ r`, then `r > 0` (since `p ∤ 2`) and the multiplicative
order of `q` modulo `p` divides both `2 * r` and `p - 1` without dividing `r`, which forces
`2 ^ (padicValNat 2 r + 1) ∣ p - 1`.

We split `OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1.H1` into:
1. `H1`: for every odd prime `p` and `p ∣ 1 + q ^ r`, both `0 < r` and
   `2 ^ (padicValNat 2 r + 1) ∣ p - 1` hold.
2. `H2`: the uniform source-count bound refined by intersecting with these two local obstructions.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3

/-- Positivity of the reduced exponent and 2-adic congruence obstruction `2 ^ (v_2(r) + 1) ∣ p - 1`. -/
def H1 : Prop :=
  ∀ p q r : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + q ^ r →
    0 < r ∧ 2 ^ (padicValNat 2 r + 1) ∣ p - 1

/-- Uniform source-count bound restricted to sources satisfying the 2-adic congruence obstruction. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
      (n.primeFactors.filter (fun q => q ≠ p ∧
        0 < n.factorization q % (p - 1) ∧
        2 ^ (padicValNat 2 (n.factorization q % (p - 1)) + 1) ∣ p - 1 ∧
        p ∣ 1 + q ^ (n.factorization q % (p - 1)))).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1.H1 := by
  intro h1 h2
  obtain ⟨K, hK⟩ := h2
  refine ⟨K, fun n hn hcard p hp hodd => ?_⟩
  have hsub :
      n.primeFactors.filter (fun q => q ≠ p ∧ p ∣ 1 + q ^ (n.factorization q % (p - 1))) ⊆
        n.primeFactors.filter (fun q => q ≠ p ∧
          0 < n.factorization q % (p - 1) ∧
          2 ^ (padicValNat 2 (n.factorization q % (p - 1)) + 1) ∣ p - 1 ∧
          p ∣ 1 + q ^ (n.factorization q % (p - 1))) := by
    intro q hq
    obtain ⟨hqn, hqp, hdvd⟩ := Finset.mem_filter.mp hq
    obtain ⟨hpos, h2adic⟩ := h1 p q (n.factorization q % (p - 1)) hp hodd hdvd
    exact Finset.mem_filter.mpr ⟨hqn, hqp, hpos, h2adic, hdvd⟩
  exact (Finset.card_le_card hsub).trans (hK n hn hcard p hp hodd)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3
