import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R1
import Mathlib

/-!
# Structural Product Bounds and Valuation Split (`R2`) for `Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H1.R1.H2`

Establishes the unconditional 2-adic support bound, prime-power divisibility of the
purely simple shifted product, and exponential cardinality lower bound `25 ^ T.card <= prod (p + 1)`
in `H1`, and splits the remaining cardinality bound on uniquely supplied repeated primes `q >= 5`
by valuation exponent:
- `H2`: square-exponent case `v_q(n) = 2`.
- `H3`: higher-power case `3 <= v_q(n)`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R1_H2_R2

/-- Unconditional 2-adic support bound and shifted-product divisibility/growth bounds (`H1`). -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let T := R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
      (S.filter (fun p => q ∣ p + 1)).card = 1 ∧
      ∃ p ∈ S, 2 * q ^ (n.factorization q) ∣ p + 1 ∧ 2 * q ^ 2 ≤ p + 1)
    4 ≤ S.card →
    (S.card + R.card ≤ n.factorization 2 + 1 ∧ 3 ≤ n.factorization 2) ∧
      (∏ q ∈ T, q ^ (n.factorization q)) ∣ (∏ p ∈ S, (p + 1)) ∧
      25 ^ T.card ≤ ∏ p ∈ S, (p + 1)

/-- Cardinality bound for square-exponent uniquely supplied primes `v_q(n) = 2` (`H2`). -/
def H2 : Prop :=
  ∃ K1 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let T := R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
      (S.filter (fun p => q ∣ p + 1)).card = 1 ∧
      ∃ p ∈ S, 2 * q ^ (n.factorization q) ∣ p + 1 ∧ 2 * q ^ 2 ≤ p + 1)
    4 ≤ S.card →
    S.card + R.card ≤ n.factorization 2 + 1 →
    3 ≤ n.factorization 2 →
    (∏ q ∈ T, q ^ (n.factorization q)) ∣ (∏ p ∈ S, (p + 1)) →
    25 ^ T.card ≤ (∏ p ∈ S, (p + 1)) →
    (T.filter (fun q => n.factorization q = 2)).card ≤ K1

/-- Cardinality bound for higher-power uniquely supplied primes `3 <= v_q(n)` (`H3`). -/
def H3 : Prop :=
  ∃ K2 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let T := R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
      (S.filter (fun p => q ∣ p + 1)).card = 1 ∧
      ∃ p ∈ S, 2 * q ^ (n.factorization q) ∣ p + 1 ∧ 2 * q ^ 2 ≤ p + 1)
    4 ≤ S.card →
    S.card + R.card ≤ n.factorization 2 + 1 →
    3 ≤ n.factorization 2 →
    (∏ q ∈ T, q ^ (n.factorization q)) ∣ (∏ p ∈ S, (p + 1)) →
    25 ^ T.card ≤ (∏ p ∈ S, (p + 1)) →
    (T.filter (fun q => 3 ≤ n.factorization q)).card ≤ K2

/-- Combines the structural invariants `H1` with the square-exponent (`H2`) and higher-power (`H3`) cardinality bounds. -/
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R1.H2 := by
  rintro h1 ⟨K1, hK1⟩ ⟨K2, hK2⟩
  refine ⟨K1 + K2, fun n hn => ?_⟩
  dsimp only
  intro hS4
  obtain ⟨⟨h2adic, hv2⟩, hdvd, hpow⟩ := h1 n hn hS4
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  set T := R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
    (S.filter (fun p => q ∣ p + 1)).card = 1 ∧
    ∃ p ∈ S, 2 * q ^ (n.factorization q) ∣ p + 1 ∧ 2 * q ^ 2 ≤ p + 1)
  have hsub : T ⊆ T.filter (fun q => n.factorization q = 2) ∪
      T.filter (fun q => 3 ≤ n.factorization q) := by
    intro q hq
    have hqfac : 2 ≤ n.factorization q := (Finset.mem_filter.mp hq).2.2.1
    by_cases h2 : n.factorization q = 2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, h2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, by omega⟩)
  have h1c := hK1 n hn hS4 h2adic hv2 hdvd hpow
  have h2c := hK2 n hn hS4 h2adic hv2 hdvd hpow
  calc T.card
      ≤ (T.filter (fun q => n.factorization q = 2) ∪
          T.filter (fun q => 3 ≤ n.factorization q)).card := Finset.card_le_card hsub
    _ ≤ (T.filter (fun q => n.factorization q = 2)).card +
          (T.filter (fun q => 3 ≤ n.factorization q)).card := Finset.card_union_le _ _
    _ ≤ K1 + K2 := add_le_add h1c h2c

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R1_H2_R2
