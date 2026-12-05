import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1
import Mathlib

/-!
# Structural Balance and Valuation-Slack Split (`R3`) for `Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H2.R1.H2`

Establishes unconditional structural invariants in `H1` (the 2-adic support bound, strict
simple-prime abundance `prod (p + 1) < 2 * prod p`, prime-power divisibility of `prod (p + 1)`,
and `25 ^ T.card <= prod (p + 1)`), and splits the remaining cardinality bound on purely
`S`-supplied multi-supplier primes `q >= 5` by valuation slack:
- `H2`: unit-valuation saturation `(S.filter (q | p + 1)).card = v_q(n)`.
- `H3`: higher-valuation slack `(S.filter (q | p + 1)).card < v_q(n)`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R3

/-- Unconditional 2-adic, strict simple-abundance, and shifted-product divisibility/growth bounds (`H1`). -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let T := R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
      2 ≤ (S.filter (fun p => q ∣ p + 1)).card ∧
      (S.filter (fun p => q ∣ p + 1)).card ≤ n.factorization q ∧
      n.factorization q = ∑ p ∈ S.filter (fun p => q ∣ p + 1), (p + 1).factorization q ∧
      ∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ < p₂ ∧ 2 * q ∣ p₁ + 1 ∧ 2 * q ∣ p₂ + 1 ∧ 4 * q ≤ p₂ + 1)
    4 ≤ S.card →
    (S.card + R.card ≤ n.factorization 2 + 1 ∧ 3 ≤ n.factorization 2) ∧
      (∏ p ∈ S, (p + 1)) < 2 * ∏ p ∈ S, p ∧
      (∏ q ∈ T, q ^ (n.factorization q)) ∣ (∏ p ∈ S, (p + 1)) ∧
      25 ^ T.card ≤ ∏ p ∈ S, (p + 1)

/-- Unit-valuation saturation case (`H2`): supplier count equals `v_q(n)`. -/
def H2 : Prop :=
  ∃ K1 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let T := R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
      2 ≤ (S.filter (fun p => q ∣ p + 1)).card ∧
      (S.filter (fun p => q ∣ p + 1)).card ≤ n.factorization q ∧
      n.factorization q = ∑ p ∈ S.filter (fun p => q ∣ p + 1), (p + 1).factorization q ∧
      ∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ < p₂ ∧ 2 * q ∣ p₁ + 1 ∧ 2 * q ∣ p₂ + 1 ∧ 4 * q ≤ p₂ + 1)
    4 ≤ S.card →
    S.card + R.card ≤ n.factorization 2 + 1 →
    3 ≤ n.factorization 2 →
    (∏ p ∈ S, (p + 1)) < 2 * ∏ p ∈ S, p →
    (∏ q ∈ T, q ^ (n.factorization q)) ∣ (∏ p ∈ S, (p + 1)) →
    25 ^ T.card ≤ ∏ p ∈ S, (p + 1) →
    (T.filter (fun q => (S.filter (fun p => q ∣ p + 1)).card = n.factorization q)).card ≤ K1

/-- Higher-valuation slack case (`H3`): supplier count is strictly less than `v_q(n)`. -/
def H3 : Prop :=
  ∃ K2 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let T := R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
      2 ≤ (S.filter (fun p => q ∣ p + 1)).card ∧
      (S.filter (fun p => q ∣ p + 1)).card ≤ n.factorization q ∧
      n.factorization q = ∑ p ∈ S.filter (fun p => q ∣ p + 1), (p + 1).factorization q ∧
      ∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ < p₂ ∧ 2 * q ∣ p₁ + 1 ∧ 2 * q ∣ p₂ + 1 ∧ 4 * q ≤ p₂ + 1)
    4 ≤ S.card →
    S.card + R.card ≤ n.factorization 2 + 1 →
    3 ≤ n.factorization 2 →
    (∏ p ∈ S, (p + 1)) < 2 * ∏ p ∈ S, p →
    (∏ q ∈ T, q ^ (n.factorization q)) ∣ (∏ p ∈ S, (p + 1)) →
    25 ^ T.card ≤ ∏ p ∈ S, (p + 1) →
    (T.filter (fun q => (S.filter (fun p => q ∣ p + 1)).card < n.factorization q)).card ≤ K2

/-- Combines the structural invariants `H1` with the unit-valuation (`H2`) and higher-valuation (`H3`) bounds. -/
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1.H2 := by
  rintro h1 ⟨K1, hK1⟩ ⟨K2, hK2⟩
  refine ⟨K1 + K2, fun n hn => ?_⟩
  dsimp only
  intro hS4
  obtain ⟨⟨h2adic, hv2⟩, habund, hdvd, hpow⟩ := h1 n hn hS4
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  set T := R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
    2 ≤ (S.filter (fun p => q ∣ p + 1)).card ∧
    (S.filter (fun p => q ∣ p + 1)).card ≤ n.factorization q ∧
    n.factorization q = ∑ p ∈ S.filter (fun p => q ∣ p + 1), (p + 1).factorization q ∧
    ∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ < p₂ ∧ 2 * q ∣ p₁ + 1 ∧ 2 * q ∣ p₂ + 1 ∧ 4 * q ≤ p₂ + 1)
  have hsub : T ⊆ T.filter (fun q => (S.filter (fun p => q ∣ p + 1)).card = n.factorization q) ∪
      T.filter (fun q => (S.filter (fun p => q ∣ p + 1)).card < n.factorization q) := by
    intro q hq
    have hle : (S.filter (fun p => q ∣ p + 1)).card ≤ n.factorization q :=
      (Finset.mem_filter.mp hq).2.2.2.2.1
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, heq⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, hlt⟩)
  have h1c := hK1 n hn hS4 h2adic hv2 habund hdvd hpow
  have h2c := hK2 n hn hS4 h2adic hv2 habund hdvd hpow
  calc T.card
      ≤ (T.filter (fun q => (S.filter (fun p => q ∣ p + 1)).card = n.factorization q) ∪
          T.filter (fun q => (S.filter (fun p => q ∣ p + 1)).card < n.factorization q)).card :=
        Finset.card_le_card hsub
    _ ≤ (T.filter (fun q => (S.filter (fun p => q ∣ p + 1)).card = n.factorization q)).card +
          (T.filter (fun q => (S.filter (fun p => q ∣ p + 1)).card < n.factorization q)).card :=
        Finset.card_union_le _ _
    _ ≤ K1 + K2 := add_le_add h1c h2c

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R3
