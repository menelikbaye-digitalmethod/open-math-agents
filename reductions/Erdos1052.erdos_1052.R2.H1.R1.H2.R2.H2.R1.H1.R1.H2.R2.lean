import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1
import Mathlib

/-!
# Structural Invariants and Single-versus-Multi-Supplier Split (`R2`) for `Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H2.R1.H1.R1.H2`

Isolates the unconditional 2-adic support bound, maximum-simple-prime divisibility into the
external unitary product, and quadratic shifted-product lower bound in `H1`, while splitting
the remaining open prime bound into:
- `H2`: single quadratic supplier `2 * q ^ vq ∣ p + 1` and `2 * q ^ 2 ≤ p + 1`.
- `H3`: multiple ordered suppliers `p1 < p2` with `2 * q ∣ p1 + 1`, `2 * q ∣ p2 + 1`, and `4 * q ≤ p2 + 1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H2_R2

/-- Unconditional 2-adic cardinality bound, maximal simple-prime divisibility, and quadratic shifted-product lower bound (`H1`). -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → ∀ q ∈ R, 5 ≤ q → 2 ≤ n.factorization q →
      n.factorization q = ∑ p ∈ S.filter (fun p => q ∣ p + 1), (p + 1).factorization q →
      ((∃ p ∈ S, 2 * q ^ (n.factorization q) ∣ p + 1 ∧ 2 * q ^ 2 ≤ p + 1) ∨
        (∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ < p₂ ∧ 2 * q ∣ p₁ + 1 ∧ 2 * q ∣ p₂ + 1 ∧ 4 * q ≤ p₂ + 1)) →
      (S.card + R.card ≤ n.factorization 2 + 1 ∧ 4 ≤ n.factorization 2) ∧
        (∃ pmax ∈ S, (∀ p ∈ S, p ≤ pmax) ∧
          pmax ∣ (2 ^ (n.factorization 2) + 1) * ∏ r ∈ R, (1 + r ^ (n.factorization r))) ∧
        2 * q ^ 2 ≤ ∏ p ∈ S.filter (fun p => q ∣ p + 1), (p + 1)

/-- Single quadratic supplier prime bound (`H2`), given the structural invariants from `H1`. -/
def H2 : Prop :=
  ∃ Q1 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → ∀ q ∈ R, 5 ≤ q → 2 ≤ n.factorization q →
      n.factorization q = ∑ p ∈ S.filter (fun p => q ∣ p + 1), (p + 1).factorization q →
      S.card + R.card ≤ n.factorization 2 + 1 →
      4 ≤ n.factorization 2 →
      (∃ pmax ∈ S, (∀ p ∈ S, p ≤ pmax) ∧
        pmax ∣ (2 ^ (n.factorization 2) + 1) * ∏ r ∈ R, (1 + r ^ (n.factorization r))) →
      2 * q ^ 2 ≤ ∏ p ∈ S.filter (fun p => q ∣ p + 1), (p + 1) →
      (∃ p ∈ S, 2 * q ^ (n.factorization q) ∣ p + 1 ∧ 2 * q ^ 2 ≤ p + 1) → q ≤ Q1

/-- Multi-supplier prime bound (`H3`), given the structural invariants from `H1`. -/
def H3 : Prop :=
  ∃ Q2 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → ∀ q ∈ R, 5 ≤ q → 2 ≤ n.factorization q →
      n.factorization q = ∑ p ∈ S.filter (fun p => q ∣ p + 1), (p + 1).factorization q →
      S.card + R.card ≤ n.factorization 2 + 1 →
      4 ≤ n.factorization 2 →
      (∃ pmax ∈ S, (∀ p ∈ S, p ≤ pmax) ∧
        pmax ∣ (2 ^ (n.factorization 2) + 1) * ∏ r ∈ R, (1 + r ^ (n.factorization r))) →
      2 * q ^ 2 ≤ ∏ p ∈ S.filter (fun p => q ∣ p + 1), (p + 1) →
      (∃ p₁ ∈ S, ∃ p₂ ∈ S, p₁ < p₂ ∧ 2 * q ∣ p₁ + 1 ∧ 2 * q ∣ p₂ + 1 ∧ 4 * q ≤ p₂ + 1) → q ≤ Q2

/-- Combines the structural invariants `H1` with the single-supplier (`H2`) and multi-supplier (`H3`) bounds. -/
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1.H2 := by
  rintro h1 ⟨Q1, hQ1⟩ ⟨Q2, hQ2⟩
  refine ⟨max Q1 Q2, fun n hn => ?_⟩
  dsimp only
  intro hS4 q hqR hq5 hqfac hsum hdisj
  obtain ⟨⟨h2adic, hv2⟩, hpmax, hprod_lb⟩ := h1 n hn hS4 q hqR hq5 hqfac hsum hdisj
  rcases hdisj with hsingle | hmulti
  · exact (hQ1 n hn hS4 q hqR hq5 hqfac hsum h2adic hv2 hpmax hprod_lb hsingle).trans (le_max_left Q1 Q2)
  · exact (hQ2 n hn hS4 q hqR hq5 hqfac hsum h2adic hv2 hpmax hprod_lb hmulti).trans (le_max_right Q1 Q2)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H2_R2
