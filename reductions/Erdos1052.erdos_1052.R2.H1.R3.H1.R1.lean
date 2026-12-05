import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3

/-!
# Unitary balance, two-adic cardinality bound, and cross-divisibility reduction for R2.H1.R3.H1

We reduce `Erdos1052.erdos_1052.R2.H1.R3.H1` (uniform bound on the number `R.card` of repeated
odd prime factors) into three steps:
- `H1`: `3 ≤ v_2(n)`, `R.card + 3 ≤ v_2(n)`, and the exact split unitary balance equation.
- `H2`: every `q ∈ R` satisfies `2 ≤ v_q(n)` and `q ^ v_q(n)` divides the remaining shifted
  factors of the unitary balance equation.
- `H3`: uniform bound `R.card ≤ K` given these structural invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R1

/-- Two-adic count inequality `R.card + 3 ≤ v_2(n)` and exact split unitary balance. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    3 ≤ n.factorization 2 ∧
    R.card + 3 ≤ n.factorization 2 ∧
    (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q)) * (∏ p ∈ S, (1 + p)) =
      2 ^ (n.factorization 2 + 1) * (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p)

/-- Coprime cross-divisibility for every repeated odd prime power `q ^ e_q` (`q ∈ R`). -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q)) * (∏ p ∈ S, (1 + p)) =
      2 ^ (n.factorization 2 + 1) * (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) →
    ∀ q ∈ R, 2 ≤ n.factorization q ∧ q ^ n.factorization q ∣
      (1 + 2 ^ n.factorization 2) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))

/-- Uniform bound on `R.card` under unitary balance, `R.card + 3 ≤ v_2(n)`, and cross-divisibility. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    3 ≤ n.factorization 2 →
    R.card + 3 ≤ n.factorization 2 →
    (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q)) * (∏ p ∈ S, (1 + p)) =
      2 ^ (n.factorization 2 + 1) * (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) →
    (∀ q ∈ R, 2 ≤ n.factorization q ∧ q ^ n.factorization q ∣
      (1 + 2 ^ n.factorization 2) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) →
    R.card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3.H1 := by
  intro h1 h2 h3
  obtain ⟨K, hK⟩ := h3
  refine ⟨K, fun n hn h4 => ?_⟩
  obtain ⟨ha3, hRcnt, hbal⟩ := h1 n hn h4
  have hdvd := h2 n hn h4 hbal
  exact hK n hn h4 ha3 hRcnt hbal hdvd

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R1
