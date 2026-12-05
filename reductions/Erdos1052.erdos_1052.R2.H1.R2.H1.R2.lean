import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2

/-!
# Repeated-prime cardinality, quadratic radical divisibility, and simple-prime support bound

We reduce `Erdos1052.erdos_1052.R2.H1.R2.H1` (bounding the radical `∏ p ∈ R, p` of repeated odd
prime factors) into three steps:
- `H1`: every unitary perfect `n` with at least four simple odd prime factors satisfies
  `3 ≤ v_2(n)`, `R.card + 3 ≤ v_2(n)`, `2 ≤ v_q(n)` for every `q ∈ R`, and the exact split
  unitary balance equation.
- `H2`: the squared radical `(∏ q ∈ R, q) ^ 2` divides the shifted component product, each
  `q ^ 2` (`q ∈ R`) divides the remaining shifted factors after erasing `q`, and every simple
  odd prime `p ∈ S` satisfies `p ≤ (1 + 2 ^ a) * ∏ q ∈ R, (1 + q ^ e_q)`.
- `H3`: uniform upper bound on the radical `∏ p ∈ R, p` given these divisibility and support
  constraints.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R2

/-- Exact split balance, repeated-prime exponent lower bound `2 ≤ v_q(n)`, and two-adic
cardinality constraint `R.card + 3 ≤ v_2(n)`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    3 ≤ n.factorization 2 ∧
    R.card + 3 ≤ n.factorization 2 ∧
    (∀ q ∈ R, 2 ≤ n.factorization q) ∧
    (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q)) * (∏ p ∈ S, (1 + p)) =
      2 ^ (n.factorization 2 + 1) * (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p)

/-- Squared-radical divisibility into shifted components, per-prime coprime cross-divisibility
of `q ^ 2`, and upper bound on every simple odd prime `p ∈ S`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    (∀ q ∈ R, 2 ≤ n.factorization q) →
    (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q)) * (∏ p ∈ S, (1 + p)) =
      2 ^ (n.factorization 2 + 1) * (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) →
    (∏ q ∈ R, q) ^ 2 ∣
      (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q)) * (∏ p ∈ S, (1 + p)) ∧
    (∀ q ∈ R, q ^ 2 ∣
      (1 + 2 ^ n.factorization 2) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) ∧
    (∀ p ∈ S, p ≤ (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q)))

/-- Uniform bound on the radical `∏ p ∈ R, p` under the two-adic count bound, squared-radical
divisibility, and simple-prime support upper bound. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    3 ≤ n.factorization 2 →
    R.card + 3 ≤ n.factorization 2 →
    (∀ q ∈ R, 2 ≤ n.factorization q) →
    (∏ q ∈ R, q) ^ 2 ∣
      (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q)) * (∏ p ∈ S, (1 + p)) →
    (∀ q ∈ R, q ^ 2 ∣
      (1 + 2 ^ n.factorization 2) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) →
    (∀ p ∈ S, p ≤ (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q))) →
    (∏ p ∈ R, p) ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2.H1 := by
  intro h1 h2 h3
  obtain ⟨B, hB⟩ := h3
  refine ⟨B, fun n hn h4 => ?_⟩
  obtain ⟨ha3, hRcnt, he2, hbal⟩ := h1 n hn h4
  obtain ⟨hrad, hq2, hSbd⟩ := h2 n hn h4 he2 hbal
  exact hB n hn h4 ha3 hRcnt he2 hrad hq2 hSbd

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R2
