import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2

/-!
# Odd-powerful core decomposition, unique squarefree completion, and abundancy deficit reduction

We reduce `Erdos1052.erdos_1052.R2.H1.R2.H1` (bounding the repeated odd prime radical) via the
odd-powerful core `c = ∏ q ∈ R, q ^ e_q` and its unique squarefree completion `S`:
- `H1`: `c` is odd, every `q ∈ R` is an odd prime with `2 ≤ e_q`, `S ⊆ Finset.Icc 3 u` solves
  `u * ∏ p ∈ S, (1 + p) = (2 * b) * ∏ p ∈ S, p` (where `b = 2 ^ a * c` and
  `u = (1 + 2 ^ a) * ∏ q ∈ R, (1 + q ^ e_q)`), and `S` is the unique odd-prime squarefree
  completion for `(b, u)`.
- `H2`: `(∏ q ∈ R, q) ^ 2 ≤ c`, the repeated-core abundancy factor is at most `4 / 3`, and
  the target completion ratio `(2 * b : ℚ) / (u : ℚ)` equals `∏ p ∈ S, (1 + p ^ (-1))` and
  satisfies `4 / 3 ≤ (2 * b : ℚ) / (u : ℚ)`.
- `H3`: uniform bound on the radical `∏ p ∈ R, p` given this core decomposition, uniqueness,
  and rational abundancy deficit pinching.

Credit: @DPS0340
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3

/-- Odd-powerful core decomposition, finite support interval `S ⊆ Icc 3 u`, and uniqueness
of the odd squarefree completion `S`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ q ∈ R, q ^ n.factorization q
    let b := 2 ^ n.factorization 2 * c
    let u := (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q))
    4 ≤ S.card →
    Odd c ∧
    (∀ q ∈ R, q.Prime ∧ 3 ≤ q ∧ 2 ≤ n.factorization q) ∧
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) ∧
    S ⊆ Finset.Icc 3 u ∧
    ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ≠ 2) →
      u * (∏ p ∈ T, (1 + p)) = (2 * b) * (∏ p ∈ T, p) → T = S

/-- Squared-radical bound against the odd-powerful core `c`, repeated-core abundancy upper
bound `≤ 4 / 3`, and lower bound `4 / 3 ≤ (2 * b) / u = ∏ p ∈ S, (1 + p ^ (-1))`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ q ∈ R, q ^ n.factorization q
    let b := 2 ^ n.factorization 2 * c
    let u := (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q))
    4 ≤ S.card →
    (∀ q ∈ R, q.Prime ∧ 3 ≤ q ∧ 2 ≤ n.factorization q) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    (∏ q ∈ R, q) ^ 2 ≤ c ∧
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ 4 / 3 ∧
    (2 * (b : ℚ)) / (u : ℚ) = ∏ p ∈ S, (1 + (p : ℚ)⁻¹) ∧
    (4 / 3 : ℚ) ≤ (2 * (b : ℚ)) / (u : ℚ)

/-- Uniform bound on the radical `∏ p ∈ R, p` under the core decomposition, unique squarefree
completion, and rational abundancy deficit bounds. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ q ∈ R, q ^ n.factorization q
    let b := 2 ^ n.factorization 2 * c
    let u := (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q))
    4 ≤ S.card →
    Odd c →
    S ⊆ Finset.Icc 3 u →
    (∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ≠ 2) →
      u * (∏ p ∈ T, (1 + p)) = (2 * b) * (∏ p ∈ T, p) → T = S) →
    (∏ q ∈ R, q) ^ 2 ≤ c →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ 4 / 3 →
    (4 / 3 : ℚ) ≤ (2 * (b : ℚ)) / (u : ℚ) →
    (∏ p ∈ R, p) ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2.H1 := by
  intro h1 h2 h3
  obtain ⟨B, hB⟩ := h3
  refine ⟨B, fun n hn h4 => ?_⟩
  obtain ⟨hodd, hRpr, hbal, hSsub, huniq⟩ := h1 n hn h4
  obtain ⟨hrad, hRle, _, hrat43⟩ := h2 n hn h4 hRpr hbal
  exact hB n hn h4 hodd hSsub huniq hrad hRle hrat43

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R3
