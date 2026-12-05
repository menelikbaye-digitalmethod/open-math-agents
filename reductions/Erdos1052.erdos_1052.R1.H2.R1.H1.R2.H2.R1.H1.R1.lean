import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R1.H1
-- Credit: @tsik2011-dev

/-!
# Arithmetic half-successor invariant and small-prime vs abundancy-excess split for R1.H2.R1.H1.R2.H2.R1.H1

We reduce `OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1.H1` into three genuine steps:
- `H1`: for any simple odd prime `q ∈ n.primeFactors` (`q ∉ S`) with composite `(q + 1) / 2`,
  `n.factorization q = 1`, `(q + 1) / 2 ∣ n`, and `7 ≤ q`.
- `H2`: small/dense repeated-prime subcase (`∃ p ∈ S, p < 128 ∨ p < S.card + 3`), carrying
  `n.factorization q = 1`, `(q + 1) / 2 ∣ n`, and `7 ≤ q`.
- `H3`: large repeated-prime abundancy-excess subcase (`∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p`
  and `2101 / 2097 < ∏ p ∈ S, ((p + 1) / (p - 2 - S.card))`), carrying the same invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R1

open scoped BigOperators

/-- Simple odd prime with composite half-successor satisfies `v_q(n) = 1`, `(q + 1) / 2 ∣ n`,
and `7 ≤ q`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ∀ q ∈ n.primeFactors, q ≠ 2 → q ∉ S → ¬ ((q + 1) / 2).Prime →
    n.factorization q = 1 ∧ (q + 1) / 2 ∣ n ∧ 7 ≤ q

/-- Subcase where some repeated odd prime `p ∈ S` violates `128 ≤ p ∧ S.card + 3 ≤ p`. -/
def H2 : Prop :=
  ∀ K z : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∃ p ∈ S, p < 128 ∨ p < S.card + 3) →
    S.card ≤ K → z ∈ S →
    ∀ q ∈ n.primeFactors, q ≠ 2 → q ∉ S → ¬ ((q + 1) / 2).Prime →
    n.factorization q = 1 → (q + 1) / 2 ∣ n → 7 ≤ q → q ≤ B

/-- Subcase where all repeated odd primes satisfy `128 ≤ p ∧ S.card + 3 ≤ p`, forcing the
abundancy excess `2101 / 2097 < ∏ p ∈ S, ((p + 1) / (p - 2 - S.card))`. -/
def H3 : Prop :=
  ∀ K z : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    (2101 / 2097 : ℚ) <
      ∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ))) →
    S.card ≤ K → z ∈ S →
    ∀ q ∈ n.primeFactors, q ≠ 2 → q ∉ S → ¬ ((q + 1) / 2).Prime →
    n.factorization q = 1 → (q + 1) / 2 ∣ n → 7 ≤ q → q ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro h1 h2 h3 K z
  obtain ⟨B2, hB2⟩ := h2 K z
  obtain ⟨B3, hB3⟩ := h3 K z
  refine ⟨max B2 B3, fun n hn hsq S hS hbad hK hz q hq hq2 hqS hcomp => ?_⟩
  obtain ⟨heq1, hdvd, h7⟩ := h1 n hn S hS q hq hq2 hqS hcomp
  by_cases hsmall : ∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p
  · have hgt : (2101 / 2097 : ℚ) <
        ∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ))) := by
      by_contra hle
      exact hbad ⟨hsmall, le_of_not_gt hle⟩
    exact (hB3 n hn hsq S hS hsmall hgt hK hz q hq hq2 hqS hcomp heq1 hdvd h7).trans (le_max_right _ _)
  · have hex : ∃ p ∈ S, p < 128 ∨ p < S.card + 3 := by
      by_contra hnone
      apply hsmall
      intro p hp
      constructor
      · by_contra hp1; exact hnone ⟨p, hp, Or.inl (lt_of_not_ge hp1)⟩
      · by_contra hp2; exact hnone ⟨p, hp, Or.inr (lt_of_not_ge hp2)⟩
    exact (hB2 n hn hsq S hS hex hK hz q hq hq2 hqS hcomp heq1 hdvd h7).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R1
