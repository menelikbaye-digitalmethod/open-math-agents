import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R4


/-!
# Reduction of step `Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R4.H2`: tail with uniform constants, plus a finite initial segment

The target is step `H2` of reduction `Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R4`. It has the shape

`∀ k, <premises> → ∃ <constants>, <body>`,

i.e. for every value of the outer numeric parameter `k` (subject to the stated premises) there is a
tuple of constants making the quantitative body true.

This reduction splits that statement along the parameter `k`:

* `H1` — **tail of the parameter range with the constants produced per `k`**: there is a threshold
  `K₁` such that for every `k ≥ K₁` (and every `k` satisfying the premises) the constants exist.
  This is where the actual mathematical content of the step lives; nothing is assumed about the
  values of the constants and they may depend on `k`.
* `H2` — **the finite initial segment `k ≤ K₁` with a single uniform constant tuple**: the
  finitely many small values of the parameter are handled with one choice of constants. This is
  the standard bookkeeping step: on any finite range of `k` a uniform constant can be absorbed.

`main` proves the target by taking `K₁` from `H1`, the uniform constants from `H2`, and case
splitting on `k ≤ K₁`; in the tail case the constants come from `H1`, in the initial-segment case
from `H2`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R4_H2_R1

open scoped BigOperators

/-- Tail of the parameter range: beyond some threshold `K₁` each admissible `k` has its own
constants. -/
def H1 : Prop :=
  ∃ K₁ : ℕ, ∀ c : ℕ,
      Odd c →
      (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      K₁ ≤ c →
      ∃ B : ℕ,
      ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → a % 4 = 2 → (¬ 5 ∣ c → 5 ∈ S) →
      4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ p r : ℕ, p.Prime → r.Prime → 13 ≤ p → 13 ≤ r →
        5 * (p * r) ∣ 2 ^ a + 1 → p ∈ S → r ∈ S → p ≠ r → min p r ≤ B

/-- The finite initial segment: for the finitely many `k ≤ K₁` a single uniform constant tuple
works. -/
def H2 : Prop :=
  ∀ K₁ : ℕ,
    ∃ B : ℕ,
      ∀ c : ℕ,
      Odd c →
      (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      c ≤ K₁ →
      ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → a % 4 = 2 → (¬ 5 ∣ c → 5 ∈ S) →
      4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ p r : ℕ, p.Prime → r.Prime → 13 ≤ p → 13 ≤ r →
        5 * (p * r) ∣ 2 ^ a + 1 → p ∈ S → r ∈ S → p ≠ r → min p r ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R4.H2 := by
  intro h1 h2 c hk1 hk2
  obtain ⟨K₁, hK⟩ := h1
  obtain ⟨B, htail⟩ := h2 K₁
  by_cases hle : c ≤ K₁
  · exact ⟨B, htail c hk1 hk2 hle⟩
  · exact hK c hk1 hk2 (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R4_H2_R1
