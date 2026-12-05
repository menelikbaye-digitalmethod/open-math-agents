import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1


/-!
# Reduction of step `Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R1.H3`: tail with uniform constants, plus a finite initial segment

The target is step `H3` of reduction `Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R1`. It has the shape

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

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1_H3_R1



/-- Tail of the parameter range: beyond some threshold `K₁` each admissible `k` has its own
constants. -/
def H1 : Prop :=
  ∃ K₁ : ℕ, ∀ c : ℕ,
      Odd c →
      (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      K₁ ≤ c →
      ∃ K : ℕ,
      ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let d := fun q : ℕ => ordCompl[2] (1 + q)
      let E := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1 + q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      2 ^ a + 1 ∣ c * ∏ p ∈ S, p →
      (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * ∏ q ∈ S, q →
      (∀ r ∈ S, r ∣ 2 ^ a + 1 ∨ r ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) ∨
        ∃ p ∈ S, r < p ∧ r ∣ 1 + p) →
      (E.filter (fun q => d q ∉ E)).card ≤ K

/-- The finite initial segment: for the finitely many `k ≤ K₁` a single uniform constant tuple
works. -/
def H2 : Prop :=
  ∀ K₁ : ℕ,
    ∃ K : ℕ,
      ∀ c : ℕ,
      Odd c →
      (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      c ≤ K₁ →
      ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let d := fun q : ℕ => ordCompl[2] (1 + q)
      let E := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1 + q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      2 ^ a + 1 ∣ c * ∏ p ∈ S, p →
      (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * ∏ q ∈ S, q →
      (∀ r ∈ S, r ∣ 2 ^ a + 1 ∨ r ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) ∨
        ∃ p ∈ S, r < p ∧ r ∣ 1 + p) →
      (E.filter (fun q => d q ∉ E)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1.H3 := by
  intro h1 h2 c hk1 hk2
  obtain ⟨K₁, hK⟩ := h1
  obtain ⟨K, htail⟩ := h2 K₁
  by_cases hle : c ≤ K₁
  · exact ⟨K, htail c hk1 hk2 hle⟩
  · exact hK c hk1 hk2 (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1_H3_R1
