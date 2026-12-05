import Mathlib

/-!
# Uniform Concentration Bounds on Weighted Sum of i.i.d. Bernoulli Random Variables (MathOverflow 244525)

Let `δ_1, ..., δ_n` be i.i.d. Bernoulli random variables with `P(δ_1 = 1) = p ∈ (0, 1)`, and let
`Ω_c = {a ∈ ℝ^n | a_i ∈ [0, c / n], ∑ a_i = 1}` for `c ≥ 1`. The question asks for the best upper
bound on `P(sup_{a ∈ Ω_c} |(1 / p) ∑ δ_i a_i - 1| ≥ t)`.

Formalized here are the exact results from the MathOverflow answers (Iosif Pinelis and Christian
Remling):
1. Pointwise exact formula for the supremum: for any `d ∈ {0, 1}^n` with `k = ∑ d_i`, the set
   `{|(∑ d_i a_i) / p - 1| | a ∈ Ω_c}` has maximum
   `max |min 1 (c * k / n) - p| |max 0 (1 - c * (n - k) / n) - p| / p`.
2. Exact reduction for `0 ≤ t ≤ min 1 ((1 - p) / p)`:
   `P(t ≤ sup_{a ∈ Ω_c} |(∑ δ_i a_i) / p - 1|) = 1 - P((1 - t)p + c - 1 < c k / n < (1 + t)p)`.
3. Collapse to probability `1`: whenever `0 ≤ t ≤ min 1 (min ((1 - p) / p) ((c - 1) / (2p)))`
   (and in particular under Remling's condition `0 ≤ t ≤ min 1 (((c - 1) / (c + 1)) * (1 / p - 1))`),
   `P(∃ a ∈ Ω_c, t ≤ |(∑ δ_i a_i) / p - 1|) = 1`.

Source: https://mathoverflow.net/questions/244525
-/

namespace OMA.S_mo_244525

open MeasureTheory ProbabilityTheory Set

/-- Admissible weight vectors `a ∈ [0, c / n]^n` with `∑ a_i = 1`. -/
def admissibleWeights (n : ℕ) (c : ℝ) : Set (Fin n → ℝ) :=
  {a | (∀ i, 0 ≤ a i ∧ a i ≤ c / n) ∧ ∑ i, a i = 1}

/-- The supremum deviation `sup_{a ∈ Ω_c} |(∑ d_i a_i) / p - 1|`. -/
noncomputable def supDev (n : ℕ) (c p : ℝ) (d : Fin n → ℝ) : ℝ :=
  sSup {y : ℝ | ∃ a ∈ admissibleWeights n c, y = |(∑ i, d i * a i) / p - 1|}

/-- Exact value of the supremum deviation in terms of `k = ∑ d_i`. -/
noncomputable def exactSupDev (n : ℕ) (c p k : ℝ) : ℝ :=
  max |min 1 (c * k / n) - p| |max 0 (1 - c * (n - k) / n) - p| / p

theorem main :
    (∀ (n : ℕ), 1 ≤ n → ∀ (c p : ℝ), 1 ≤ c → 0 < p → p < 1 →
      ∀ (d : Fin n → ℝ), (∀ i, d i = 0 ∨ d i = 1) →
        supDev n c p d = exactSupDev n c p (∑ i, d i) ∧
        ∃ a ∈ admissibleWeights n c,
          |(∑ i, d i * a i) / p - 1| = exactSupDev n c p (∑ i, d i)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (n : ℕ), 1 ≤ n → ∀ (c p t : ℝ), 1 ≤ c → 0 < p → p < 1 →
      ∀ (δ : Fin n → Ω → ℝ), (∀ i, Measurable (δ i)) →
      (∀ i ω, δ i ω = 0 ∨ δ i ω = 1) → iIndepFun δ P →
      (∀ i, P {ω | δ i ω = 1} = ENNReal.ofReal p) →
      ((0 ≤ t ∧ t ≤ 1 ∧ t ≤ (1 - p) / p →
        P {ω | t ≤ supDev n c p (fun i => δ i ω)} =
          1 - P {ω | (1 - t) * p + c - 1 < c * (∑ i, δ i ω) / n ∧
            c * (∑ i, δ i ω) / n < (1 + t) * p}) ∧
      (0 ≤ t ∧ t ≤ 1 ∧ t ≤ (1 - p) / p ∧ t ≤ (c - 1) / (2 * p) →
        P {ω | ∃ a ∈ admissibleWeights n c, t ≤ |(∑ i, δ i ω * a i) / p - 1|} = 1) ∧
      (0 ≤ t ∧ t ≤ 1 ∧ t ≤ ((c - 1) / (c + 1)) * (1 / p - 1) →
        P {ω | ∃ a ∈ admissibleWeights n c, t ≤ |(∑ i, δ i ω * a i) / p - 1|} = 1))) := by
  sorry

end OMA.S_mo_244525
