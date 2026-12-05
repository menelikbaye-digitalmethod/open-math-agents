import Mathlib

/-!
# Batched coupon collector with quota

Source: https://mathoverflow.net/questions/235585
Credit: @Nekonomist

Question (MathOverflow 235585, 2016; CC BY-SA 3.0). Coupons are drawn uniformly at random from a
collection of `n` coupons, and one wants to collect `m_i` coupons of type `i` (the coupon
collector with quota). Now the coupons are drawn by batches of `k ≤ n` distinct coupons, and
`T_{m,k}` is the number of coupons that one has to buy in order to collect `m_i` coupons of type
`i` for each `i`. Intuitively (and numerically), the expectation `𝔼[T_{m,k}]` is decreasing in
`k`; the source asks for a reference or a proof for general `k`.

`main` states that the answer is yes: `𝔼[T_{m,k}]` is non-increasing in `k`.

Translation choices:
* a batch is a uniformly random set of `k` distinct coupons, encoded by its indicator
  `Fin n → Bool`; the batches are independent (`IsUniformBatches`);
* `batchesNeeded m B ω` is the least number `t` of batches after which every type `i` has been
  received at least `m i` times (`⊤` if that never happens), and
  `T_{m,k} = k * batchesNeeded m B`: the source counts coupons bought, and its example
  `m = (2, 0)`, where `T_{m,1}` and `T_{m,2}` have the same mean, holds for coupons but not for
  batches;
* "decreasing" is read as non-increasing (`≤`), as the same example shows equality can occur;
* `m` ranges over all of `ℕⁿ` (the example has a zero quota), and `1 ≤ k ≤ k' ≤ n`;
* the expectation is the lower Lebesgue integral in `ℝ≥0∞`, so no integrability is assumed. The
  two batch processes may live on different probability spaces, since the expectation only
  depends on their law;
* only the main question is stated, not the follow-ups about random batch sizes or non-uniform
  coupon probabilities.
-/

namespace OMA.S_mo_235585

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- `B` is a sequence of independent batches, each a uniformly random set of `k` distinct coupons
among `n`, encoded by its indicator function. -/
def IsUniformBatches (n k : ℕ) {Ω : Type*} [MeasureSpace Ω] (B : ℕ → Ω → Fin n → Bool) :
    Prop :=
  (∀ t, Measurable (B t)) ∧ iIndepFun B (ℙ : Measure Ω) ∧
    ∀ (t : ℕ) (s : Fin n → Bool),
      (ℙ : Measure Ω) {ω | B t ω = s} =
        if (Finset.univ.filter fun i ↦ s i = true).card = k then ((n.choose k : ℝ≥0∞))⁻¹ else 0

/-- The number of batches needed to receive at least `m i` coupons of every type `i`: the least
`t` such that the first `t` batches contain every type `i` at least `m i` times (`⊤` if there is
no such `t`). -/
noncomputable def batchesNeeded {n : ℕ} (m : Fin n → ℕ) {Ω : Type*} (B : ℕ → Ω → Fin n → Bool)
    (ω : Ω) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : ∀ i, m i ≤ ((Finset.range t).filter fun s ↦ B s ω i = true).card), (t : ℕ∞)

/-- For batches of sizes `1 ≤ k ≤ k' ≤ n` and any quota `m`, the expected number of coupons
bought with batches of size `k'` is at most that with batches of size `k`. -/
theorem main :
    ∀ (n : ℕ) (m : Fin n → ℕ) (k k' : ℕ), 1 ≤ k → k ≤ k' → k' ≤ n →
      ∀ (Ω Ω' : Type) [MeasureSpace Ω] [MeasureSpace Ω']
        [IsProbabilityMeasure (ℙ : Measure Ω)] [IsProbabilityMeasure (ℙ : Measure Ω')]
        (B : ℕ → Ω → Fin n → Bool) (B' : ℕ → Ω' → Fin n → Bool),
        IsUniformBatches n k B → IsUniformBatches n k' B' →
          ∫⁻ ω', (k' : ℝ≥0∞) * (batchesNeeded m B' ω' : ℝ≥0∞) ≤
            ∫⁻ ω, (k : ℝ≥0∞) * (batchesNeeded m B ω : ℝ≥0∞) := by
  sorry

end OMA.S_mo_235585
