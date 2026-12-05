import Mathlib

/-!
# Points on binary hemispheres of the n-sphere

Source: https://mathoverflow.net/questions/28079
Credit: @max-otc

Let `n_s ∈ {-1,1}^n` be a binary vector and `H_s = {x ∈ S^{n-1} | (x, n_s) ≥ 0}` the
associated hemisphere. The question asks for the probability that `p` independent uniformly
distributed points of `S^{n-1}` all lie in the same `H_s` (for some `s`).

Claim refuted (Steve Huntsman's comment): the problem is equivalent to determining the
probability that `p` uniformly random binary strings of length `n` all have identical `k`-th
symbol for at least one `k`. The statement below says that for all `n ≥ 1` and `p`, the two
probabilities are equal.

Conventions: the uniform measure on the sphere is the normalised
`MeasureTheory.Measure.toSphere` of Lebesgue measure on `EuclideanSpace ℝ (Fin n)`; the `p`
points are sampled from the product measure `Measure.pi`; the binary vector for
`s : Fin n → Bool` has `k`-th entry `1` if `s k` and `-1` otherwise.
-/

namespace OMA.S_mo_28079

open MeasureTheory

/-- The probability that `p` independent uniform points on `S^{n-1}` all lie in a common
binary hemisphere `H_s`. -/
noncomputable def sphereProb (n p : ℕ) : ℝ :=
  let σ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  let μ := Measure.pi (fun _ : Fin p => σ)
  (μ {x : Fin p → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
      ∃ s : Fin n → Bool, ∀ j : Fin p,
        0 ≤ ∑ k : Fin n, (x j : EuclideanSpace ℝ (Fin n)) k * (if s k then (1 : ℝ) else -1)}).toReal
    / (μ Set.univ).toReal

/-- The probability that `p` uniform random binary strings of length `n` have a common
symbol in at least one position `k`. -/
noncomputable def stringProb (n p : ℕ) : ℝ :=
  (Nat.card {f : Fin p → Fin n → Bool // ∃ k : Fin n, ∀ i j : Fin p, f i k = f j k} : ℝ)
    / (2 : ℝ) ^ (n * p)

theorem main : ∀ n p : ℕ, 1 ≤ n → sphereProb n p = stringProb n p := by
  sorry

end OMA.S_mo_28079
