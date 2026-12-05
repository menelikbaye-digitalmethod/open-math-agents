import Mathlib

/-!
# cotype properties of measures

Source: https://mathoverflow.net/questions/275537
Credit: @Andyi955

Let `K` be a compact Hausdorff space and let `M(K) = C(K)*` be the Banach space of bounded
complex Radon measures on `K`, equipped with the total variation norm `‖μ‖ = |μ|(K)`.
The question asks whether `M(K)` has Rademacher cotype 2: there exists a constant `C > 0`
such that for every finite sequence `μ₁, ..., μₙ ∈ M(K)`,
`(∑ k, ‖μ_k‖^2)^(1/2) ≤ C * (E_ε ‖∑ k, ε_k μ_k‖^2)^(1/2)`,
where `(ε_k)` are independent Rademacher signs taking values `±1` uniformly.

Conventions:
* A bounded complex Radon measure on `K` is formalized as a complex Borel measure
  `μ : MeasureTheory.ComplexMeasure K` whose total variation measure `μ.variation` is regular
  (`MeasureTheory.Measure.Regular`).
* The total variation norm is `tvNorm μ = (μ.variation Set.univ).toReal`, which coincides with
  the dual norm on `C(K)*` by the Riesz-Markov-Kakutani representation theorem.
* The expectation over `n` independent Rademacher functions `ε_1, ..., ε_n` is written as the
  uniform average over all `2^n` sign assignments `ε : Fin n → Bool`.
-/

namespace OMA.S_mo_275537

/-- The total variation norm of a complex measure `μ`, given by `|μ|(K)`. -/
noncomputable def tvNorm {K : Type*} [MeasurableSpace K]
    (μ : MeasureTheory.ComplexMeasure K) : ℝ :=
  (μ.variation Set.univ).toReal

/-- The `k`-th Rademacher sign (`+1` or `-1`) determined by `ε : Fin n → Bool`. -/
def rademacherSign {n : ℕ} (ε : Fin n → Bool) (k : Fin n) : ℝ :=
  if ε k then 1 else -1

/-- For every compact Hausdorff space `K`, the space `M(K)` of bounded complex Radon measures
on `K` has Rademacher cotype 2. -/
theorem main :
    ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K]
      [MeasurableSpace K] [BorelSpace K],
      ∃ C : ℝ, 0 < C ∧
        ∀ (n : ℕ) (μ : Fin n → MeasureTheory.ComplexMeasure K),
          (∀ k : Fin n, (μ k).variation.Regular) →
          Real.sqrt (∑ k : Fin n, tvNorm (μ k) ^ 2) ≤
            C * Real.sqrt
              ((∑ ε : Fin n → Bool,
                tvNorm (∑ k : Fin n, rademacherSign ε k • μ k) ^ 2) / (2 : ℝ) ^ n) := by
  sorry

end OMA.S_mo_275537
