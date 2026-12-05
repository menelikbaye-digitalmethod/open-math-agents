import Mathlib

namespace OMA.S_arxiv_2010_15941

open NumberField IsDedekindDomain
open scoped NNReal

/-- The sole finite critical point of the unicritical polynomial is zero. -/
private def isPCF {L : Type} [Field L] (d : ℕ) (c : L) : Prop :=
  ∃ m n : ℕ, m < n ∧ ((fun z : L => z ^ d + c)^[m]) 0 =
    ((fun z : L => z ^ d + c)^[n]) 0

/-- Finite places are represented by nonzero prime ideals in the ring
of integers. The restriction of the valuation to that ring determines
its center, and inequalities at one are invariant under normalization. -/
private def integralRelativeTo {K : Type} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (RingOfIntegers K)))
    (α c : AlgebraicClosure K) : Prop :=
  ∀ v : HeightOneSpectrum (RingOfIntegers K), v ∉ S →
    ∀ w : Valuation (AlgebraicClosure K) ℝ≥0,
      (∀ x : RingOfIntegers K, w (algebraMap K (AlgebraicClosure K) (x : K)) ≤ 1) →
      (∀ x : RingOfIntegers K,
        w (algebraMap K (AlgebraicClosure K) (x : K)) < 1 ↔ x ∈ v.asIdeal) →
      ∀ σ τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
        (w (τ α) ≤ 1 → 1 ≤ w (σ c - τ α)) ∧
          (1 < w (τ α) → w (σ c) ≤ 1)

/-- Benedetto and Ih, arXiv:2010.15941, Conjecture 1.2.
With the archimedean places included in S, only the finite places
outside S enter the relative integrality condition. -/
theorem main :
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ S : Finset (HeightOneSpectrum (RingOfIntegers K)),
    ∀ d : ℕ, 2 ≤ d → ∀ α : AlgebraicClosure K, ¬ isPCF d α →
      {c : AlgebraicClosure K | isPCF d c ∧ integralRelativeTo S α c}.Finite := by
  sorry

end OMA.S_arxiv_2010_15941
