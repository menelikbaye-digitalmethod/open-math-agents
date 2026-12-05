import Mathlib

namespace OMA.S_arxiv_2502_00624

open Matrix
open scoped BigOperators

/-- Proposition 1, equations (4) and (5), of Feng Qi, *Expressing a Difference between
Two Hurwitz Zeta Functions in Terms of the Gauss Hypergeometric Functions*,
arXiv:2502.00624. Both inverses are finite geometric sums, with the identity
included as the constant term. -/
theorem main :
    ∀ (K : Type) [Field K] (m : ℕ) (L : Matrix (Fin m) (Fin m) K) (d : Fin m → K),
      (∀ i j, i ≤ j → L i j = 0) → (∀ i, d i ≠ 0) →
      let D := diagonal d
      (1 + L)⁻¹ = ∑ k ∈ Finset.range m, (-L) ^ k ∧
        (D + L)⁻¹ = (∑ k ∈ Finset.range m, (-(D⁻¹ * L)) ^ k) * D⁻¹ := by
  sorry

end OMA.S_arxiv_2502_00624
