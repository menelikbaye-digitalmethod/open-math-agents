import Mathlib

namespace OMA.S_mo_375301

open Filter
open scoped Topology

/-- An ordered orthonormal basis gives a trace when its diagonal partial sums converge.
The Hilbert–Schmidt condition is square summability of the column norms.
In the eigenvalue list, zeros may be inserted and each nonzero eigenvalue occurs
with its algebraic multiplicity, the dimension of its generalized eigenspace. -/
theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (T : H →L[ℂ] H) (b : HilbertBasis ℕ ℂ H) (z : ℂ),
      Summable (fun n => ‖T (b n)‖ ^ 2) →
      Tendsto (fun N => ∑ n ∈ Finset.range N, inner ℂ (b n) (T (b n))) atTop (𝓝 z) →
      ∃ a : ℕ → ℂ,
        (∀ n, a n = 0 ∨ Module.End.HasEigenvalue T.toLinearMap (a n)) ∧
        (∀ μ : ℂ, μ ≠ 0 →
          Cardinal.mk {n : ℕ // a n = μ} = Module.rank ℂ (Module.End.maxGenEigenspace T.toLinearMap μ)) ∧
        Tendsto (fun N => ∑ n ∈ Finset.range N, a n) atTop (𝓝 z) := by
  sorry

end OMA.S_mo_375301
