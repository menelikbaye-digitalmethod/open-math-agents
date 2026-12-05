import Mathlib

/-!
# A universal hyperbolic cosine limit for shifted polynomial iterates

Source: https://mathoverflow.net/questions/388695

The iteration starts at index zero with z raised to the n-th power. The
proposed limit is a nonzero multiple of a hyperbolic cosine with a scaled
argument. Allow both the input and output normalizations to depend on the
two indices as they go to infinity.
-/

open Filter
open scoped Topology

namespace OMA.S_mo_388695

noncomputable def shifted (u : ℕ → ℂ) (n : ℕ) : ℕ → ℂ → ℂ
  | 0, z => z ^ n
  | m + 1, z => shifted u n m (z + 1) - u m * shifted u n m (z - 1)

theorem main :
    ∀ u : ℕ → ℂ, (∀ j, ‖u j‖ = 1 ∧ u j ≠ 1) →
      ∃ (outScale argScale : ℕ × ℕ → ℂ) (c d : ℂ), c ≠ 0 ∧
        ∀ z : ℂ,
          Tendsto (fun s : ℕ × ℕ => outScale s * shifted u s.2 s.1 (argScale s * z))
            atTop (𝓝 (c * Complex.cosh (d * z))) := by
  sorry

end OMA.S_mo_388695
