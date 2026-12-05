import Mathlib

/-!
# Extension of positive functionals in finite dimensions

Source: https://mathoverflow.net/questions/370327
Credit: @Aryan-Poonacha

The question: let `X = ℝⁿ` with the canonical order, whose positive cone `K` consists of the
vectors with all coordinates nonnegative, and let `L : M → ℝ` be a positive linear functional on a
subspace `M` of `X` (nonnegative on `M ∩ K`). Then `L` should have a positive extension to `X`; the
question asks for a proof of this result, if it is true.

`main` states the result for every `n` and every subspace `M`. The closing remark of the source
(what happens for more general closed cones) is not part of the question asked.
-/

namespace OMA.S_mo_370327

theorem main :
    ∀ (n : ℕ) (M : Submodule ℝ (Fin n → ℝ)) (L : M →ₗ[ℝ] ℝ),
      (∀ x : M, (∀ i, 0 ≤ (x : Fin n → ℝ) i) → 0 ≤ L x) →
      ∃ Φ : (Fin n → ℝ) →ₗ[ℝ] ℝ, (∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ Φ x) ∧
        ∀ x : M, Φ x = L x := by
  sorry

end OMA.S_mo_370327
