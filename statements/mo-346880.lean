import Mathlib

/-!
# Copies of $\ell_\infty^k$ in subspaces of the space of operators between $n$-dimensional Banach spaces

Source: https://mathoverflow.net/questions/346880
Credit: @jwr404

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_346880

/-- A normed space `Z` contains a `2`-isomorphic copy of `ℓ_∞^k` (`Fin k → ℝ` with its default
`sup` norm) if there is a linear map `T : (Fin k → ℝ) →ₗ[ℝ] Z` and a constant `c > 0` such that
`c * ‖x‖ ≤ ‖T x‖ ≤ 2 * c * ‖x‖` for all `x : Fin k → ℝ` (equivalently `‖T‖ * ‖T⁻¹‖ ≤ 2` on the
range of `T`). -/
def ContainsTwoIsoCopyLInf (k : ℕ) (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] : Prop :=
  ∃ (T : (Fin k → ℝ) →ₗ[ℝ] Z) (c : ℝ),
    0 < c ∧ ∀ x : Fin k → ℝ, c * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ 2 * c * ‖x‖

/-- Problem of Gideon Schechtman (Lviv Scottish Book, Vol. 2, p. 136):
Are there a positive integer `k` and an increasing function `d : ℕ → ℕ` of growth order `Ω(n²)`
such that for any `n`-dimensional real Banach spaces `X, Y`, the operator space `L(X, Y)`
contains a linear subspace `Z` of dimension `d n` containing no `2`-isomorphic copy of `ℓ_∞^k`? -/
theorem main :
    ∃ (k : ℕ) (d : ℕ → ℕ),
      0 < k ∧
      Monotone d ∧
      (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, c * (n : ℝ) ^ 2 ≤ (d n : ℝ)) ∧
      ∀ (n : ℕ) (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
        [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y],
        Module.finrank ℝ X = n →
        Module.finrank ℝ Y = n →
        ∃ Z : Submodule ℝ (X →L[ℝ] Y),
          Module.finrank ℝ Z = d n ∧ ¬ ContainsTwoIsoCopyLInf k Z := by
  sorry

end OMA.S_mo_346880
