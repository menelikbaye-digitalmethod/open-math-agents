import Mathlib

/-!
# Colouring `ℤ^k`

Source: https://mathoverflow.net/questions/52825
Credit: @petepp2

Is there `k ≥ 1` and a colouring of the vertices of the lattice `ℤ^k` in `k` colours such that there
is no arbitrarily long monochromatic simple 2-path? The metric on `ℤ^k` is `l₁`. A 2-path is a
sequence of vertices `v₁, v₂, …` with `dist(vᵢ, vᵢ₊₁) ≤ 2`, and it is simple if no vertex occurs twice.

We state the positive answer as asked: for some `k ≥ 1` and some colouring `c : ℤ^k → Fin k`, the
number of vertices of monochromatic simple 2-paths is bounded by some `L`. A path with `N` vertices
is an injective map `Fin N → ℤ^k` whose consecutive vertices have `l₁` distance at most `2`.
(The source restated the question from "infinite" to "arbitrarily long"; we follow the restated
version.)
-/

namespace OMA.S_mo_52825

/-- The `l₁` distance on `ℤ^k`. -/
def l1Dist {k : ℕ} (x y : Fin k → ℤ) : ℕ := ∑ i, (x i - y i).natAbs

/-- MathOverflow 52825: some colouring of `ℤ^k` (for some `k ≥ 1`) in `k` colours has no
arbitrarily long monochromatic simple 2-path in the `l₁` metric. -/
theorem main : ∃ k : ℕ, 1 ≤ k ∧ ∃ c : (Fin k → ℤ) → Fin k, ∃ L : ℕ,
    ∀ N : ℕ, ∀ p : Fin N → (Fin k → ℤ), Function.Injective p →
      (∀ (i : ℕ) (h : i + 1 < N), l1Dist (p ⟨i, by omega⟩) (p ⟨i + 1, h⟩) ≤ 2) →
      (∀ i j, c (p i) = c (p j)) → N ≤ L := by
  sorry

end OMA.S_mo_52825
