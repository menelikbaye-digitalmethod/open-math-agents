import Mathlib

/-!
# Mutual hitting measures for random walk on Z/5Z

Source: https://mathoverflow.net/questions/55789
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question defines, for disjoint sets `X₁`, `X₂` in a finite irreducible Markov chain, measures `μ₁`
on `X₁` and `μ₂` on `X₂` such that (a) started from a `μ₁`-random point and run until `X₂` is first hit,
the hitting point has law `μ₂`, and (b) the same with the roles exchanged. It states the example of
the unbiased random walk on `Z/5Z` with `X₁ = {0,1}`, `X₂ = {3,4}`:
`μ₁(0) = μ₂(4) = 2/3` and `μ₁(1) = μ₂(3) = 1/3`.

Formalized here: exactly this example. The hitting distribution of `X₂` (resp. `X₁`) is encoded by its
standard characterization as the solution of the discrete Dirichlet problem: `h x y` (the probability
that the walk from `x` first hits `X₂` at `y`) equals the indicator of `x = y` on `X₂` and is the average
`(h (x+1) y + h (x-1) y) / 2` over the two neighbours off `X₂`; likewise `g` for `X₁`. For every pair
`h`, `g` of such solutions, the stated `μ₁`, `μ₂` satisfy (a) and (b) as equalities of weights.
NOT formalized: uniqueness of `μ₁`, `μ₂`, the general finite-chain statement, and the question asking
for a conceptual description of these measures.
-/

namespace OMA.S_mo_55789

theorem main : ∀ h g : ZMod 5 → ZMod 5 → ℚ,
    (∀ y x : ZMod 5, x ∈ ({3, 4} : Finset (ZMod 5)) → h x y = if x = y then 1 else 0) →
    (∀ y x : ZMod 5, x ∉ ({3, 4} : Finset (ZMod 5)) → h x y = (h (x + 1) y + h (x - 1) y) / 2) →
    (∀ y x : ZMod 5, x ∈ ({0, 1} : Finset (ZMod 5)) → g x y = if x = y then 1 else 0) →
    (∀ y x : ZMod 5, x ∉ ({0, 1} : Finset (ZMod 5)) → g x y = (g (x + 1) y + g (x - 1) y) / 2) →
    ∀ μ₁ μ₂ : ZMod 5 → ℚ,
      μ₁ 0 = 2 / 3 → μ₁ 1 = 1 / 3 → μ₂ 4 = 2 / 3 → μ₂ 3 = 1 / 3 →
      (∀ y ∈ ({3, 4} : Finset (ZMod 5)), ∑ x ∈ ({0, 1} : Finset (ZMod 5)), μ₁ x * h x y = μ₂ y) ∧
      (∀ y ∈ ({0, 1} : Finset (ZMod 5)), ∑ x ∈ ({3, 4} : Finset (ZMod 5)), μ₂ x * g x y = μ₁ y) := by
  sorry

end OMA.S_mo_55789
