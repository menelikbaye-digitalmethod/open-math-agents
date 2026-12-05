import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Round

/-!
# Lenstra's integer programming algorithm: Finding a lattice point "near the center"

Source: https://mathoverflow.net/questions/228478
Credit: @yhay81

In step 3 of Lenstra's algorithm one needs, for an LLL-reduced basis `b_1, ..., b_n` of the
lattice `τℤ^n` and a point `z ∈ ℝ^n`, a lattice point `v` with
`‖v - z‖ ≤ (1/2) √n max_i ‖b_i‖` (Euclidean norm). The question quotes the claim of a paper
that `v = ⌊τ z⌋` (componentwise floor) works, identifies `τ` with `B^{-1}` for
`B = (b_1 ... b_n)`, and says it cannot prove the claim. A comment notes that `v` is not even in
the lattice, guesses that the intended point is obtained by taking the floor of the coordinates
of `z` in the basis and mapping back, and adds that rounding to the nearest integer should be
better than floors.

Stated here: the bound fails in dimension `n = 2` for both rules, even with an LLL-reduced
basis. There are an LLL-reduced basis `b₁, b₂` of `ℝ^2` and a point `z = c₁ b₁ + c₂ b₂` such
that both `⌊c₁⌋ b₁ + ⌊c₂⌋ b₂` and `round(c₁) b₁ + round(c₂) b₂` are at distance more than
`(1/2) √2 max(‖b₁‖, ‖b₂‖)` from `z`. (Here `c = B^{-1} z = τ z` in the asker's notation; in the
example both rules give `v = 0`, which is also the literal `⌊τ z⌋`.)

LLL-reduced (with the usual parameter `3/4`) means: `b₁, b₂` are linearly independent,
`|μ| ≤ 1/2` for `μ = ⟨b₂, b₁⟩ / ‖b₁‖^2`, and the Lovász condition
`‖b₂ - μ b₁‖^2 ≥ (3/4 - μ^2) ‖b₁‖^2`. Vectors of `ℝ^2` are pairs, with the Euclidean inner
product written out.

Not stated here: Lenstra's algorithm itself and the correct way to find such a point (for
example Babai's nearest plane method).
-/

namespace OMA.S_mo_228478

/-- The Euclidean inner product on `ℝ^2`. -/
def dot (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

/-- The Euclidean norm on `ℝ^2`. -/
noncomputable def nrm (u : ℝ × ℝ) : ℝ := Real.sqrt (dot u u)

/-- `b₁, b₂` is an LLL-reduced basis of `ℝ^2` (parameter `3/4`). -/
def LLLReduced (b₁ b₂ : ℝ × ℝ) : Prop :=
  b₁.1 * b₂.2 - b₁.2 * b₂.1 ≠ 0 ∧
    |dot b₂ b₁ / dot b₁ b₁| ≤ 1 / 2 ∧
    (3 / 4 - (dot b₂ b₁ / dot b₁ b₁) ^ 2) * dot b₁ b₁ ≤
      dot (b₂ - (dot b₂ b₁ / dot b₁ b₁) • b₁) (b₂ - (dot b₂ b₁ / dot b₁ b₁) • b₁)

/-- Neither the floor nor the rounding of the coordinates gives a lattice point within
`(1/2) √n max ‖b_i‖` of `z`, already for `n = 2`. -/
theorem main :
    ∃ (b₁ b₂ z : ℝ × ℝ) (c₁ c₂ : ℝ), LLLReduced b₁ b₂ ∧ z = c₁ • b₁ + c₂ • b₂ ∧
      1 / 2 * Real.sqrt 2 * max (nrm b₁) (nrm b₂) <
        nrm ((⌊c₁⌋ : ℝ) • b₁ + (⌊c₂⌋ : ℝ) • b₂ - z) ∧
      1 / 2 * Real.sqrt 2 * max (nrm b₁) (nrm b₂) <
        nrm ((round c₁ : ℝ) • b₁ + (round c₂ : ℝ) • b₂ - z) := by
  sorry

end OMA.S_mo_228478
