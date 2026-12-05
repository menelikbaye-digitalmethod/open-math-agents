import FormalConjectures.Paper.DeGiorgi

-- Reduction DeGiorgi.DeGiorgi_four.R1 of De Giorgi's conjecture — DeGiorgi four
-- Credit: @mucoucah
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The split follows the literature for 4 ≤ n ≤ 8 (Savin, Annals of Math. 169 (2009),
-- https://doi.org/10.4007/annals.2009.169.41):
-- * H1 is Savin's theorem in dimension 4: a bounded classical solution of Δu + u - u^3 = 0 on R^4
--   with ∂₁u > 0 that tends to 1 and -1 as x₁ → +∞ and x₁ → -∞ (for every fixed other
--   coordinates) has hyperplanes as level sets. Known, not yet formalized.
-- * H2 is the open core: in dimension 4, every bounded solution with ∂₁u > 0 has these limits.
--   (Monotone bounded solutions have limits u^± as x₁ → ±∞, which are stable solutions on R^3;
--   the open question is that they are the constants ±1.)
-- All notions are inlined with Mathlib definitions only.

namespace OMA.R_DeGiorgi_DeGiorgi_four_R1

open Filter Topology InnerProductSpace
open scoped Laplacian

/-- Savin's theorem in dimension 4 (with the limits ±1 in the first direction). -/
def H1 : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin 4) → ℝ,
    ContDiff ℝ 2 u → (∃ C : ℝ, ∀ x, |u x| ≤ C) → (∀ x, Δ u x + u x - u x ^ 3 = 0) →
    (∀ x, 0 < lineDeriv ℝ u x (EuclideanSpace.single 0 1)) →
    (∀ x : EuclideanSpace ℝ (Fin 4),
      Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single 0 1)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single 0 1)) atBot (𝓝 (-1))) →
    ∀ y ∈ Set.range u, ∃ S : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 4)),
      u ⁻¹' {y} = S ∧ Module.finrank ℝ S.direction = 4 - 1

/-- In dimension 4, every bounded solution with positive first partial derivative tends to `1`
and `-1` as the first coordinate tends to `+∞` and `-∞`. -/
def H2 : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin 4) → ℝ,
    ContDiff ℝ 2 u → (∃ C : ℝ, ∀ x, |u x| ≤ C) → (∀ x, Δ u x + u x - u x ^ 3 = 0) →
    (∀ x, 0 < lineDeriv ℝ u x (EuclideanSpace.single 0 1)) →
    ∀ x : EuclideanSpace ℝ (Fin 4),
      Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single 0 1)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single 0 1)) atBot (𝓝 (-1))

theorem main : H1 → H2 → type_of% @DeGiorgi.DeGiorgi_four := by
  intro h1 h2
  unfold DeGiorgi.DeGiorgi_conclusion
  intro u ⟨hs, hp⟩
  exact h1 u hs.regular hs.bounded hs.solution hp
    (h2 u hs.regular hs.bounded hs.solution hp)

end OMA.R_DeGiorgi_DeGiorgi_four_R1
