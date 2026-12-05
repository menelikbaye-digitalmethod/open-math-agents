import Mathlib

/-!
# MathOverflow mo-297137: sets of points avoiding small angles

Source: https://mathoverflow.net/questions/297137
-- Credit: @max-otc

Claim (Q1, plane case, the part marked as answered "Yes" in the update): the smallest angle
of a finite point set `S` in the plane is the smallest angle of any triangle formed by three
points of `S`. For `n ≥ 3`, the maximum of this smallest angle over all `n`-point sets `S`
is `π / n` (e.g. 45° for `n = 4`, 36° for `n = 5`), and every `S` attaining the maximum is
the vertex set of a regular `n`-gon.

Conventions: the plane is `EuclideanSpace ℝ (Fin 2)`. The smallest angle of `S` is the
infimum of `EuclideanGeometry.angle a b c` (the angle at `b`) over pairwise distinct
`a b c ∈ S`. Collinear triples give angle `0`, so they are penalised. A regular `n`-gon is
the set `{c + r (cos (φ + 2πk/n), sin (φ + 2πk/n)) : k < n}` with `r > 0`.
-/

namespace OMA.S_mo_297137

/-- The smallest angle of a finite set of points in the plane: the infimum of the angles
`∠ a b c` over triples of pairwise distinct points of `S`. -/
noncomputable def smallestAngle (S : Finset (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  sInf {θ : ℝ | ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    θ = EuclideanGeometry.angle a b c}

/-- `S` is the vertex set of a regular `n`-gon. -/
def IsRegularPolygon (n : ℕ) (S : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (φ : ℝ), 0 < r ∧
    (S : Set (EuclideanSpace ℝ (Fin 2))) =
      Set.range (fun k : Fin n =>
        c + r • !₂[Real.cos (φ + 2 * Real.pi * (k : ℝ) / n),
                   Real.sin (φ + 2 * Real.pi * (k : ℝ) / n)])

theorem main : ∀ n : ℕ, 3 ≤ n →
    IsGreatest
      {θ : ℝ | ∃ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = n ∧ θ = smallestAngle S}
      (Real.pi / n) ∧
    ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = n →
      smallestAngle S = Real.pi / n → IsRegularPolygon n S := by
  sorry

end OMA.S_mo_297137
