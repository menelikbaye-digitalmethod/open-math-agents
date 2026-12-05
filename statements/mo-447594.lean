import Mathlib

/-!
# Maximum number of contact points of a regular m-gon inside a regular n-gon

Source: https://mathoverflow.net/questions/447594
-- Credit: @max-otc

A regular `n`-gon contains a regular `m`-gon, with `n, m` coprime and no sides coinciding.
What is the maximum number of contact points between them (the absolute maximum, over all
`n, m` and all configurations)? The asker's guess is that the maximum is four, and that
four is attained.

Conventions: the plane is `ℂ`. A regular `n`-gon is given by center `c`, circumradius `r > 0`
and rotation `θ`, with vertices `c + r * exp(i (θ + 2π k / n))`. Its sides are the segments
between consecutive vertices, its boundary is the union of its sides, and the polygon (as a
region) is the convex hull of its vertices. "No sides coinciding" is read as: no side of the
`m`-gon overlaps a side of the `n`-gon in more than a single point. Contact points are the
points of the intersection of the two boundaries. The claim is that the set of possible
numbers of contact points has greatest element `4`.
-/

namespace OMA.S_mo_447594

/-- The `k`-th vertex of the regular `n`-gon with center `c`, circumradius `r`, rotation `θ`. -/
noncomputable def vertex (c : ℂ) (r θ : ℝ) (n k : ℕ) : ℂ :=
  c + (r : ℂ) * Complex.exp (((θ + 2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I)

/-- The `k`-th side of the regular `n`-gon. -/
noncomputable def side (c : ℂ) (r θ : ℝ) (n k : ℕ) : Set ℂ :=
  segment ℝ (vertex c r θ n k) (vertex c r θ n (k + 1))

/-- The boundary of the regular `n`-gon: the union of its sides. -/
noncomputable def boundaryPoly (c : ℂ) (r θ : ℝ) (n : ℕ) : Set ℂ :=
  ⋃ k ∈ Finset.range n, side c r θ n k

/-- The regular `n`-gon as a closed region: the convex hull of its vertices. -/
noncomputable def region (c : ℂ) (r θ : ℝ) (n : ℕ) : Set ℂ :=
  convexHull ℝ ((fun k => vertex c r θ n k) '' (Finset.range n : Set ℕ))

theorem main :
    IsGreatest
      {N : ℕ | ∃ (n m : ℕ) (c₁ c₂ : ℂ) (r₁ r₂ θ₁ θ₂ : ℝ),
        3 ≤ n ∧ 3 ≤ m ∧ Nat.Coprime n m ∧ 0 < r₁ ∧ 0 < r₂ ∧
        region c₂ r₂ θ₂ m ⊆ region c₁ r₁ θ₁ n ∧
        (∀ i ∈ Finset.range n, ∀ j ∈ Finset.range m,
          (side c₁ r₁ θ₁ n i ∩ side c₂ r₂ θ₂ m j).Subsingleton) ∧
        N = (boundaryPoly c₁ r₁ θ₁ n ∩ boundaryPoly c₂ r₂ θ₂ m).ncard}
      4 := by
  sorry

end OMA.S_mo_447594
