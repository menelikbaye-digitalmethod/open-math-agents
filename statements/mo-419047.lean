import Mathlib

/-!
# Is the VC-dimension of regular convex `k`-gons bounded independently of `k`?

Source: https://mathoverflow.net/questions/419047
-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

Question (Tassle, MathOverflow 419047, 2022). Let `H_k` be the family of all regular convex `k`-gons
in the plane, in every position, size and rotation (`k > 2`). A finite point set `C` is shattered by
a family `H` when every subset of `C` is the intersection of `C` with some member of `H`, and the
VC-dimension of `H` is the largest size of a shattered set. What is the VC-dimension of `H_k`?
Results of Ben-David and Lindenbaum on the similar copies of a semi-algebraic set give
`VC(H_k) = O(log k)`. The asker cannot find a matching lower bound and is not even sure that there is
no fixed upper bound independent of `k`. For homothets or translates of a fixed convex set the
VC-dimension is at most `3` (Naszódi and Taschuk), but here rotations are allowed.

`main` states that such a fixed upper bound exists: there is `N` with `VC(H_k) ≤ N` for every
`k ≥ 3`. A disproof shows that `VC(H_k)` is unbounded: for every `N` some `H_k` shatters a set of
more than `N` points.

Conventions:
* The plane is `ℂ`. The regular `k`-gon with center `c`, circumradius `r > 0` and rotation `θ` is the
  convex hull (a compact set) of the `k` points `c + r·exp(i(θ + 2πj/k))`, `j = 0, …, k - 1`.
* Shattering is stated for finite sets `C : Finset ℂ`: every `D ⊆ C` is `P ∩ C` for some polygon `P`
  in the family.
-/

namespace OMA.S_mo_419047

/-- The regular `k`-gon with center `c`, circumradius `r` and rotation `θ`: the convex hull of the
points `c + r·exp(i(θ + 2πj/k))` for `j < k`. -/
noncomputable def regularPolygon (k : ℕ) (c : ℂ) (r θ : ℝ) : Set ℂ :=
  convexHull ℝ (Set.range fun j : Fin k =>
    c + (r : ℂ) * Complex.exp (((θ + 2 * Real.pi * ((j : ℕ) : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I))

/-- The family `H_k` of all regular convex `k`-gons in the plane. -/
def regularPolygons (k : ℕ) : Set (Set ℂ) :=
  {P | ∃ c : ℂ, ∃ r θ : ℝ, 0 < r ∧ P = regularPolygon k c r θ}

/-- The family `F` shatters the finite set `C`: every subset of `C` is cut out of `C` by a member
of `F`. -/
def Shatters (F : Set (Set ℂ)) (C : Finset ℂ) : Prop :=
  ∀ D : Finset ℂ, D ⊆ C → ∃ P ∈ F, ∀ x ∈ C, x ∈ P ↔ x ∈ D

/-- The VC-dimension of the regular convex `k`-gons is bounded by a constant independent of `k`. -/
theorem main :
    ∃ N : ℕ, ∀ k : ℕ, 3 ≤ k → ∀ C : Finset ℂ, Shatters (regularPolygons k) C → C.card ≤ N := by
  sorry

end OMA.S_mo_419047
