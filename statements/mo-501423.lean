import Mathlib

/-!
# Stacked regular tetrahedra have distinct barycenters

Source: https://mathoverflow.net/questions/501423
Credit: @timlantin

MathOverflow question 501423 by Aaron Trout (2025-10-09). Verbatim:

  If two regular tetrahedra $S_1$ and $S_2$ in $\mathbb{R}^3$ share a triangular face $f$, we will
  say that each of them is obtained from the other by stacking over $f$. Now, choose some regular
  tetrahedron $T_0$ with unit length edges, and define $\mathbb{T}$ to be the set of all tetrahedra
  that can be obtained from $T_0$ by repeated stacking operations. Let $\mathbb{X}$ be the set of
  barycenters for these tetrahedra.

  Conjecture 1: No two distinct tetrahedra in $\mathbb{T}$ have the same barycenter.

  Conjecture 2: The set $\mathbb{X}$ of barycenters is dense in $\mathbb{R}^3$.

Which part is formalized. Only Conjecture 1, stated as true. The answer by RavenclawPrefect
(https://mathoverflow.net/a/502021) proves it. Stacking over the face `bcd` of the tetrahedron
`abcd` replaces `a` by its reflection `(2b + 2c + 2d - 3a)/3` across the plane `bcd`. Take
`T₀ = {(1,0,0), (0,1,0), (0,0,1), (1,1,1)}`, up to similarity. Along a sequence of stackings that
never immediately undoes itself, the newest vertex has 3-adic valuation exactly `-k` after `k`
steps, so the barycenter's denominators keep gaining factors of `3` and never return to that of
`T₀`. The same answer sketches Conjecture 2 (density), which is not part of this file.

Reading choices.
* A tetrahedron is its set of four vertices, a `Finset` of card `4` in `EuclideanSpace ℝ (Fin 3)`.
  It is regular with unit edges when any two distinct vertices are at distance `1`.
* "`S₁` and `S₂` share a triangular face" is read as: both are unit regular tetrahedra and they
  have exactly three vertices in common. Any three vertices of a regular tetrahedron span a face,
  so this is the same as sharing a face. Sharing exactly three vertices also makes `S₁ ≠ S₂`,
  matching "obtained ... by stacking".
* `𝕋` is the set of tetrahedra reachable from `T₀` by finitely many stackings, including `T₀`
  itself (zero stackings). This is `Relation.ReflTransGen` of the stacking relation.
* The barycenter of a tetrahedron is the average `(1/4) • ∑ v` of its four vertices.
* `T₀` is an arbitrary unit regular tetrahedron, as in the source ("choose some").
-/

namespace OMA.S_mo_501423

/-- Points of `ℝ³`. -/
abbrev P3 := EuclideanSpace ℝ (Fin 3)

/-- `T` is a regular tetrahedron with unit edges: four points at pairwise distance `1`. -/
def IsUnitRegTet (T : Finset P3) : Prop :=
  T.card = 4 ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → dist x y = 1

/-- `S₂` is obtained from `S₁` by stacking over a triangular face: both are unit regular
tetrahedra and they share exactly three vertices. -/
def Stack (S₁ S₂ : Finset P3) : Prop :=
  IsUnitRegTet S₁ ∧ IsUnitRegTet S₂ ∧ (S₁ ∩ S₂).card = 3

/-- The barycenter of a tetrahedron (average of its vertices). -/
noncomputable def barycenter (T : Finset P3) : P3 :=
  (1 / 4 : ℝ) • ∑ v ∈ T, v

/-- Conjecture 1: in the stacking class `𝕋` of a unit regular tetrahedron `T₀`, distinct
tetrahedra have distinct barycenters. -/
theorem main :
    ∀ T₀ : Finset P3, IsUnitRegTet T₀ →
      ∀ S S' : Finset P3, Relation.ReflTransGen Stack T₀ S → Relation.ReflTransGen Stack T₀ S' →
        barycenter S = barycenter S' → S = S' := by
  sorry

end OMA.S_mo_501423
