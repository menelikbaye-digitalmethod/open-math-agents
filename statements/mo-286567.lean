import Mathlib

/-!
# Minimization of the volume of the image of space-filling convex polytopes under similarities

Source: https://mathoverflow.net/questions/286567
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

Let `A x = λ O x` be a similarity of `ℝⁿ` with `λ > 1` and `O` orthogonal. Let `U` be a convex
polytope that is a fundamental domain of an orientation-preserving crystallographic group `G`,
and let `A` be compatible with `G` (see the reading below). For `n ≥ 3` the source asks for the
infimum of `|A(U)| / |U|` over all such `U` and `A` (and their groups `G`). `main` states that for
every `n ≥ 3` the least admissible ratio is `2`: the ratio `2` occurs, and every admissible ratio is
at least `2`. `IsLeast` implies that the infimum is `2` (`IsLeast.csInf_eq`) and that it is
attained. The source's dimension-2 remarks and its bound `≤ 2ⁿ` are not stated separately;
the case `n = 2` has the same answer.

The reading of the compatibility condition. The source writes `A⁻¹ G A ⊂ G`. Read literally, with
maps composed right to left, this is the condition that `A⁻¹ ∘ g ∘ A ∈ G` for every `g ∈ G`, and
no `A` satisfies it: for a translation `t_v x = x + v` of `G` it gives `A⁻¹ ∘ t_v ∘ A = t_{A⁻¹ v}`,
so `A⁻¹` maps the translation lattice `Λ` of `G` (a lattice of rank `n`, by Bieberbach's first
theorem) into itself. In a basis of `Λ`, `A⁻¹` is then an integer matrix with determinant
`± λ⁻ⁿ`, whose absolute value lies strictly between `0` and `1`, which is impossible. The
infimum would range over the empty set. The source's own example does not satisfy the literal
condition either: for `A z = (1 + i) z` and the lattice `ℤ + iℤ`,
`A⁻¹ ∘ t_1 ∘ A = t_{(1 - i)/2}` is not in `G`. The source intends the condition
`A G A⁻¹ ⊆ G` (conjugation written in the other order), for three reasons. Its example satisfies
it, since `A ∘ t_v ∘ A⁻¹ = t_{(1 + i) v}` and `(1 + i)(ℤ + iℤ) ⊆ ℤ + iℤ`, and `A` maps the
half-lattice of rotation centres of `p2` into itself. Its consequence, that the vertices of
`A(U)` go into the lattice (for its square, whose vertices are lattice points), needs `A Λ ⊆ Λ`,
which follows from `A G A⁻¹ ⊆ G` and not from the literal condition.
And `A G A⁻¹ ⊆ G` is exactly the condition for `x ↦ A x` to induce a self-map of the orbifold
`ℝⁿ / G` (the tag `orbifolds`). `ConjInto` states it without inverting `A`: for every `g ∈ G`
there is `h ∈ G` with `A ∘ g = h ∘ A`, that is, `A ∘ g ∘ A⁻¹ = h`.

Conventions.
* `ℝⁿ` is `EuclideanSpace ℝ (Fin n)` and `|·|` is `volume`. Isometries are the affine isometric
  automorphisms `ℝⁿ ≃ᵃⁱ[ℝ] ℝⁿ`; every isometry of `ℝⁿ` is affine (Mazur–Ulam), so these are all
  of them. `G` is a subgroup of this group.
* Crystallographic means discrete and cocompact. Discrete is stated as: for each point `x` and
  radius `R`, only finitely many elements of `G` move `x` by at most `R` (for groups of isometries
  of `ℝⁿ` this is equivalent to being a discrete subgroup). Cocompact: a compact set meets every
  orbit. Both also follow from the tiling below by a compact `U` with nonempty interior, so they
  exclude nothing. Orientation-preserving: every element's linear part has positive determinant.
* A convex polytope is the convex hull of a finite set. `U` is a fundamental domain of `G` (the
  space-filling polytope of the source): it has nonempty interior, its images under `G` cover `ℝⁿ`,
  and the interiors of `U` and `g(U)` are disjoint for every `g ≠ 1` in `G`. This is the usual
  notion of a fundamental polytope: the images of `U` tile `ℝⁿ` (not necessarily face to face).
  A nonempty interior makes `0 < |U|`, and `U` is compact, so `|U| < ∞`. Nonempty interior is
  automatic for a fundamental domain (countably many images of a flat polytope have measure zero
  and cannot cover `ℝⁿ`), so requiring it excludes nothing. (In the source's `n = 2`
  example the square `[0,1]²` is a fundamental domain of the translation subgroup `ℤ + iℤ` of
  `p2` rather than of `p2`; the ratio is `λ² = 2` for either group.)
* `A x = c • O x` with `1 < c` (the source's `λ`) and `O : ℝⁿ ≃ₗᵢ[ℝ] ℝⁿ` a linear isometry (an
  orthogonal matrix, of either determinant). The ratio is `volume (A '' U) / volume U` in `ℝ≥0∞`.
* The source's sentence that the vertices of `A(U)` go into the lattice is a consequence it draws,
  not a further hypothesis, and is not imposed. (Imposing it could only shrink the set of ratios,
  and the ratio `2` is attained by a box whose vertices, and those of its image, lie in the
  lattice.)
-/

namespace OMA.S_mo_286567

open MeasureTheory
open scoped ENNReal

/-- Euclidean `n`-space. -/
abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- `G` is discrete: only finitely many elements move a given point by at most a given distance. -/
def IsDiscrete {n : ℕ} (G : Subgroup (Eucl n ≃ᵃⁱ[ℝ] Eucl n)) : Prop :=
  ∀ (x : Eucl n) (R : ℝ), {g : Eucl n ≃ᵃⁱ[ℝ] Eucl n | g ∈ G ∧ dist (g x) x ≤ R}.Finite

/-- `G` is cocompact: some compact set meets every orbit of `G`. -/
def IsCocompact {n : ℕ} (G : Subgroup (Eucl n ≃ᵃⁱ[ℝ] Eucl n)) : Prop :=
  ∃ K : Set (Eucl n), IsCompact K ∧ ∀ x : Eucl n, ∃ g ∈ G, g x ∈ K

/-- `G` is a crystallographic group: a discrete, cocompact group of isometries. -/
def IsCrystallographic {n : ℕ} (G : Subgroup (Eucl n ≃ᵃⁱ[ℝ] Eucl n)) : Prop :=
  IsDiscrete G ∧ IsCocompact G

/-- Every element of `G` preserves orientation: its linear part has positive determinant. -/
def IsOrientationPreserving {n : ℕ} (G : Subgroup (Eucl n ≃ᵃⁱ[ℝ] Eucl n)) : Prop :=
  ∀ g ∈ G, 0 < LinearMap.det (g.linear : Eucl n →ₗ[ℝ] Eucl n)

/-- `U` is a convex polytope: the convex hull of finitely many points. -/
def IsConvexPolytope {n : ℕ} (U : Set (Eucl n)) : Prop :=
  ∃ S : Finset (Eucl n), U = convexHull ℝ (S : Set (Eucl n))

/-- `U` is a fundamental polytope of `G`: a convex polytope with nonempty interior whose images
under `G` cover the space and have interiors disjoint from that of `U`. -/
def IsFundamentalPolytope {n : ℕ} (G : Subgroup (Eucl n ≃ᵃⁱ[ℝ] Eucl n)) (U : Set (Eucl n)) :
    Prop :=
  IsConvexPolytope U ∧ (interior U).Nonempty ∧ (⋃ g ∈ G, g '' U) = Set.univ ∧
    ∀ g ∈ G, g ≠ 1 → Disjoint (g '' interior U) (interior U)

/-- The similarity `A x = c • O x`. -/
noncomputable def sim {n : ℕ} (c : ℝ) (O : Eucl n ≃ₗᵢ[ℝ] Eucl n) (x : Eucl n) : Eucl n :=
  c • O x

/-- `A G A⁻¹ ⊆ G` for `A = sim c O`: for every `g ∈ G` some `h ∈ G` has `A ∘ g = h ∘ A`. -/
def ConjInto {n : ℕ} (G : Subgroup (Eucl n ≃ᵃⁱ[ℝ] Eucl n)) (c : ℝ)
    (O : Eucl n ≃ₗᵢ[ℝ] Eucl n) : Prop :=
  ∀ g ∈ G, ∃ h ∈ G, ∀ x : Eucl n, sim c O (g x) = h (sim c O x)

/-- The admissible ratios `|A(U)| / |U|` in dimension `n`. -/
noncomputable def ratios (n : ℕ) : Set ℝ≥0∞ :=
  {r | ∃ (G : Subgroup (Eucl n ≃ᵃⁱ[ℝ] Eucl n)) (U : Set (Eucl n)) (c : ℝ)
      (O : Eucl n ≃ₗᵢ[ℝ] Eucl n),
      IsCrystallographic G ∧ IsOrientationPreserving G ∧ IsFundamentalPolytope G U ∧ 1 < c ∧
        ConjInto G c O ∧ r = volume (sim c O '' U) / volume U}

/-- For `n ≥ 3` the least admissible ratio `|A(U)| / |U|` is `2`. -/
theorem main : ∀ n : ℕ, 3 ≤ n → IsLeast (ratios n) 2 := by
  sorry

end OMA.S_mo_286567
