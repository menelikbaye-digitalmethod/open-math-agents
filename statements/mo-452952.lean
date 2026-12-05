import Mathlib

/-!
# Does there exist a circular sequence of equilateral right triangular prisms that "intersect nicely"?

Source: https://mathoverflow.net/questions/452952
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

Let `P ⊂ ℝ³` be the right prism `T × [0, 1]` over a closed equilateral triangle `T` of side 1.
Two congruent copies of `P` intersect nicely when (a) their intersection is a common square face
and (b) they are rotated 90° with respect to one another. The source asks whether there are a
positive integer `n` and congruent copies `P_j` (`j ∈ ℤ/nℤ`) of `P` such that (a) `P_j` and
`P_{j+1}` intersect nicely for every `j`, and (b) `P_j ∩ P_k = ∅` whenever `|j − k| ≥ 4`; it remarks
that such an `n` must satisfy `n ≥ 4`. If such a necklace exists, it further asks whether `n` must be
even and what the smallest `n` is.

`main` states the affirmative answer to the first question: such a necklace exists, in the reading
explained under "Different neighbours" below. The two follow-up questions presuppose existence and
are not stated.

Conventions.
* `prism` is the model `P`: the triangle `T` has vertices `(0,0)`, `(1,0)`, `(1/2, √3/2)` in the
  `(x₀, x₁)`-plane, written by its three edge inequalities, and the interval is `0 ≤ x₂ ≤ 1`. Its
  three square faces `squareFace i` are its intersections with the planes of its three rectangular
  sides, over the triangle edges `(0,0)–(1,0)`, `(1,0)–(1/2,√3/2)` and `(1/2,√3/2)–(0,0)`. Its axis
  (the direction of the interval factor) is `axisDir = e₂`.
* A congruent copy of `P` is `g '' prism` for an isometry `g` of `ℝ³`, taken as an affine isometry
  equivalence `E3 ≃ᵃⁱ[ℝ] E3` (every isometry of `ℝ³` onto itself is affine). Reflections are
  allowed; `P` is mirror symmetric, so this changes nothing. The family is given by one isometry
  `g j` per prism, `P_j = g j '' prism`. The square faces of `g '' prism` are the sets
  `g '' squareFace i` and its axis direction is `g.linear axisDir`. Both depend only on the set
  `g '' prism`, not on the chosen `g`: an isometry of `ℝ³` mapping `P` onto itself permutes its
  three square faces and maps the axis to `± axisDir`. So fixing one isometry per prism loses
  nothing.
* (a), "their intersection is along a common square face": `P_j ∩ P_{j+1}` equals a square face
  of `P_j` which is also a square face of `P_{j+1}`. "Rotated 90° with respect to one another": the
  two axis directions are perpendicular. Both axes lie in the common square face, so the
  alternative (parallel axes) is the mirror image of one prism in the common face, which is the
  case this condition excludes.
* (b): `|j − k|` for `j, k ∈ ℤ/nℤ` is the cyclic distance `cdist j k = min ((j−k).val) ((k−j).val)`.
  Reading `|j − k|` as the distance of the representatives in `{0, …, n−1}` would make (b) stronger
  (it would also separate `P_0` from its neighbour `P_{n−1}`), so `main` is the weaker, cyclic
  form.
* Different neighbours. Taken fully literally, (a) and (b) are satisfied by trivial back-and-forth
  families: for `n = 2`, any two prisms `P_0`, `P_1` that intersect nicely; for `n = 4` and `n = 6`,
  the family `Q, Q', Q, Q', …` (condition (b) is vacuous for `n ≤ 7`, since the cyclic distance is
  then at most 3). These contradict the source's remark that `n ≥ 4` is forced, and they are not
  necklaces: the source has in mind a closed ring of prisms in which each prism is glued to two
  different neighbours along two different square faces. `main` therefore also requires
  `P_{j−1} ≠ P_{j+1}` for every `j`. This extra requirement strengthens the existence claim, so a
  disproof of `main` refutes the intended question, not the trivial literal one. (For `n ≥ 8`
  the requirement already follows from (a) and (b): if `P_{j−1} = P_{j+1}`, then `P_{j−2}` and
  `P_{j+2}` intersect nicely with that same prism, hence they are equal or share an edge of it,
  and their cyclic distance is 4.)
-/

namespace OMA.S_mo_452952

open scoped RealInnerProductSpace

/-- Euclidean 3-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The model prism `T × [0, 1]`, where `T` is the closed equilateral triangle with vertices
`(0,0)`, `(1,0)`, `(1/2, √3/2)` (side 1). -/
def prism : Set E3 :=
  {x | 0 ≤ x 1 ∧ x 1 ≤ √3 * x 0 ∧ x 1 ≤ √3 * (1 - x 0) ∧ 0 ≤ x 2 ∧ x 2 ≤ 1}

/-- The three square faces of `prism`, over the triangle edges `(0,0)–(1,0)`,
`(1,0)–(1/2,√3/2)` and `(1/2,√3/2)–(0,0)`. -/
def squareFace : Fin 3 → Set E3
  | 0 => {x | x ∈ prism ∧ x 1 = 0}
  | 1 => {x | x ∈ prism ∧ x 1 = √3 * (1 - x 0)}
  | 2 => {x | x ∈ prism ∧ x 1 = √3 * x 0}

/-- The axis direction of `prism`: the direction of its interval factor. -/
noncomputable def axisDir : E3 := EuclideanSpace.single 2 1

/-- The congruent copies `g '' prism` and `h '' prism` intersect nicely: their intersection is a
common square face, and their axes are perpendicular. -/
def IntersectNicely (g h : E3 ≃ᵃⁱ[ℝ] E3) : Prop :=
  (∃ i i' : Fin 3, g '' prism ∩ h '' prism = g '' squareFace i ∧
      h '' squareFace i' = g '' squareFace i) ∧
    ⟪g.linear axisDir, h.linear axisDir⟫ = 0

/-- The cyclic distance between two indices in `ℤ/nℤ`. -/
def cdist {n : ℕ} (j k : ZMod n) : ℕ := min (j - k).val (k - j).val

/-- There is a necklace of `n` congruent copies of the prism: consecutive prisms intersect nicely,
prisms at cyclic distance at least 4 are disjoint, and each prism has two different neighbours. -/
theorem main : ∃ n : ℕ, 0 < n ∧ ∃ g : ZMod n → (E3 ≃ᵃⁱ[ℝ] E3),
    (∀ j, IntersectNicely (g j) (g (j + 1))) ∧
    (∀ j k, 4 ≤ cdist j k → g j '' prism ∩ g k '' prism = ∅) ∧
    (∀ j, g (j - 1) '' prism ≠ g (j + 1) '' prism) := by
  sorry

end OMA.S_mo_452952
