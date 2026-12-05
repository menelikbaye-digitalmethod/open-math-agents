import Mathlib

/-!
# How many set partitions on a big cube's boundary arise from cubomino decompositions of the solid cube?

Source: https://mathoverflow.net/questions/53295
Credit: @xor2k

The post considers assemblies of an `s x s x s` cube from cubomino pieces (shapes made from one
or more unit cubes by gluing faces to faces), each piece red or blue, 'with one constraint:
like-colored puzzle pieces may not occur face-to-face. (Pieces of the same color may touch at
corners or edges.)' The pieces of an assembly partition the `s^3` unit cube locations, and this
partition restricts to a set partition of the `s^3-(s-2)^3` boundary positions.

The question, quoted:

'Question. Call a partition of the cube's boundary lattice-realizable if it occurs in some valid
puzzle assembly. Let c(s) be the number of distinct lattice-realizable set partitions of the
boundary of an s x s x s cube. How does c(s) grow as s grows? In particular, is
c(s) <= M^(s^2) for some constant M?'

`main` is the claim asked about in the last sentence: there is a constant `M` with
`c(s) <= M^(s^2)` for every `s`.

Reading choices.
* The unit cube locations are the points of `Fin s x Fin s x Fin s`; two locations are
  face-to-face when they differ by exactly one in exactly one coordinate.
* An assembly is a set partition of the locations (an equivalence relation, the classes being
  the pieces) together with a colour for every location, such that the colour is constant on
  each piece, each piece is face-connected (any two of its locations are joined by a chain of
  face-to-face locations inside the piece; this is what a cubomino shape is, and the post says
  that an assembly need not be achievable with physical pieces), and two face-to-face locations
  in different pieces have different colours.
* The boundary positions are the locations with a coordinate equal to `0` or `s - 1`. The
  boundary partition of an assembly is the restriction of its partition to the boundary
  positions (two boundary positions are in the same part when they lie in the same piece), as
  in the post: 'Within the boundary, partition parts need no longer be face-connected subsets'.
* `c s` is the number of distinct boundary partitions of assemblies.
* The constant `M` is a natural number and the bound is asked for every `s` (for a real
  constant take its ceiling; for `s = 0` the bound reads `c(0) <= 1`, which holds).

The copy of the page used (a data dump ending in April 2024) contains no answers; later answers
were not available.
-/

namespace OMA.S_mo_53295

/-- The unit cube locations of the `s x s x s` cube. -/
abbrev Cell (s : ℕ) : Type := Fin s × Fin s × Fin s

/-- Two locations are face-to-face: they differ by exactly one in exactly one coordinate. -/
def FaceAdj {s : ℕ} (a b : Cell s) : Prop :=
  ((a.1 : ℕ) + 1 = b.1 ∨ (b.1 : ℕ) + 1 = a.1) ∧ a.2.1 = b.2.1 ∧ a.2.2 = b.2.2 ∨
  a.1 = b.1 ∧ ((a.2.1 : ℕ) + 1 = b.2.1 ∨ (b.2.1 : ℕ) + 1 = a.2.1) ∧ a.2.2 = b.2.2 ∨
  a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ ((a.2.2 : ℕ) + 1 = b.2.2 ∨ (b.2.2 : ℕ) + 1 = a.2.2)

/-- A valid puzzle assembly of the `s x s x s` cube: `piece` is the partition of the locations
into pieces and `color` the colour (red or blue) of the piece at each location. -/
structure Assembly (s : ℕ) where
  /-- Two locations are related when they belong to the same piece. -/
  piece : Setoid (Cell s)
  /-- The colour of the piece at a location. -/
  color : Cell s → Bool
  /-- A piece has one colour. -/
  color_const : ∀ a b, piece.r a b → color a = color b
  /-- Each piece is face-connected. -/
  connected : ∀ a b, piece.r a b →
    Relation.ReflTransGen (fun x y => FaceAdj x y ∧ piece.r x y) a b
  /-- Like-coloured pieces do not occur face-to-face. -/
  valid : ∀ a b, FaceAdj a b → ¬ piece.r a b → color a ≠ color b

/-- A boundary position: some coordinate is `0` or `s - 1`. -/
def OnBoundary {s : ℕ} (a : Cell s) : Prop :=
  (a.1 : ℕ) = 0 ∨ (a.1 : ℕ) + 1 = s ∨ (a.2.1 : ℕ) = 0 ∨ (a.2.1 : ℕ) + 1 = s ∨
    (a.2.2 : ℕ) = 0 ∨ (a.2.2 : ℕ) + 1 = s

/-- The boundary positions of the cube. -/
abbrev Boundary (s : ℕ) : Type := {a : Cell s // OnBoundary a}

/-- The set partition of the boundary given by an assembly. -/
def boundaryPartition {s : ℕ} (A : Assembly s) : Setoid (Boundary s) :=
  Setoid.comap Subtype.val A.piece

/-- `c s`: the number of distinct lattice-realizable set partitions of the boundary of the
`s x s x s` cube. -/
noncomputable def c (s : ℕ) : ℕ :=
  Set.ncard (Set.range (boundaryPartition (s := s)))

/-- Is `c(s) <= M^(s^2)` for some constant `M`? -/
theorem main : ∃ M : ℕ, ∀ s : ℕ, c s ≤ M ^ (s ^ 2) := by
  sorry

end OMA.S_mo_53295
