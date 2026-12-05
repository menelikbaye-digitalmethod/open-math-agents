import Mathlib

/-!
# Perspectivities between parallel lines of a Desarguesian affine plane

Source: https://mathoverflow.net/questions/455229

The question defines affine planes `(X, 𝓛)` (a set `X` with a family `𝓛` of subsets called lines)
by four axioms, the Affine Desargues Axiom, and then states (as a theorem, obtained from the
coordinatization by division rings) the following claim, for which it asks a direct geometric proof:

  Let `L, L'` be two disjoint lines in a Desarguesian affine plane and `a, b ∈ L`, `a', b' ∈ L'` be
  points such that the lines `aa'` and `bb'` have a unique common point `o ∉ L ∪ L'`. For every
  points `x ∈ L`, `y ∈ ab'`, `z ∈ L'` with `xy ∥ bb'` and `yz ∥ aa'`, the points `o, x, z` are
  collinear.

`main` is that claim, word for word (the only precise mathematical claim of the question; a proof of
`main` from the axioms below is exactly a proof that uses no linear algebra over a division ring).

Conventions and reading choices.
* `X` is a type (in `Type`) and the lines are a set `𝓛 : Set (Set X)`.
* `IsAffinePlane 𝓛` is the conjunction of the four axioms of Definition 1, in the order of the
  question. `at least three points` is read as: three pairwise distinct points of the line.
* `Parallel A B` is `A = B ∨ A ∩ B = ∅`, as in the question.
* The line `pq` through two points is not a function here. `ParThrough 𝓛 p q p' q'` reads
  `pq ∥ p'q'` as: there are lines `M ∋ p, q` and `M' ∋ p', q'` with `Parallel M M'`. For `p ≠ q` and
  `p' ≠ q'` the lines `M`, `M'` are the unique lines `pq`, `p'q'` of the first axiom, so this is the
  question's relation. (In the Desargues axiom the points are always distinct. In `main` the points
  `x, y` or `y, z` may coincide, where the question's notation is undefined; there the reading is
  `some line through the point is parallel to ...`, and no hypothesis `x ≠ y`, `y ≠ z` is added.)
* `concurrent lines A, B, C` is read as: the three lines have a common point.
* `the lines aa' and bb' have a unique common point o`: there are lines `A ∋ a, a'` and `B ∋ b, b'`
  with `A ∩ B = {o}` (as `L ∩ L' = ∅`, `a ≠ a'` and `b ≠ b'`, so `A`, `B` are the lines `aa'`, `bb'`).
* `y ∈ ab'`: some line contains `a`, `b'` and `y` (`a ≠ b'`, so it is the line `ab'`).
* `o, x, z are collinear`: some line contains the three points.
-/

namespace OMA.S_mo_455229

/-- The four axioms of an affine plane (Definition 1 of the question) for a family `𝓛` of lines. -/
def IsAffinePlane {X : Type} (𝓛 : Set (Set X)) : Prop :=
  (∀ x y : X, x ≠ y → ∃! L : Set X, L ∈ 𝓛 ∧ x ∈ L ∧ y ∈ L) ∧
  (∀ L ∈ 𝓛, ∃ x y z : X, x ∈ L ∧ y ∈ L ∧ z ∈ L ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z) ∧
  (Set.univ ∉ 𝓛) ∧
  (∀ L ∈ 𝓛, ∀ x : X, x ∉ L → ∃! Λ : Set X, Λ ∈ 𝓛 ∧ x ∈ Λ ∧ Λ ∩ L = ∅)

/-- Two lines are parallel if they are equal or disjoint. -/
def Parallel {X : Type} (A B : Set X) : Prop := A = B ∨ A ∩ B = ∅

/-- `pq ∥ p'q'`: a line through `p, q` is parallel to a line through `p', q'`. -/
def ParThrough {X : Type} (𝓛 : Set (Set X)) (p q p' q' : X) : Prop :=
  ∃ M ∈ 𝓛, ∃ M' ∈ 𝓛, p ∈ M ∧ q ∈ M ∧ p' ∈ M' ∧ q' ∈ M' ∧ Parallel M M'

/-- The Affine Desargues Axiom. -/
def Desarguesian {X : Type} (𝓛 : Set (Set X)) : Prop :=
  ∀ A ∈ 𝓛, ∀ B ∈ 𝓛, ∀ C ∈ 𝓛, (∃ o : X, o ∈ A ∧ o ∈ B ∧ o ∈ C) →
    ∀ a a' b b' c c' : X,
      a ∈ A \ (B ∪ C) → a' ∈ A \ (B ∪ C) →
      b ∈ B \ (A ∪ C) → b' ∈ B \ (A ∪ C) →
      c ∈ C \ (A ∪ B) → c' ∈ C \ (A ∪ B) →
      ParThrough 𝓛 a b a' b' → ParThrough 𝓛 b c b' c' → ParThrough 𝓛 a c a' c'

theorem main : ∀ (X : Type) (𝓛 : Set (Set X)), IsAffinePlane 𝓛 → Desarguesian 𝓛 →
    ∀ L ∈ 𝓛, ∀ L' ∈ 𝓛, L ∩ L' = ∅ →
    ∀ a b a' b' o : X, a ∈ L → b ∈ L → a' ∈ L' → b' ∈ L' →
      (∃ A ∈ 𝓛, ∃ B ∈ 𝓛, a ∈ A ∧ a' ∈ A ∧ b ∈ B ∧ b' ∈ B ∧ A ∩ B = {o}) →
      o ∉ L ∪ L' →
      ∀ x y z : X, x ∈ L → (∃ N ∈ 𝓛, a ∈ N ∧ b' ∈ N ∧ y ∈ N) → z ∈ L' →
        ParThrough 𝓛 x y b b' → ParThrough 𝓛 y z a a' →
        ∃ C ∈ 𝓛, o ∈ C ∧ x ∈ C ∧ z ∈ C := by
  sorry

end OMA.S_mo_455229
