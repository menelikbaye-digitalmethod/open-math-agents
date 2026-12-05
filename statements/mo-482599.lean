import Mathlib

/-!
# Is every finite projective plane with a characteristic Desarguesian?

Source: https://mathoverflow.net/questions/482599
Credit: @lightsmite

Taras Banakh (MathOverflow question 482599, November 2024) uses the following definitions. A projective
plane `(X, 𝓛)` is a set `X` of points with a family `𝓛` of subsets of `X` (lines) such that
(1) any two distinct points lie on a unique common line, (2) any two distinct lines meet in a
unique point, (3) every line contains at least three distinct points, and (4) `X ∉ 𝓛`. The order
of a projective plane is the number of points on a line minus `1`. A quadrangle is a set `Q ⊆ X`
with `|Q| = 4` and `|L ∩ Q| ≤ 2` for every line `L`. A subset `Π ⊆ X` is a subplane if `Π` with
the lines `{L ∩ Π : L ∈ 𝓛, |Π ∩ L| ≥ 2}` is a projective plane. The plane has characteristic
`p ∈ ℕ` if every quadrangle is contained in a subplane of order `p`.

Problem (stated as a known old open problem, cf. Stevenson, "Projective Planes", p. 83):
is every finite projective plane of prime characteristic Desarguesian?
(Gleason's theorem, 1956, is the case `p = 2`.) We state the affirmative answer.

Formalization notes.
* The points of a plane are a set `P` in an ambient type `α`, so that subplanes `B` (subsets of the
  point set with the induced lines) are planes of the same kind. Lines are required to be
  subsets of `P` ("a family of subsets of `X`"); for the whole plane, `P = Set.univ`.
* Sizes use `Set.encard`. "Order `n`" is stated as: every line has exactly `n + 1` points (the
  source notes that all lines of a projective plane have the same number of points).
* "Desarguesian" is taken in its standard coordinate form: the plane is isomorphic to the
  projective plane `PG(2, D)` over a division ring `D`, i.e. there is a bijection from the points
  to the projectivization `ℙ D (Fin 3 → D)` sending the lines exactly onto the sets of points
  lying in a 2-dimensional subspace. (By the Hilbert–Artin coordinatization theorem this is
  equivalent to the validity of Desargues' theorem; here `X` is finite, so `D` is finite.)
* Validation of the definitions (computational): for `PG(2, 4)` (21 points, 21 lines) the four
  axioms hold, it has 2520 quadrangles, and each of them lies in a subplane of order `2` under
  the induced-lines rule above, so `PG(2, 4)` has characteristic `2`, as expected.
-/

namespace OMA.S_mo_482599

/-- `(P, 𝓛)` is a projective plane in the sense of the source: lines are subsets of `P`, two
distinct points lie on a unique line, two distinct lines meet in a unique point, every line has at
least three distinct points, and `P` itself is not a line. -/
def IsProjPlane {α : Type*} (P : Set α) (𝓛 : Set (Set α)) : Prop :=
  (∀ L ∈ 𝓛, L ⊆ P) ∧
  (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∃! L : Set α, L ∈ 𝓛 ∧ x ∈ L ∧ y ∈ L) ∧
  (∀ L ∈ 𝓛, ∀ M ∈ 𝓛, L ≠ M → ∃! x : α, x ∈ P ∧ x ∈ L ∧ x ∈ M) ∧
  (∀ L ∈ 𝓛, ∃ x ∈ L, ∃ y ∈ L, ∃ z ∈ L, x ≠ y ∧ y ≠ z ∧ x ≠ z) ∧
  P ∉ 𝓛

/-- A projective plane `(P, 𝓛)` has order `n`: every line has exactly `n + 1` points. -/
def HasOrder {α : Type*} (𝓛 : Set (Set α)) (n : ℕ) : Prop :=
  ∀ L ∈ 𝓛, L.encard = n + 1

/-- The lines induced on `B`: the sets `L ∩ B` for lines `L` with `|B ∩ L| ≥ 2`. -/
def inducedLines {α : Type*} (𝓛 : Set (Set α)) (B : Set α) : Set (Set α) :=
  {M | ∃ L ∈ 𝓛, 2 ≤ (B ∩ L).encard ∧ M = L ∩ B}

/-- `B` is a subplane of `(P, 𝓛)`: a subset of the points that is a projective plane with the
induced lines. -/
def IsSubplane {α : Type*} (P : Set α) (𝓛 : Set (Set α)) (B : Set α) : Prop :=
  B ⊆ P ∧ IsProjPlane B (inducedLines 𝓛 B)

/-- A quadrangle: four points of `P`, no line containing more than two of them. -/
def IsQuadrangle {α : Type*} (P : Set α) (𝓛 : Set (Set α)) (Q : Set α) : Prop :=
  Q ⊆ P ∧ Q.encard = 4 ∧ ∀ L ∈ 𝓛, (L ∩ Q).encard ≤ 2

/-- The plane has characteristic `p`: every quadrangle lies in a subplane of order `p`. -/
def HasCharacteristic {α : Type*} (P : Set α) (𝓛 : Set (Set α)) (p : ℕ) : Prop :=
  ∀ Q, IsQuadrangle P 𝓛 Q →
    ∃ B : Set α, Q ⊆ B ∧ IsSubplane P 𝓛 B ∧ HasOrder (inducedLines 𝓛 B) p

/-- The plane on all of `X` with lines `𝓛` is Desarguesian: it is isomorphic to `PG(2, D)` for a
division ring `D`, i.e. some bijection `X ≃ ℙ D (Fin 3 → D)` maps the lines exactly onto the
point sets of the 2-dimensional subspaces of `D³`. -/
def IsDesarguesian {X : Type*} (𝓛 : Set (Set X)) : Prop :=
  ∃ (D : Type) (_ : DivisionRing D) (φ : X ≃ Projectivization D (Fin 3 → D)),
    ∀ S : Set X, S ∈ 𝓛 ↔ ∃ W : Submodule D (Fin 3 → D),
      Module.finrank D W = 2 ∧ φ '' S = {x | x.submodule ≤ W}

theorem main :
    ∀ (X : Type) [Finite X] (𝓛 : Set (Set X)), IsProjPlane Set.univ 𝓛 →
      ∀ p : ℕ, p.Prime → HasCharacteristic Set.univ 𝓛 p → IsDesarguesian 𝓛 := by
  sorry

end OMA.S_mo_482599
