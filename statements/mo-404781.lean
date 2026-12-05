import Mathlib

/-!
# Does there exist a regular $P$-space which is strongly star-Lindelof but not star-Menger?

Source: https://mathoverflow.net/questions/404781 (Nur Alam, 25 September 2021)
Credit: @sobrien032

> Give an example of a regular $P$-space which is strongly star-Lindelof but not star-Menger.

`main` states the requested existence claim.

* The carrier is an arbitrary type in a universe parameter, with a Mathlib `TopologicalSpace`.
  Regular means regular and T₁, expressed by `RegularSpace` and `T1Space`. The proof
  also applies to the convention that regularity only separates points from closed sets.
* An open cover is a set of open subsets whose union is the whole space. The star of a subset
  is the union of the cover members that meet it. Strong star-Lindelöfness asks for an at most
  countable set of points with star equal to the whole space for each open cover.
* The P-space condition uses every at most countable family of open subsets, including the
  empty family. Its intersection is the whole space when the family is empty.
* Star-Menger uses sequences indexed by all natural numbers. Each selection is a finite
  subfamily of the cover at that index and may be empty. The family of stars of the selected
  cover members must itself be an open cover.
* The whole mathematical request is included. Giving an example is expressed by existence.
-/

namespace OMA.S_mo_404781

open Set

universe u

variable {X : Type u}

/-- A family of open subsets covering the whole space. -/
def OpenCover [TopologicalSpace X] (𝒰 : Set (Set X)) : Prop :=
  (∀ U ∈ 𝒰, IsOpen U) ∧ ⋃₀ 𝒰 = univ

/-- The union of the members of the family that meet the given subset. -/
def star (A : Set X) (𝒰 : Set (Set X)) : Set X :=
  ⋃₀ {U ∈ 𝒰 | (U ∩ A).Nonempty}

/-- Every at most countable intersection of open subsets is open. -/
def PSpace (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ F : Set (Set X), F.Countable → (∀ U ∈ F, IsOpen U) → IsOpen (⋂₀ F)

/-- Every open cover admits a countable set of points whose star covers the space. -/
def StronglyStarLindelof (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), OpenCover 𝒰 →
    ∃ A : Set X, A.Countable ∧ star A 𝒰 = univ

/-- Finite subfamilies of successive covers can be selected so that their stars cover. -/
def StarMenger (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X), (∀ n, OpenCover (𝒰 n)) →
    ∃ 𝒱 : ℕ → Set (Set X), (∀ n, (𝒱 n).Finite ∧ 𝒱 n ⊆ 𝒰 n) ∧
      OpenCover {S | ∃ (n : ℕ) (V : Set X), V ∈ 𝒱 n ∧ S = star V (𝒰 n)}

theorem main :
    ∃ (X : Type u) (_ : TopologicalSpace X),
      T1Space X ∧ RegularSpace X ∧ PSpace X ∧ StronglyStarLindelof X ∧ ¬ StarMenger X := by
  sorry

end OMA.S_mo_404781
