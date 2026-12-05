import Mathlib

/-!
# Intersections of open sets and α-favorable spaces

Source: https://mathoverflow.net/questions/163875
Credit: @bry789123-star

The post states that, for a topological space `X`, the following conditions are
equivalent: (1) every closed cover of `X` has a finite subcover; (2) every system of
open subsets of `X` with the finite intersection property has non-empty intersection;
(3) every open filter on `X` has non-empty intersection; (4) every open ultrafilter on
`X` has non-empty intersection; (5) `X` has a finite dense subset.
Following the post, an open filter is a (proper) filter in the lattice of open sets:
a non-empty family of non-empty open sets closed under finite intersections and open
supersets; an open ultrafilter is a maximal open filter. The finite intersection
property is the standard one (every finite subfamily has non-empty intersection).
The post's wider questions (names of these classes, the c.o.i./c.b.i./c.p.i. classes,
and the cited fact that such spaces are Baire) are not what is stated here.
-/

namespace OMA.S_mo_163875

/-- An open filter: a proper filter in the lattice of open subsets of `X`. -/
def IsOpenFilter {X : Type} [TopologicalSpace X] (F : Set (Set X)) : Prop :=
  (∀ U ∈ F, IsOpen U) ∧ F.Nonempty ∧ ∅ ∉ F ∧ (∀ U ∈ F, ∀ V ∈ F, U ∩ V ∈ F) ∧
    (∀ U ∈ F, ∀ V : Set X, IsOpen V → U ⊆ V → V ∈ F)

/-- An open ultrafilter: a maximal open filter. -/
def IsOpenUltrafilter {X : Type} [TopologicalSpace X] (F : Set (Set X)) : Prop :=
  IsOpenFilter F ∧ ∀ G : Set (Set X), IsOpenFilter G → F ⊆ G → G = F

theorem main : ∀ (X : Type) [TopologicalSpace X], List.TFAE
    [ ∀ 𝒞 : Set (Set X), (∀ C ∈ 𝒞, IsClosed C) → ⋃₀ 𝒞 = Set.univ →
        ∃ 𝒟 ⊆ 𝒞, 𝒟.Finite ∧ ⋃₀ 𝒟 = Set.univ,
      ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) →
        (∀ 𝒱 ⊆ 𝒰, 𝒱.Finite → (⋂₀ 𝒱).Nonempty) → (⋂₀ 𝒰).Nonempty,
      ∀ F : Set (Set X), IsOpenFilter F → (⋂₀ F).Nonempty,
      ∀ F : Set (Set X), IsOpenUltrafilter F → (⋂₀ F).Nonempty,
      ∃ S : Set X, S.Finite ∧ Dense S ] := by
  sorry

end OMA.S_mo_163875
