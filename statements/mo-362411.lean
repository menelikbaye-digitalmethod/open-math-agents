import Mathlib

/-!
# Amenable groups with all subgroups finitely generated

Source: https://mathoverflow.net/questions/362411
-- Credit: @max-otc

The question asks: "Does anyone know an example of an amenable group with all subgroups
finitely generated that is not elementary amenable?"

Claim stated here (the affirmative answer): there is a group which is amenable, all of whose
subgroups are finitely generated, and which is not elementary amenable.

Conventions:
* The group is a discrete group. It is amenable if there is a finitely additive,
  left-invariant probability measure defined on all of its subsets.
* The class of elementary amenable groups is the smallest class of groups that contains all
  finite groups and all abelian groups, and is closed under isomorphisms, subgroups,
  quotients, extensions and directed unions.
* The groups are taken in `Type`.
-/

namespace OMA.S_mo_362411

/-- A discrete group is amenable if it has a finitely additive, left-invariant probability
measure defined on all of its subsets. -/
def IsAmenableGroup (G : Type) [Group G] : Prop :=
  ∃ μ : Set G → ℝ,
    (∀ s : Set G, 0 ≤ μ s) ∧
    μ Set.univ = 1 ∧
    (∀ s t : Set G, Disjoint s t → μ (s ∪ t) = μ s + μ t) ∧
    (∀ (g : G) (s : Set G), μ ((fun x => g * x) '' s) = μ s)

/-- The elementary amenable groups: the smallest class containing the finite groups and the
abelian groups, closed under isomorphisms, subgroups, quotients, extensions and directed
unions. -/
inductive IsElementaryAmenable : ∀ (G : Type) [Group G], Prop
  | of_finite (G : Type) [Group G] [Finite G] : IsElementaryAmenable G
  | of_comm (G : Type) [Group G] (h : ∀ a b : G, a * b = b * a) : IsElementaryAmenable G
  | of_mulEquiv (G H : Type) [Group G] [Group H] (e : G ≃* H)
      (hG : IsElementaryAmenable G) : IsElementaryAmenable H
  | subgroup (G : Type) [Group G] (H : Subgroup G)
      (hG : IsElementaryAmenable G) : IsElementaryAmenable H
  | quotient (G : Type) [Group G] (N : Subgroup G) [N.Normal]
      (hG : IsElementaryAmenable G) : IsElementaryAmenable (G ⧸ N)
  | extension (G : Type) [Group G] (N : Subgroup G) [N.Normal]
      (hN : IsElementaryAmenable N) (hQ : IsElementaryAmenable (G ⧸ N)) :
      IsElementaryAmenable G
  | directedUnion (G : Type) [Group G] (ι : Type) [Nonempty ι] (H : ι → Subgroup G)
      (hdir : Directed (· ≤ ·) H) (hunion : ⨆ i, H i = ⊤)
      (hH : ∀ i, IsElementaryAmenable (H i)) : IsElementaryAmenable G

/-- There is an amenable group, all of whose subgroups are finitely generated, which is not
elementary amenable. -/
theorem main :
    ∃ (G : Type) (_ : Group G),
      IsAmenableGroup G ∧
      (∀ H : Subgroup G, H.FG) ∧
      ¬ IsElementaryAmenable G := by
  sorry

end OMA.S_mo_362411
