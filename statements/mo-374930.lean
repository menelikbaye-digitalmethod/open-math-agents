import Mathlib

/-!
# On exactness of the smooth-vector functor

Source: https://mathoverflow.net/questions/374930
Credit: @harryxo

The question asks for conditions under which passing to smooth vectors is exact on
abstract representations of a locally profinite group. The group condition is
discreteness, which is both necessary and sufficient for exactness on all such
representations.

Formalization notes:
* A locally profinite group is a Hausdorff topological group with an identity
  neighborhood basis of compact open subgroups.
* A vector is smooth if it is fixed by some compact open subgroup, as in the question.
  Mathlib's `Representation` is algebraic and does not impose continuity.
* Since the question gives left exactness, exactness is expressed by preservation of
  surjectivity. Each smooth vector in the target of a surjective intertwining map
  must admit a smooth lift.
* The coefficient field is arbitrary and the representation spaces range over the
  same universe as the field and group.
-/

namespace OMA.S_mo_374930

universe u

/-- A vector fixed by some compact open subgroup. -/
def IsSmoothVector {k G V : Type*} [Field k] [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) (v : V) : Prop :=
  ∃ K : Subgroup G, IsCompact (K : Set G) ∧ IsOpen (K : Set G) ∧
    ∀ g ∈ K, ρ g v = v

/-- The compact open subgroups form a neighborhood basis at the identity. -/
def HasCompactOpenSubgroupBasis (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ U ∈ nhds (1 : G), ∃ K : Subgroup G,
    IsCompact (K : Set G) ∧ IsOpen (K : Set G) ∧ (K : Set G) ⊆ U

theorem main : ∀ (k G : Type u) [Field k] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G], HasCompactOpenSubgroupBasis G →
    ((∀ (V W : Type u) [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
      (ρ : Representation k G V) (σ : Representation k G W)
      (f : ρ.IntertwiningMap σ), Function.Surjective f →
        ∀ w : W, IsSmoothVector σ w → ∃ v : V, IsSmoothVector ρ v ∧ f v = w) ↔
      DiscreteTopology G) := by
  sorry

end OMA.S_mo_374930
