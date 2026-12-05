import Mathlib

/-!
# Is an Abelian topological group compact if it is complete and Bohr-compact?

Source: https://mathoverflow.net/questions/271680 (Taras Banakh, CC BY-SA 3.0).
Credit: @jeremyfo

The source: a topological group `G` is Bohr-compact if it admits an injective continuous
homomorphism `h : G → H` into a compact topological group and for each continuous homomorphism
`h : G → K` into a compact topological group `K` the image `h(G)` is compact. Problem. Is each
(complete) Bohr-compact Abelian topological group compact?

`main` states the positive answer for complete groups, the question of the title. A
counterexample is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* Bohr-compact is taken in the form quoted above, which the source gives as a description of
  the groups whose Bohr topology is compact and Hausdorff.
* Compact topological groups are Hausdorff, the standard convention.
* The compact groups `H` and `K` are taken in the universe of `G`. This loses nothing: a
  homomorphism into a compact group factors through the closure of its image, whose
  cardinality is bounded in terms of that of `G`.
* Complete means complete in the uniformity of the group (for an Abelian group the left, right
  and two-sided uniformities agree). It is stated with filters: a filter `F` is Cauchy when
  for every neighbourhood `U` of `1` there is `A ∈ F` with `x⁻¹ * y ∈ U` for all `x, y ∈ A`.

Not stated here: the stronger variant of the source without the completeness assumption.
-/

namespace OMA.S_mo_271680

universe u

/-- `G` is Bohr-compact: it has an injective continuous homomorphism into a compact Hausdorff
group, and every continuous homomorphism from `G` into a compact Hausdorff group has compact
image. -/
def BohrCompact (G : Type u) [CommGroup G] [TopologicalSpace G] : Prop :=
  (∃ (H : Type u) (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H)
      (_ : CompactSpace H) (_ : T2Space H) (h : G →* H),
      Continuous h ∧ Function.Injective h) ∧
  ∀ (K : Type u) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [T2Space K] (h : G →* K), Continuous h → IsCompact (Set.range h)

/-- `G` is complete: every Cauchy filter of the group uniformity converges. -/
def IsCompleteGroup (G : Type u) [CommGroup G] [TopologicalSpace G] : Prop :=
  ∀ F : Filter G, F.NeBot →
    (∀ U ∈ nhds (1 : G), ∃ A ∈ F, ∀ x ∈ A, ∀ y ∈ A, x⁻¹ * y ∈ U) →
    ∃ x : G, F ≤ nhds x

theorem main :
    ∀ (G : Type u) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G],
      IsCompleteGroup G → BohrCompact G → CompactSpace G := by
  sorry

end OMA.S_mo_271680
