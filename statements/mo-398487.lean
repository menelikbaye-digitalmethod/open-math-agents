import Mathlib

/-!
Source: https://mathoverflow.net/questions/398487
Credit: @joaonevess

For profinite groups G and H the question equips Hom(G,H) with the
compact-open topology and asks:
“In this case is $\Hom(G,H)$ profinite?”
“If $G$ is not finitely generated, is $\Hom(G,H)$ at least locally compact?”
The first case is when G is topologically finitely generated. The source
also asks whether the topology agrees with the subspace topology from
restriction to a finite set of generators.

The Ascoli answer settles the first case. For the second case we use
G = H = the countable product of the discrete cyclic group of order two.
Its continuous homomorphisms to one cyclic factor form an infinite
discrete space, and its self-homomorphism space is a countable product
of those spaces.

A profinite space here is a compact Hausdorff totally disconnected
space. Finite generation means a finite subset generates a dense
abstract subgroup. Restriction takes values in the product H indexed
by that subset. We express equality with the subspace topology and
closedness of the image together as a closed embedding. The Hom types
are continuous monoid homomorphisms of groups with Mathlib's
compact-open topology.
-/

namespace OMA.S_mo_398487

open Set Topology

universe u

def Generates {G : Type*} [Group G] [TopologicalSpace G] (s : Finset G) : Prop :=
  Dense (Subgroup.closure (s : Set G) : Set G)

def TopologicallyFinitelyGenerated (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∃ s : Finset G, Generates s

def restrictHom {G H : ProfiniteGrp.{u}} (s : Finset G) (f : G →ₜ* H) :
    (↑s : Type u) → H :=
  fun x => f x.1

theorem main :
    (∀ (G H : ProfiniteGrp.{u}) (s : Finset G), Generates s →
      CompactSpace (G →ₜ* H) ∧ T2Space (G →ₜ* H) ∧
      TotallyDisconnectedSpace (G →ₜ* H) ∧ IsClosedEmbedding (restrictHom (H := H) s)) ∧
    (∃ G H : ProfiniteGrp.{0},
      ¬ TopologicallyFinitelyGenerated G ∧ ¬ LocallyCompactSpace (G →ₜ* H))
    := by
  sorry

end OMA.S_mo_398487
