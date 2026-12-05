import Mathlib

/-!
# Changing the number of generators in an aspherical group presentation

Source: https://mathoverflow.net/questions/144412
Credit: @lozeio (Codex)

We encode the source's topological notion of asphericity by the cellular chains
of the universal cover of the presentation complex. Its vertices are elements of
the presented group. Its oriented edges and its 2-cells are indexed by a vertex
and a generator or a relator label, respectively. Following the attaching word
from a vertex gives the boundary of that lifted 2-cell.

The universal cover is a simply connected 2-dimensional CW complex. Its second
homology vanishes precisely when these boundaries are linearly independent over
the integers. In that case the cover is acyclic, and hence contractible by the
homological Whitehead theorem. For the cellular boundary description see Friedl
and Tillmann, *Two-generator one-relator groups and marked polytopes*, §4.3.
https://doi.org/10.5802/aif.3325
-/

namespace OMA.S_mo_144412

/-- The integral 1-chain of a signed word lifted from vertex `g`. The oriented
edge `(g, a)` runs from `g` to `g * gen a`, and `true` is a positive letter,
as in `FreeGroup.mk`. -/
noncomputable def liftedChain {A G : Type} [Group G] (gen : A → G) :
    G → List (A × Bool) → ((G × A) →₀ ℤ)
  | _, [] => 0
  | g, (a, true) :: rest =>
      Finsupp.single (g, a) 1 + liftedChain gen (g * gen a) rest
  | g, (a, false) :: rest =>
      let next := g * (gen a)⁻¹
      liftedChain gen next rest - Finsupp.single (next, a) 1

/-- An aspherical presentation on the specified generator alphabet. Relator
labels index the 2-cells, so repeated attaching words still count separately. -/
def HasAsphericalPresentation (G A : Type) [Group G] : Prop :=
  ∃ (R : Type) (rel : R → List (A × Bool)) (gen : A → G),
    Function.Surjective (FreeGroup.lift gen) ∧
    (FreeGroup.lift gen).ker = Subgroup.normalClosure (Set.range (FreeGroup.mk ∘ rel)) ∧
    LinearIndependent ℤ (fun cell : G × R => liftedChain gen cell.1 (rel cell.2))

/-- The relator family in each presentation is unrestricted. Only the generator
alphabet is required to change from countably infinite to finite. -/
theorem main :
    ∀ (G : Type) [Group G], Group.FG G → HasAsphericalPresentation G ℕ →
      ∃ n : ℕ, HasAsphericalPresentation G (Fin n) := by
  sorry

end OMA.S_mo_144412
