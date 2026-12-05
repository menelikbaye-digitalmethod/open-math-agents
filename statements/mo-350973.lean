import Mathlib

/-!
# MO 350973: relative property (T) and normal closure

Source: https://mathoverflow.net/questions/350973

Question: let `H` be a finitely generated discrete group with Kazhdan's property (T), and
let `G` be a finitely generated discrete group containing `H`. Writing `H^G` for the normal
closure of `H` in `G`, does the pair `(G, H^G)` necessarily have relative property (T)?

Answer: no. Formalized as the negation of the universal claim.

Formalized: groups are discrete, so a unitary representation of `G` on a complex Hilbert
space `V` is a group homomorphism `G →* (V ≃ₗᵢ[ℂ] V)` into the group of surjective linear
isometries (the unitary operators) of `V`; no continuity condition is needed. Following
Bekka, de la Harpe and Valette (Definitions 1.1.1 and 1.4.3), `π` almost has invariant
vectors when for every finite (= compact) set `S ⊆ G` and every `ε > 0` there is a unit
vector `v` with `‖π g v - v‖ < ε` for all `g ∈ S`; the pair `(G, N)` has relative property
(T) when every unitary representation of `G` that almost has invariant vectors has a nonzero
vector fixed by every element of `N`; `G` has property (T) when `(G, G)` has relative
property (T). Hilbert spaces range over `Type`.
-/

namespace OMA.S_mo_350973

/-- The unitary representation `π` of `G` almost has invariant vectors: for every finite set
`S ⊆ G` and every `ε > 0` there is a unit vector `v` moved by less than `ε` by each `g ∈ S`. -/
def AlmostHasInvariantVectors {G : Type} [Group G] {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (π : G →* (V ≃ₗᵢ[ℂ] V)) : Prop :=
  ∀ (S : Finset G) (ε : ℝ), 0 < ε → ∃ v : V, ‖v‖ = 1 ∧ ∀ g ∈ S, ‖π g v - v‖ < ε

/-- Relative property (T) for the pair `(G, N)`: every unitary representation of `G` on a
complex Hilbert space which almost has invariant vectors has a nonzero `N`-invariant
vector. -/
def RelativePropertyT (G : Type) [Group G] (N : Subgroup G) : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (π : G →* (V ≃ₗᵢ[ℂ] V)), AlmostHasInvariantVectors π →
      ∃ v : V, v ≠ 0 ∧ ∀ n ∈ N, π n v = v

/-- Kazhdan's property (T) for a discrete group `G`. -/
def PropertyT (G : Type) [Group G] : Prop :=
  RelativePropertyT G ⊤

/-- It is not true that for every finitely generated group `G` and every finitely generated
subgroup `H` with property (T), the pair `(G, H^G)` has relative property (T), where `H^G`
is the normal closure of `H` in `G`. -/
theorem main :
    ¬ ∀ (G : Type) [Group G], Group.FG G → ∀ H : Subgroup G, Group.FG H → PropertyT H →
      RelativePropertyT G (Subgroup.normalClosure (H : Set G)) := by
  sorry

end OMA.S_mo_350973
