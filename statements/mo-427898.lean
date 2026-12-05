import Mathlib

/-!
# Property (T) for mapping class groups of closed surfaces

Source: https://mathoverflow.net/questions/427898

For a closed orientable surface of genus at least three, the Dehn–Nielsen–Baer
theorem identifies the extended mapping class group with the outer automorphism
group of its surface group. The orientation-preserving mapping class group has
index two in the extended group, and property (T) is invariant under passage to
finite-index subgroups. The statement uses this equivalent algebraic model.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_427898

open scoped commutatorElement

universe u

/-- The fundamental group of a closed orientable surface of genus `g`. -/
abbrev SurfaceGroup (g : ℕ) :=
  PresentedGroup ({(List.ofFn fun i : Fin g =>
    ⁅FreeGroup.of (Sum.inl i : Fin g ⊕ Fin g), FreeGroup.of (Sum.inr i)⁆).prod} :
      Set (FreeGroup (Fin g ⊕ Fin g)))

/-- Automorphisms modulo the normal subgroup of inner automorphisms. -/
abbrev OuterAut (G : Type) [Group G] :=
  MulAut G ⧸ Subgroup.normalClosure (Set.range (MulAut.conj : G →* MulAut G))

/-- The almost invariant vector definition of property (T) for a discrete group. -/
def HasPropertyT (G : Type) [Group G] : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : G →* (H ≃ₗᵢ[ℂ] H)),
    (∀ (S : Finset G) (ε : ℝ), 0 < ε →
      ∃ v : H, ‖v‖ = 1 ∧ ∀ g ∈ S, ‖ρ g v - v‖ < ε) →
    ∃ v : H, v ≠ 0 ∧ ∀ g : G, ρ g v = v

theorem main :
    ∀ g : ℕ, 3 ≤ g → HasPropertyT.{u} (OuterAut (SurfaceGroup g)) := by
  sorry

end OMA.S_mo_427898
