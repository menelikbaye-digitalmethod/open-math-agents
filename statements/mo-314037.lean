import Mathlib

/-!
# Non-inner automorphisms realised on finite quotients

Source: https://mathoverflow.net/questions/314037
Credit: @huddster2000

Let `G` be a finitely generated residually finite group. The question asks: if `Inn(G)` is
closed in the profinite topology on `Aut(G)` (equivalently, `Out(G)` is residually
finite), must `Inn(G)` be closed in the congruence topology? Equivalently, as the source
states: can every non-inner automorphism `φ` of `G` be realised as a non-inner
automorphism of some finite quotient `G/N`, where `N` is a characteristic subgroup of
finite index and `φ` induces `gN ↦ φ(g)N`?

Conventions. `Inn(G)` is the range of `MulAut.conj`. `Out(G) = Aut(G)/Inn(G)` is residually
finite exactly when every automorphism outside `Inn(G)` lies outside some finite-index
normal subgroup of `Aut(G)` containing `Inn(G)`. The induced automorphism of `G/N` is inner
exactly when some `q ∈ G/N` satisfies `φ(g)N = q (gN) q⁻¹` for all `g`; lifting `q` to `G`,
this says `(q g q⁻¹)⁻¹ φ(g) ∈ N` for all `g` (`N` is characteristic, hence normal).
-/

namespace OMA.S_mo_314037

/-- A group is residually finite: every non-identity element survives in a finite quotient. -/
def IsResiduallyFinite (G : Type) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ g ∉ N

/-- The inner automorphisms of `G`. -/
def Inn (G : Type) [Group G] : Subgroup (MulAut G) := (MulAut.conj : G →* MulAut G).range

/-- `Out(G) = Aut(G)/Inn(G)` is residually finite. -/
def OutResiduallyFinite (G : Type) [Group G] : Prop :=
  ∀ φ : MulAut G, φ ∉ Inn G →
    ∃ K : Subgroup (MulAut G), K.Normal ∧ K.FiniteIndex ∧ Inn G ≤ K ∧ φ ∉ K

theorem main : ∀ (G : Type) [Group G] [Group.FG G], IsResiduallyFinite G →
    OutResiduallyFinite G →
    ∀ φ : MulAut G, φ ∉ Inn G →
      ∃ N : Subgroup G, N.Characteristic ∧ N.FiniteIndex ∧
        ¬ ∃ q : G, ∀ g : G, (q * g * q⁻¹)⁻¹ * φ g ∈ N := by
  sorry

end OMA.S_mo_314037
