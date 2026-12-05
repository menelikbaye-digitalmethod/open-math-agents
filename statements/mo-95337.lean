import Mathlib

/-!
# Subgroups of M-groups

Source: https://mathoverflow.net/questions/95337

A finite group `G` is an M-group if every complex irreducible character `χ` of `G` is monomial,
that is, induced from a linear (degree one) character of some subgroup of `G`. For an
irreducible character `χ` of an M-group `G`, let `A_χ` be the set of subgroups `H ≤ G` that carry
a linear character `θ` with `θ ^ G = χ`; it is nonempty because `G` is an M-group. Subgroups of
M-groups, even normal ones, need not be M-groups.

Question: for an M-group `G` and an irreducible character `χ` of `G`, does `A_χ` always contain an
M-group? `main` states the answer yes. A disproof is an M-group `G` with an irreducible character
`χ` that is not induced from a linear character of any subgroup of `G` that is itself an M-group.
(The question also asks for conditions on `χ` that guarantee this; that part is not formalized.)

Formalization: the irreducible characters of `G` are the characters `V.character` of the simple
objects `V` of `FDRep ℂ G`. A linear character of a subgroup `H` is a homomorphism `H →* ℂˣ`. For
`ψ : H → ℂ`, `inducedClassFun H ψ` is the induced class function
`g ↦ |H|⁻¹ * ∑ x : G, ψ° (x * g * x⁻¹)`, where `ψ°` extends `ψ` by zero outside `H`; when `ψ` is
the character of a representation of `H`, this is the character of the induced representation.
Groups range over `Type`, as `FDRep ℂ G` requires.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_95337

noncomputable def inducedClassFun {G : Type} [Group G] (H : Subgroup G) (ψ : H → ℂ) (g : G) :
    ℂ := by
  classical
  exact (Nat.card H : ℂ)⁻¹ * ∑ᶠ x : G, if h : x * g * x⁻¹ ∈ H then ψ ⟨x * g * x⁻¹, h⟩ else 0

def IsMGroup (G : Type) [Group G] [Finite G] : Prop :=
  ∀ V : FDRep ℂ G, CategoryTheory.Simple V →
    ∃ (H : Subgroup G) (θ : H →* ℂˣ), ∀ g : G,
      inducedClassFun H (fun h => (θ h : ℂ)) g = V.character g

theorem main : ∀ (G : Type) [Group G] [Finite G], IsMGroup G →
    ∀ V : FDRep ℂ G, CategoryTheory.Simple V →
      ∃ H : Subgroup G, IsMGroup H ∧ ∃ θ : H →* ℂˣ, ∀ g : G,
        inducedClassFun H (fun h => (θ h : ℂ)) g = V.character g := by
  sorry

end OMA.S_mo_95337
