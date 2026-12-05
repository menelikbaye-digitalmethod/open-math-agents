import Mathlib

/-!
# The largest number of irreducible characters of the same degree in a finite group

Source: https://mathoverflow.net/questions/129055
Credit: @Andyi955

For a finite group `G`, let `m(G)` denote the largest number of irreducible complex characters of
`G` having the same degree (the largest multiplicity of character degrees of `G`).
MathOverflow #129055 asks whether the inequality
`m(G) ≤ |N| * m(G / N)`
holds for every normal subgroup `N` of `G` (noting in particular the case where `N` is cyclic).

## Encoding

* An irreducible complex character `χ : G → ℂ` is defined via Mathlib's `Representation ℂ G V`,
  `Representation.IsIrreducible`, and `Representation.character`: `IsIrredChar G χ` holds when
  `χ = ρ.character` for some finite-dimensional irreducible complex representation `ρ` of `G`
  on a `ℂ`-vector space `V : Type` (which covers every finite-dimensional complex representation
  up to isomorphism since `V ≃ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ)` and isomorphic
  representations have the same character).
* Since `ρ.character 1 = (Module.finrank ℂ V : ℂ)`, the degree of an irreducible character `χ` is
  the unique natural number `d` with `χ 1 = (d : ℂ)`.
* `irredCharMult G d` is `Set.ncard {χ : G → ℂ | IsIrredChar G χ ∧ χ 1 = (d : ℂ)}`, the number
  of irreducible complex characters of `G` of degree `d`.
* `maxIrredCharMult G` is `sSup (Set.range (irredCharMult G))`, which equals the maximum over
  all degrees `d : ℕ` for any finite group `G` (since a finite group has finitely many
  irreducible characters).
* The order `|N|` of a normal subgroup `N` of `G` is `Nat.card N`, and the quotient group is
  `G ⧸ N`.
-/

namespace OMA.S_mo_129055

/-- A function `χ : G → ℂ` is an irreducible complex character of `G` if it is the character
of a finite-dimensional irreducible complex representation of `G`. -/
def IsIrredChar (G : Type*) [Group G] (χ : G → ℂ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
    (ρ : Representation ℂ G V), ρ.IsIrreducible ∧ χ = ρ.character

/-- The number of irreducible complex characters of `G` of degree `d`. -/
noncomputable def irredCharMult (G : Type*) [Group G] (d : ℕ) : ℕ :=
  Set.ncard {χ : G → ℂ | IsIrredChar G χ ∧ χ 1 = (d : ℂ)}

/-- The largest number `m(G)` of irreducible complex characters of `G` having the same degree. -/
noncomputable def maxIrredCharMult (G : Type*) [Group G] : ℕ :=
  sSup (Set.range (irredCharMult G))

/-- **MathOverflow #129055**: For every finite group `G` and every normal subgroup `N` of `G`,
the largest multiplicity `m(G)` of irreducible complex character degrees of `G` satisfies
`m(G) ≤ |N| * m(G / N)`. -/
theorem main :
    ∀ (G : Type) [Group G] [Finite G] (N : Subgroup G) [N.Normal],
      maxIrredCharMult G ≤ Nat.card N * maxIrredCharMult (G ⧸ N) := by
  sorry

end OMA.S_mo_129055
