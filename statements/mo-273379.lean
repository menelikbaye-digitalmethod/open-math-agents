import Mathlib

/-!
# Can I recover a crossed module by its homomorphisms?

Source: https://mathoverflow.net/questions/273379
Credit: @lucataco

The question (Manuel Bärenz, 2017): imagine there is a finitely presented crossed module
`𝒢 = (G, H, ▷ : G → Aut(H), δ : H → G)` which I don't know, but for every other finite crossed
module `𝒢'` I know the number of homomorphisms `𝒢 → 𝒢'`. With these numbers, can I recover `𝒢`
up to isomorphism? The asker fixes the conventions: by finitely presented or finite they mean
that `G` and `H` are finitely presented, respectively finite.

Status on the page: one answer, by Tim Porter (answer 273417), which discusses the problem but
does not settle it; in a comment he guesses that the answer is no.

What `main` states: the affirmative reading. For any two finitely presented crossed modules
`X` and `Y`, if `X` and `Y` have the same number of homomorphisms to every finite crossed
module `Z`, then `X` and `Y` are isomorphic. Recovering `𝒢` up to isomorphism from the numbers
means exactly that two crossed modules with the same numbers are isomorphic.

Conventions:
* A crossed module is a pair of groups `G`, `H`, an action of `G` on `H` by group automorphisms
  (`MulDistribMulAction`), and a homomorphism `δ : H →* G` with
  `δ (g • h) = g * δ h * g⁻¹` and `δ h • k = h * k * h⁻¹` (the Peiffer identity).
* A homomorphism `X → Z` is a pair of group homomorphisms `X.G →* Z.G` and `X.H →* Z.H` that
  commutes with `δ` and with the actions; an isomorphism is a pair of group isomorphisms with
  the same two properties.
* Finitely presented: `G` and `H` are finitely presented groups in Mathlib's sense
  (`Group.IsFinitelyPresented`); finite: `G` and `H` are finite, as the asker says.
* The number of homomorphisms is `Nat.card` of the type of homomorphisms. For finitely
  generated `G` and finite `Z` this type is finite, so `Nat.card` is its true size.
* All groups live in `Type` (universe 0).

Nothing in the question is left out; the motivation about the Yetter model is not part of
the claim.
-/

namespace OMA.S_mo_273379

/-- A crossed module of groups: an action of `G` on `H` by automorphisms and a
homomorphism `δ : H →* G` that is equivariant and satisfies the Peiffer identity. -/
structure CrossedModule where
  /-- The base group `G`. -/
  G : Type
  /-- The group `H`. -/
  H : Type
  [instG : Group G]
  [instH : Group H]
  [instAct : MulDistribMulAction G H]
  /-- The boundary map. -/
  δ : H →* G
  /-- Equivariance of `δ`. -/
  δ_smul : ∀ (g : G) (h : H), δ (g • h) = g * δ h * g⁻¹
  /-- The Peiffer identity. -/
  peiffer : ∀ h k : H, δ h • k = h * k * h⁻¹

instance (X : CrossedModule) : Group X.G := X.instG

instance (X : CrossedModule) : Group X.H := X.instH

instance (X : CrossedModule) : MulDistribMulAction X.G X.H := X.instAct

/-- A homomorphism of crossed modules. -/
structure Hom (X Y : CrossedModule) where
  /-- The map on the base groups. -/
  onG : X.G →* Y.G
  /-- The map on the groups `H`. -/
  onH : X.H →* Y.H
  /-- Compatibility with the boundary maps. -/
  comm_δ : ∀ h : X.H, Y.δ (onH h) = onG (X.δ h)
  /-- Compatibility with the actions. -/
  comm_smul : ∀ (g : X.G) (h : X.H), onH (g • h) = onG g • onH h

/-- An isomorphism of crossed modules. -/
structure Iso (X Y : CrossedModule) where
  /-- The isomorphism of the base groups. -/
  onG : X.G ≃* Y.G
  /-- The isomorphism of the groups `H`. -/
  onH : X.H ≃* Y.H
  /-- Compatibility with the boundary maps. -/
  comm_δ : ∀ h : X.H, Y.δ (onH h) = onG (X.δ h)
  /-- Compatibility with the actions. -/
  comm_smul : ∀ (g : X.G) (h : X.H), onH (g • h) = onG g • onH h

/-- A crossed module is finitely presented when both groups are finitely presented. -/
def IsFinitelyPresented (X : CrossedModule) : Prop :=
  Group.IsFinitelyPresented X.G ∧ Group.IsFinitelyPresented X.H

/-- A crossed module is finite when both groups are finite. -/
def IsFinite (X : CrossedModule) : Prop :=
  Finite X.G ∧ Finite X.H

/-- A finitely presented crossed module is determined up to isomorphism by the numbers of its
homomorphisms to all finite crossed modules. -/
theorem main : ∀ X Y : CrossedModule, IsFinitelyPresented X → IsFinitelyPresented Y →
    (∀ Z : CrossedModule, IsFinite Z → Nat.card (Hom X Z) = Nat.card (Hom Y Z)) →
    Nonempty (Iso X Y) := by
  sorry

end OMA.S_mo_273379
