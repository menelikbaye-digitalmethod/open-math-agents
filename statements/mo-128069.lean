import Mathlib

/-!
# Pushforward of an injective abelian sheaf: restriction to an open is surjective

Source: https://mathoverflow.net/questions/128069

The question: let `π : X → Y` be a morphism of sites and `Z ↪ Y` a closed subscheme with open
complement `U`. For an injective (abelian) sheaf `F` on `X` one gets `H^i_Z(Y, π_* F) = 0` for
`i > 1` (an injective sheaf is flabby and `π_*` preserves flabby sheaves). Does this also hold for
`i = 1`? The asker's own equivalent reformulation: is `(π_* F)(Y) → (π_* F)(U)` surjective for all
`U` and all injective `F`? (The asker proves it for the Zariski topology.) The claim formalized
below is the affirmative one, in that reformulation, for an arbitrary morphism of sites.

Conventions and reading choices.
* A site is a small category with a Grothendieck topology (`C : Type u` with `SmallCategory C`).
  `(C, J)` is the site of `Y` and `(D, K)` is the site of `X`. Sheaves are sheaves of abelian
  groups, `Sheaf K AddCommGrpCat.{u}`, and `Injective F` means injective as an object of the
  category of abelian sheaves on `X`.
* A morphism of sites `π : X → Y` is given, as in SGA 4 (IV 4.9) and as in Mathlib's
  `Functor.sheafAdjunctionContinuous`, by a functor `u : C ⥤ D` (from the site of `Y` to the site
  of `X`) that is continuous (`Functor.IsContinuous J K`, i.e. `F ↦ F ∘ u.op` sends sheaves to
  sheaves), such that the pushforward `π_* = u.sheafPushforwardContinuous` has a left adjoint
  `π^{-1}` (inverse image) on sheaves of sets, and `π^{-1}` is left exact (preserves finite
  limits). This is `IsMorphismOfSites` below. The pushforward of an abelian sheaf `F` is
  `(π_* F)(W) = F(u W)`, with restriction maps `F(u W) → F(u V)` induced by `u.map j`.
* The question is about `U ⊆ Y` open. In a general site the corresponding notion is a
  monomorphism `j : V ⟶ W` of `C` (in the small etale site of a scheme the monomorphisms are
  exactly the open immersions, since an etale monomorphism is an open immersion; for a general
  morphism `V ⟶ W`, such as a finite etale cover, surjectivity of restriction can fail, so
  `Mono j` is the right reading of `U` open). The object `Y` is replaced by an arbitrary object
  `W` of `C` (in the small etale site of `Y`, `W = Y` is the terminal object). So the statement
  below contains the question (`W = Y`, `V = U`) and is stated for every small site, as in the
  question, which speaks of an arbitrary morphism of sites.
* The closed subscheme `Z` and the groups `H^i_Z` do not occur: the question itself reduces the
  case `i = 1` to the surjectivity of the restriction map `(π_* F)(W) → (π_* F)(V)`, which is
  what `main` states. Surjectivity is surjectivity of the underlying map of abelian groups.
-/

open CategoryTheory

universe u

namespace OMA.S_mo_128069

/-- `u : C ⥤ D` (continuous) defines a morphism of sites `(D, K) → (C, J)`: the pushforward of
sheaves of sets `F ↦ F ∘ u.op` has a left adjoint (the inverse image `π^{-1}`) which preserves
finite limits. -/
def IsMorphismOfSites {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) (u : C ⥤ D)
    [u.IsContinuous J K] : Prop :=
  ∃ L : Sheaf J (Type u) ⥤ Sheaf K (Type u),
    Nonempty (L ⊣ u.sheafPushforwardContinuous (Type u) J K) ∧ Limits.PreservesFiniteLimits L

-- Sanity check: the hypotheses are satisfiable, the identity functor of a site is a morphism of
-- sites.
example {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) :
    IsMorphismOfSites J J (𝟭 C) :=
  ⟨𝟭 _, ⟨Adjunction.ofNatIsoRight Adjunction.id
    (Functor.sheafPushforwardContinuousId (Type u) J).symm⟩, inferInstance⟩

/-- For a morphism of sites `π : X → Y`, an injective abelian sheaf `F` on `X` and an open
(a monomorphism `j : V ⟶ W` of the site of `Y`), the restriction map
`(π_* F)(W) → (π_* F)(V)` is surjective. -/
theorem main : ∀ {C : Type u} [SmallCategory C] {D : Type u} [SmallCategory D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (u : C ⥤ D) [u.IsContinuous J K], IsMorphismOfSites J K u →
    ∀ (F : Sheaf K AddCommGrpCat.{u}), Injective F →
    ∀ {V W : C} (j : V ⟶ W), Mono j →
      Function.Surjective
        ((((u.sheafPushforwardContinuous AddCommGrpCat.{u} J K).obj F).obj.map j.op).hom) := by
  sorry

end OMA.S_mo_128069
