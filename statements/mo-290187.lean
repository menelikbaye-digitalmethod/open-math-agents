import Mathlib

/-!
# How are the left and the right group of a bitorsor related?

Source: https://mathoverflow.net/questions/290187

Let `G` and `G'` be group objects in a Grothendieck topos `Sheaf J (Type 0)`. The question asks
whether being locally isomorphic (there exists an object `B` with global support such that the
group objects `B × G` and `B × G'` over `B` are isomorphic over `B`) is sufficient for the
existence of a `G`-`G'`-bitorsor.
-/

namespace OMA.S_mo_290187

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

/-- An object `X` in `Sheaf J (Type 0)` has global support if `toUnit X : X ⟶ 𝟙_` is an epimorphism. -/
def HasGlobalSupport {C : Type} [Category.{0} C] {J : GrothendieckTopology C}
    (X : Sheaf J (Type 0)) : Prop :=
  Epi (toUnit X)

/-- `G` and `G'` are isomorphic as group objects over `B` if there is an isomorphism `B ⊗ G.X ≅ B ⊗ G'.X`
commuting with the projection to `B` and preserving the fiberwise unit and multiplication. -/
def IsGroupIsoOver {C : Type} [Category.{0} C] {J : GrothendieckTopology C}
    (B : Sheaf J (Type 0)) (G G' : Grp (Sheaf J (Type 0))) : Prop :=
  letI : MonObj G.X := G.grp.toMonObj
  letI : MonObj G'.X := G'.grp.toMonObj
  ∃ φ : B ⊗ G.X ≅ B ⊗ G'.X,
    φ.hom ≫ fst B G'.X = fst B G.X ∧
    lift (𝟙 B) (toUnit B ≫ η[G.X]) ≫ φ.hom = lift (𝟙 B) (toUnit B ≫ η[G'.X]) ∧
    lift (fst (B ⊗ G.X) G.X ≫ fst B G.X)
        (lift (fst (B ⊗ G.X) G.X ≫ snd B G.X) (snd (B ⊗ G.X) G.X) ≫ μ[G.X]) ≫ φ.hom =
      lift (fst (B ⊗ G.X) G.X ≫ fst B G.X)
        (lift (fst (B ⊗ G.X) G.X ≫ φ.hom ≫ snd B G'.X)
          (lift (fst (B ⊗ G.X) G.X ≫ fst B G.X) (snd (B ⊗ G.X) G.X) ≫ φ.hom ≫ snd B G'.X) ≫
          μ[G'.X])

/-- `G` and `G'` are locally isomorphic if they become isomorphic over some object `B` with global support. -/
def LocallyIsoGroups {C : Type} [Category.{0} C] {J : GrothendieckTopology C}
    (G G' : Grp (Sheaf J (Type 0))) : Prop :=
  ∃ B : Sheaf J (Type 0), HasGlobalSupport B ∧ IsGroupIsoOver B G G'

/-- A left action of `G` on `P` in `Sheaf J (Type 0)`. -/
def IsLeftAction {C : Type} [Category.{0} C] {J : GrothendieckTopology C}
    (G : Grp (Sheaf J (Type 0))) (P : Sheaf J (Type 0)) (actL : G.X ⊗ P ⟶ P) : Prop :=
  letI : MonObj G.X := G.grp.toMonObj
  lift (toUnit P ≫ η[G.X]) (𝟙 P) ≫ actL = 𝟙 P ∧
  (α_ G.X G.X P).hom ≫ (G.X ◁ actL) ≫ actL = (μ[G.X] ▷ P) ≫ actL

/-- A right action of `G'` on `P` in `Sheaf J (Type 0)`. -/
def IsRightAction {C : Type} [Category.{0} C] {J : GrothendieckTopology C}
    (G' : Grp (Sheaf J (Type 0))) (P : Sheaf J (Type 0)) (actR : P ⊗ G'.X ⟶ P) : Prop :=
  letI : MonObj G'.X := G'.grp.toMonObj
  lift (𝟙 P) (toUnit P ≫ η[G'.X]) ≫ actR = 𝟙 P ∧
  (α_ P G'.X G'.X).inv ≫ (actR ▷ G'.X) ≫ actR = (P ◁ μ[G'.X]) ≫ actR

/-- A left `G`-torsor `P` has global support and an invertible shear map `(g, p) ↦ (g • p, p)`. -/
def IsLeftTorsor {C : Type} [Category.{0} C] {J : GrothendieckTopology C}
    (G : Grp (Sheaf J (Type 0))) (P : Sheaf J (Type 0)) (actL : G.X ⊗ P ⟶ P) : Prop :=
  HasGlobalSupport P ∧ IsLeftAction G P actL ∧ IsIso (lift actL (snd G.X P))

/-- A right `G'`-torsor `P` has global support and an invertible shear map `(p, g') ↦ (p, p • g')`. -/
def IsRightTorsor {C : Type} [Category.{0} C] {J : GrothendieckTopology C}
    (G' : Grp (Sheaf J (Type 0))) (P : Sheaf J (Type 0)) (actR : P ⊗ G'.X ⟶ P) : Prop :=
  HasGlobalSupport P ∧ IsRightAction G' P actR ∧ IsIso (lift (fst P G'.X) actR)

/-- A `G`-`G'`-bitorsor is an object `P` carrying commuting left `G`-torsor and right `G'`-torsor actions. -/
def IsBitorsor {C : Type} [Category.{0} C] {J : GrothendieckTopology C}
    (G G' : Grp (Sheaf J (Type 0))) (P : Sheaf J (Type 0))
    (actL : G.X ⊗ P ⟶ P) (actR : P ⊗ G'.X ⟶ P) : Prop :=
  IsLeftTorsor G P actL ∧ IsRightTorsor G' P actR ∧
  (α_ G.X P G'.X).hom ≫ (G.X ◁ actR) ≫ actL = (actL ▷ G'.X) ≫ actR

/-- Existence of a `G`-`G'`-bitorsor in `Sheaf J (Type 0)`. -/
def ExistsBitorsor {C : Type} [Category.{0} C] {J : GrothendieckTopology C}
    (G G' : Grp (Sheaf J (Type 0))) : Prop :=
  ∃ (P : Sheaf J (Type 0)) (actL : G.X ⊗ P ⟶ P) (actR : P ⊗ G'.X ⟶ P), IsBitorsor G G' P actL actR

/-- Whether locally isomorphic group objects in every Grothendieck topos admit a bitorsor. -/
theorem main :
    ∀ (C : Type) [Category.{0} C] (J : GrothendieckTopology C)
      (G G' : Grp (Sheaf J (Type 0))),
      LocallyIsoGroups G G' → ExistsBitorsor G G' := by
  sorry

end OMA.S_mo_290187
