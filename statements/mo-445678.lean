import Mathlib

/-!
# MathOverflow 445678

Source: https://mathoverflow.net/questions/445678

On a Noetherian scheme, every quasi-coherent module is the filtered
colimit of its coherent submodules. The proposed relative version is:
if `f : X → S` is a morphism of Noetherian schemes and `ℱ` is a
quasi-coherent `𝒪_X`-module which is flat over `S`, then `ℱ` is the
filtered colimit of its coherent `𝒪_X`-submodules that are flat over
`S`. (The source also suggests taking `f` projective and flat; we
state the claim for a general morphism of Noetherian schemes, of
which that is a special case.)

A special case of particular interest in the source: if `X` is a
scheme over a field `k`, `A` is an Artinian local `k`-algebra with
residue field `k`, and `ℱ` is quasi-coherent on `X_A := X ×_k Spec A`
and flat over `A`, then `ℱ` is the filtered colimit of its coherent
submodules that are flat over `A`.

On a locally Noetherian scheme, a quasi-coherent sheaf of finite type
is coherent. Flatness over the base is expressed on affine opens via
flatness of sections.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OMA.S_mo_445678

universe u

/-- On a locally Noetherian scheme, coherent means quasi-coherent of
finite type. -/
def IsCoherent {X : Scheme.{u}} (M : X.Modules) : Prop :=
  M.IsQuasicoherent ∧ SheafOfModules.IsFiniteType M

/-- An `𝒪_X`-module is flat over `S` along `f : X ⟶ S` if, on affine
opens, its sections are flat over the corresponding sections of `𝒪_S`. -/
def IsFlatOver {X S : Scheme.{u}} (f : X ⟶ S) (M : X.Modules) : Prop :=
  ∀ (U : X.Opens) (V : S.Opens) (h : U ≤ f ⁻¹ᵁ V),
    IsAffineOpen U →
      IsAffineOpen V →
        letI : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U h).hom.toAlgebra
        letI : Module Γ(S, V) Γ(M, U) :=
          Module.compHom Γ(M, U) (algebraMap Γ(S, V) Γ(X, U))
        Module.Flat Γ(S, V) Γ(M, U)

/-- `M` is the filtered colimit of its coherent submodules that are
flat over `S` along `f`. -/
def IsFilteredColimitOfCoherentFlatSubs {X S : Scheme.{u}}
    (f : X ⟶ S) (M : X.Modules) : Prop :=
  ∃ (I : Type u) (_ : Category.{u} I) (_ : IsFiltered I)
    (D : I ⥤ X.Modules) (τ : D ⟶ (Functor.const I).obj M),
      (∀ i, Mono (τ.app i) ∧ IsCoherent (D.obj i) ∧ IsFlatOver f (D.obj i)) ∧
        Nonempty (IsColimit (Cocone.mk M τ))

/-- If `f : X → S` is a morphism of Noetherian schemes and `ℱ` is
quasi-coherent and flat over `S`, is `ℱ` the filtered colimit of its
coherent submodules that are flat over `S`? And does the same hold
for a quasi-coherent sheaf on `X_A := X ×_k Spec A` that is flat over
an Artinian local `k`-algebra `A` with residue field `k`? -/
theorem main :
    (∀ {X S : Scheme.{u}} [IsNoetherian X] [IsNoetherian S] (f : X ⟶ S)
        (M : X.Modules),
      M.IsQuasicoherent →
        IsFlatOver f M →
          IsFilteredColimitOfCoherentFlatSubs f M) ∧
      (∀ (k : Type u) [Field k] (X : Scheme.{u}) (π : X ⟶ Spec (.of k))
          (A : Type u) [CommRing A] [IsLocalRing A] [IsArtinianRing A] [Algebra k A]
          (_ : IsLocalRing.ResidueField A ≃+* k),
        let XA := Limits.pullback π (Spec.map (CommRingCat.ofHom (algebraMap k A)))
        ∀ (M : XA.Modules),
          M.IsQuasicoherent →
            IsFlatOver (Limits.pullback.snd π _) M →
              IsFilteredColimitOfCoherentFlatSubs (Limits.pullback.snd π _) M) := by
  sorry

end OMA.S_mo_445678
