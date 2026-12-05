import Mathlib

open CategoryTheory TopologicalSpace Opposite

namespace OMA.S_mo_238831

/-- A sheaf of types on `X` is soft if every section over an open neighborhood `U` of a closed
subset `K` agrees on some smaller open neighborhood `W ⊆ U` of `K` with the restriction of a
global section on `X`. -/
def IsSoft {X : Type} [TopologicalSpace X]
    (G : TopCat.Sheaf (Type 0) (TopCat.of X)) : Prop :=
  ∀ (K : Set X), IsClosed K →
    ∀ (U : Opens (TopCat.of X)), K ⊆ (U : Set X) →
    ∀ (s : G.1.obj (op U)),
      ∃ (t : G.1.obj (op ⊤)) (W : Opens (TopCat.of X)) (hWU : W ≤ U),
        K ⊆ (W : Set X) ∧
        G.1.map (homOfLE (le_top : W ≤ ⊤)).op t = G.1.map (homOfLE hWU).op s

/-- Two global endomorphisms of a sheaf of abelian groups agree on an open set `U` if their
components agree on every open subset `V ≤ U`. -/
def AgreesOn {X : Type} [TopologicalSpace X]
    {F : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X)}
    (φ ψ : F ⟶ F) (U : Opens (TopCat.of X)) : Prop :=
  ∀ (V : Opens (TopCat.of X)), V ≤ U → φ.hom.app (op V) = ψ.hom.app (op V)

/-- A sheaf `F` of abelian groups has separation endomorphisms if for every pair of disjoint
closed subsets `A, B ⊆ X`, there exists a global endomorphism `φ : F ⟶ F` restricting to the
identity on an open neighborhood of `A` and to `0` on an open neighborhood of `B`. -/
def HasSeparationEndomorphisms {X : Type} [TopologicalSpace X]
    (F : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X)) : Prop :=
  ∀ (A B : Set X), IsClosed A → IsClosed B → Disjoint A B →
    ∃ (φ : F ⟶ F) (U V : Opens (TopCat.of X)),
      A ⊆ (U : Set X) ∧ B ⊆ (V : Set X) ∧
      AgreesOn φ (𝟙 F) U ∧ AgreesOn φ 0 V

/-- The support of a global sheaf endomorphism `φ : F ⟶ F` is the complement of the union of all
open sets on which `φ` restricts to `0`. -/
def endSupport {X : Type} [TopologicalSpace X]
    {F : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X)}
    (φ : F ⟶ F) : Set X :=
  {x : X | ∀ (V : Opens (TopCat.of X)), x ∈ (V : Set X) → ¬ AgreesOn φ 0 V}

/-- A sheaf `F` of abelian groups admits partitions of unity subordinate to every open cover if
for every open cover `{U_i}_{i : ι}` of `X`, there exists a family `{f_i : F ⟶ F}_{i : ι}` of
global endomorphisms whose supports are locally finite and satisfy `endSupport (f i) ⊆ U i`,
such that locally around every point `x : X`, all but finitely many `f_i` vanish and the finite
sum of the remaining ones agrees with `𝟙 F`. -/
def HasPartitionsOfUnity {X : Type} [TopologicalSpace X]
    (F : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X)) : Prop :=
  ∀ (ι : Type) (U : ι → Opens (TopCat.of X)),
    (⋃ i, (U i : Set X)) = Set.univ →
    ∃ (f : ι → (F ⟶ F)),
      (∀ i, endSupport (f i) ⊆ (U i : Set X)) ∧
      LocallyFinite (fun i => endSupport (f i)) ∧
      ∀ x : X, ∃ (W : Opens (TopCat.of X)) (S : Finset ι),
        x ∈ (W : Set X) ∧
        (∀ i, i ∉ S → AgreesOn (f i) 0 W) ∧
        AgreesOn (∑ i ∈ S, f i) (𝟙 F) W

/-- On a paracompact Hausdorff space `X`, for any sheaf `F` of abelian groups on `X`, the three
standard definitions of a fine sheaf are pairwise equivalent:
(a) the internal endomorphism sheaf `sheafHom F F` is soft;
(b) disjoint closed subsets can be separated by global endomorphisms of `F` equal to `𝟙 F` near
    one closed set and `0` near the other;
(c) every open cover of `X` admits a locally finite partition of unity in `End(F)` subordinate
    to the cover. -/
theorem main :
    ∀ {X : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
      (F : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of X)),
      (IsSoft (CategoryTheory.sheafHom F F) ↔ HasSeparationEndomorphisms F) ∧
      (HasSeparationEndomorphisms F ↔ HasPartitionsOfUnity F) ∧
      (HasPartitionsOfUnity F ↔ IsSoft (CategoryTheory.sheafHom F F)) := by
  sorry

end OMA.S_mo_238831
