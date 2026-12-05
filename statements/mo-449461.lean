import Mathlib
/-! # Compact generators of D-Mod via Mayer Vietoris
https://mathoverflow.net/questions/449461

Conditional recollement criterion. The restrictions preserve coproducts, commute with shift,
and jointly detect zero objects (the consequence of the localization triangle).
-/
namespace OMA.S_mo_449461
open CategoryTheory CategoryTheory.Limits
universe w v u
/-- Every map into a coproduct is supported on a finite subcoproduct: its composites
with two maps out agree whenever those maps agree on the finite set of summands. -/
def Compact {C : Type u} [Category.{v} C] (A : C) : Prop :=
  ∀ (I : Type w) (Y : I → C) (c : Cofan Y), IsColimit c → ∀ f : A ⟶ c.pt,
    ∃ s : Finset I, ∀ (T : C) (g h : c.pt ⟶ T),
      (∀ i ∈ s, c.inj i ≫ g = c.inj i ≫ h) → f ≫ g = f ≫ h

def Generates {C : Type u} [Category.{v} C] [HasShift C ℤ] (A : C) : Prop :=
  ∀ M : C, (∀ n : ℤ, Subsingleton (A ⟶ M⟦n⟧)) → IsZero M

/-- Preservation of coproducts written using their universal cocones. -/
def ContinuousSums {C D : Type u} [Category.{v} C] [Category.{v} D] (R : C ⥤ D) : Prop :=
  ∀ (I : Type w) (Y : I → C) (c : Cofan Y), IsColimit c →
    Nonempty (IsColimit (Cofan.mk (R.obj c.pt) (fun i => R.map (c.inj i))))

theorem main : ∀ {U Z X : Type u} [Category.{v} U] [Category.{v} Z] [Category.{v} X]
    [Preadditive U] [Preadditive Z] [Preadditive X] [HasBinaryBiproducts X]
    [HasCoproducts.{w} U] [HasCoproducts.{w} Z] [HasCoproducts.{w} X]
    [HasShift U ℤ] [HasShift Z ℤ] [HasShift X ℤ]
    (jBang : U ⥤ X) (jStar : X ⥤ U) (iStar : Z ⥤ X) (iShriek : X ⥤ Z)
    (_ : jBang ⊣ jStar) (_ : iStar ⊣ iShriek)
    (_ : ContinuousSums.{w} jStar) (_ : ContinuousSums.{w} iShriek)
    (_ : ∀ (M : X) (n : ℤ), jStar.obj (M⟦n⟧) ≅ (jStar.obj M)⟦n⟧)
    (_ : ∀ (M : X) (n : ℤ), iShriek.obj (M⟦n⟧) ≅ (iShriek.obj M)⟦n⟧)
    (_ : ∀ M, IsZero (jStar.obj M) → IsZero (iShriek.obj M) → IsZero M)
    (a : U) (b : Z), Compact.{w} a → Compact.{w} b → Generates a → Generates b →
    Compact.{w} (jBang.obj a ⊞ iStar.obj b) ∧ Generates (jBang.obj a ⊞ iStar.obj b) := by sorry
end OMA.S_mo_449461
