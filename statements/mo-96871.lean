import Mathlib

/-!
# An ordinary cokernel can destroy a weak equivalence of simplicial monoids

Source: https://mathoverflow.net/questions/96871

The submonoid is the same constant two-element group on both sides. The
middle map admits a simplicial homotopy inverse after forgetting multiplication.
The induced map of ordinary cokernels identifies two distinct invertible
loops in the simplicial path category. The example uses nerves of groupoids,
where these automorphism groups compute the first homotopy group.

For the James-to-Milnor comparison in the edit, take the simplicial sets
to be constant with A a point and X a pointed two-element set. The map on
components is the reflection of a free monoid on one letter into its free group.
-/

open CategoryTheory Opposite Simplicial

noncomputable section

namespace OMA.S_mo_96871

abbrev SimplicialMonoid := SimplexCategoryᵒᵖ ⥤ MonCat.{0}

def underlying (X : SimplicialMonoid) : SSet.{0} := X ⋙ forget MonCat

def underlyingMap {X Y : SimplicialMonoid} (f : X ⟶ Y) : underlying X ⟶ underlying Y :=
  Functor.whiskerRight f (forget MonCat)

def isCokernel {G : Type} [Monoid G] {M Q : SimplicialMonoid}
    (i : (Functor.const (SimplexCategoryᵒᵖ)).obj (MonCat.of G) ⟶ M) (q : M ⟶ Q) : Prop :=
  (∀ n g, q.app n (i.app n g) = 1) ∧
  ∀ (T : SimplicialMonoid) (f : M ⟶ T), (∀ n g, f.app n (i.app n g) = 1) →
    ∃! k : Q ⟶ T, q ≫ k = f

def SimplicialHomotopic {X Y : SSet.{0}} (f g : X ⟶ Y) : Prop :=
  ∃ h : ∀ n : SimplexCategoryᵒᵖ, X.obj n → (Fin (n.unop.len + 1) →o Fin 2) → Y.obj n,
    (∀ (m n : SimplexCategoryᵒᵖ) (α : m ⟶ n) x s,
      Y.map α (h m x s) = h n (X.map α x) (s.comp α.unop.toOrderHom)) ∧
    (∀ n x, h n x (OrderHom.const _ 0) = f.app n x) ∧
    (∀ n x, h n x (OrderHom.const _ 1) = g.app n x)

def SimplicialHomotopyEquiv {X Y : SSet.{0}} (f : X ⟶ Y) : Prop :=
  ∃ r : Y ⟶ X, SimplicialHomotopic (f ≫ r) (𝟙 X) ∧ SimplicialHomotopic (r ≫ f) (𝟙 Y)

abbrev C₂ := Multiplicative (ZMod 2)

def losesLoop {X Y : SSet.{0}} (f : X ⟶ Y) : Prop :=
  ∃ (x : SSet.hoFunctor.obj X) (a b : x ≅ x), a ≠ b ∧
    (SSet.hoFunctor.map f).toFunctor.mapIso a = (SSet.hoFunctor.map f).toFunctor.mapIso b

def groupReflection : FreeMonoid PUnit →* FreeGroup PUnit :=
  FreeMonoid.lift FreeGroup.of

theorem main :
    (∃ (M K Q R : SimplicialMonoid)
        (iM : (Functor.const (SimplexCategoryᵒᵖ)).obj (MonCat.of C₂) ⟶ M)
        (iK : (Functor.const (SimplexCategoryᵒᵖ)).obj (MonCat.of C₂) ⟶ K)
        (f : M ⟶ K) (qM : M ⟶ Q) (qK : K ⟶ R) (g : Q ⟶ R),
      (∀ n, Function.Injective (iM.app n)) ∧
      (∀ n, Function.Injective (iK.app n)) ∧
      iM ≫ f = iK ∧ SimplicialHomotopyEquiv (underlyingMap f) ∧
      isCokernel iM qM ∧ isCokernel iK qK ∧ qM ≫ g = f ≫ qK ∧
      losesLoop (underlyingMap g)) ∧ ¬ Function.Surjective groupReflection := by
  sorry

end OMA.S_mo_96871
