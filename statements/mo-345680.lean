import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialNerve

/-!
# Can an ∞-topos have no Grothendieck ∞-site presentation?

Charles Rezk asks for an example excluding every small site, including sites
with a different underlying ∞-category from the initial presentation.
Source: https://mathoverflow.net/questions/345680
Credit: @tomkimberlin

We use right fibrations to model presheaves of spaces. Their simplicial
mapping spaces and the homotopy-coherent nerve retain the higher morphisms.
In Lurie, *Higher Topos Theory*, §§2.1–2.2, Corollaries 2.2.3.13–14
identify equivalences and fibrations between these models. A small family of
arrows presents an accessible localization (§5.5.4). Proposition 6.2.1.1
characterizes left exactness by base change, and Proposition 6.2.2.17
identifies Grothendieck ∞-topologies with topological localizations of the
presheaf ∞-category. These facts allow a statement directly in terms of small
families of arrows. The existential theorem is the example sought by Rezk.
Reference: https://www.math.ias.edu/~lurie/papers/HTT.pdf
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace OMA.S_mo_345680

universe u

/-- A right fibration lifts the horns Λⁿᵢ with 0 < i ≤ n. -/
def IsRightFibration {X C : SSet.{u}} (p : X ⟶ C) : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 1)), 0 < i → HasLiftingProperty (SSet.horn n i).ι p

/-- Small space-valued presheaves on a small quasicategory, presented by right fibrations.
The objects form a type in universe u+1, with small mapping spaces in universe u. -/
structure Presheaf (C : SSet.{u}) where
  total : SSet.{u}
  π : total ⟶ C
  right : IsRightFibration π

variable {C : SSet.{u}}

/-- A map between two right fibrations over the base. -/
abbrev Hom (X Y : Presheaf C) :=
  { f : X.total ⟶ Y.total // f ≫ Y.π = X.π }

/-- A simplex of the enriched mapping space of right fibrations over the base. -/
abbrev MapSimplex (X Y : Presheaf C) (k : SimplexCategory) :=
  { f : X.total ⊗ SSet.stdSimplex.obj k ⟶ Y.total //
    f ≫ Y.π = fst _ _ ≫ X.π }

/-- The entire simplicial mapping space, including the requirement of lying over C
in every simplicial degree. -/
def mapSpace (X Y : Presheaf C) : SSet.{u} where
  obj k := MapSimplex X Y k.unop
  map θ := ↾fun f ↦ ⟨(X.total ◁ SSet.stdSimplex.map θ.unop) ≫ f.1, by
    rw [Category.assoc, f.2, whiskerLeft_fst_assoc]⟩
  map_id k := by
    apply ConcreteCategory.hom_ext
    intro f
    apply Subtype.ext
    change (X.total ◁ SSet.stdSimplex.map (𝟙 _)) ≫ f.1 = f.1
    have h : SSet.stdSimplex.map (𝟙 k.unop) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
    calc
      _ = (X.total ◁ 𝟙 (SSet.stdSimplex.obj k.unop)) ≫ f.1 :=
        congrArg (fun h ↦ (X.total ◁ h) ≫ f.1) h
      _ = f.1 := by rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
  map_comp _ _ := by ext; rfl

/-- The restriction map on simplicial mapping spaces. -/
def precomp {X Y : Presheaf C} (f : Hom X Y) (Z : Presheaf C) :
    mapSpace Y Z ⟶ mapSpace X Z where
  app k := ↾fun g ↦ ⟨f.1 ▷ SSet.stdSimplex.obj k.unop ≫ g.1, by
    rw [Category.assoc, g.2, whiskerRight_fst_assoc, f.2]⟩
  naturality _ _ _ := by ext; rfl

/-- A simplicial homotopy equivalence. For maps between Kan complexes this detects
weak homotopy equivalences. -/
def IsSpaceEquivalence {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  ∃ g : Y ⟶ X, Nonempty (SSet.Homotopy (f ≫ g) (𝟙 X)) ∧
    Nonempty (SSet.Homotopy (g ≫ f) (𝟙 Y))

/-- A natural equivalence of quasicategory functors, witnessed by a map out of
the product with the nerve of the walking isomorphism. -/
def NaturallyEquivalent {X Y : SSet.{u}} (f g : X ⟶ Y) : Prop :=
  ∃ H : X ⊗ SSet.coherentIso ⟶ Y,
    lift (𝟙 X) (SSet.const SSet.coherentIso.x₀) ≫ H = f ∧
    lift (𝟙 X) (SSet.const SSet.coherentIso.x₁) ≫ H = g

/-- Equivalence of quasicategories, expressed by mutually inverse functors up to
natural equivalence. -/
def CategoricallyEquivalent (X Y : SSet.{u}) : Prop :=
  ∃ (f : X ⟶ Y) (g : Y ⟶ X), NaturallyEquivalent (f ≫ g) (𝟙 X) ∧
    NaturallyEquivalent (g ≫ f) (𝟙 Y)

/-- The constant simplex of the enriched identity. -/
def mapIdentity (X : Presheaf C) : 𝟙_ SSet ⟶ mapSpace X X where
  app _ := ↾fun _ ↦ ⟨fst _ _, rfl⟩
  naturality _ _ _ := by ext; rfl

/-- Composition at a common simplex parameter. -/
def mapComposition (X Y Z : Presheaf C) :
    mapSpace X Y ⊗ mapSpace Y Z ⟶ mapSpace X Z where
  app _ := ↾fun fg ↦ ⟨lift fg.1.1 (snd _ _) ≫ fg.2.1, by
    rw [Category.assoc, fg.2.2, lift_fst_assoc, fg.1.2]⟩
  naturality _ _ _ := by ext; rfl

/-- The full simplicial subcategory of right fibrations satisfying the object condition P. -/
local instance fullEnrichment (P : Presheaf C → Prop) : EnrichedCategory SSet.{u} (Subtype P) where
  Hom X Y := mapSpace X.1 Y.1
  id X := mapIdentity X.1
  comp X Y Z := mapComposition X.1 Y.1 Z.1
  id_comp _ _ := by ext; rfl
  comp_id _ _ := by ext; rfl
  assoc _ _ _ _ := by ext; rfl

/-- The homotopy-coherent nerve of the full simplicial subcategory on P.
Straightening identifies its ambient quasicategory with presheaves of spaces on C. -/
def fullNerve (P : Presheaf C → Prop) : SSet.{u+1} :=
  SimplicialNerve (ForgetEnrichment SSet.{u} (Subtype P))

open CategoryTheory Limits Simplicial
open scoped Simplicial

/-- A small family of maps in the presheaf ∞-category. A strict map of right
fibrations represents an arbitrary arrow because all objects in the slice model
are cofibrant and the right fibrations are fibrant. -/
structure Generators (C : SSet.{u}) where
  Index : Type u
  source : Index → Presheaf C
  target : Index → Presheaf C
  arrow : (i : Index) → Hom (source i) (target i)

/-- A presheaf is local when mapping into it turns each generator into an
equivalence of spaces. -/
def IsLocal (S : Generators C) (Z : Presheaf C) : Prop :=
  ∀ i, IsSpaceEquivalence (precomp (S.arrow i) Z)

/-- The maps inverted by this accessible localization. -/
def IsLocalEquivalence (S : Generators C) {X Y : Presheaf C} (f : Hom X Y) : Prop :=
  ∀ Z, IsLocal S Z → IsSpaceEquivalence (precomp f Z)

/-- A localization of presheaves of spaces is left exact exactly when its
local equivalences are stable under base change. A strict pullback against a
fibration between fibrant objects computes the homotopy pullback, and every
map into a fibrant object has a fibration replacement. -/
def IsLeftExact (S : Generators C) : Prop :=
  ∀ (P X Z Y : Presheaf C) (p : Hom P X) (q : Hom P Z) (f : Hom X Y) (g : Hom Z Y),
    IsPullback p.1 q.1 f.1 g.1 → IsRightFibration g.1 →
    IsLocalEquivalence S f → IsLocalEquivalence S q

/-- A fibration representative of a monomorphism of space-valued presheaves.
Over each vertex of its total target the fiber is either empty or contractible.
For a fibration this is the homotopy fiber of the map of values at that vertex
of the base. Every monomorphism admits such a fibration representative. -/
noncomputable def RepresentsMono {X Y : Presheaf C} (f : Hom X Y) : Prop :=
  IsRightFibration f.1 ∧ ∀ (y : Δ[0] ⟶ Y.total),
    IsEmpty (Δ[0] ⟶ pullback f.1 y) ∨ IsSpaceEquivalence (pullback.snd f.1 y)

/-- These presentations include exactly the topological localizations when
their local equivalences are stable under base change (HTT §6.2). -/
def HasMonoGenerators (S : Generators C) : Prop :=
  ∀ i, RepresentsMono (S.arrow i)

/-- Rezk asks for an ∞-topos admitting no presentation by sheaves of spaces on
any small Grothendieck ∞-site. All smallness is relative to the same universe. -/
theorem main :
    ∃ (C : SSet.{u}) (_ : SSet.Quasicategory C) (S : Generators C),
      IsLeftExact S ∧
      ∀ (D : SSet.{u}) (_ : SSet.Quasicategory D) (T : Generators D),
        IsLeftExact T → HasMonoGenerators T →
        ¬ CategoricallyEquivalent (fullNerve (IsLocal S)) (fullNerve (IsLocal T)) := by
  sorry

end OMA.S_mo_345680
