import OMAStatements.S_mo_362353

open CategoryTheory MonoidalCategory
open scoped MonoidalCategory TensorProduct

universe u

namespace MO362353
noncomputable section

/-- A module with a distinguished submodule of scalar-valued linear forms. -/
structure Paired (R : Type u) [CommRing R] where
  M : ModuleCat.{u} R
  tests : Submodule R (M →ₗ[R] R)

namespace Paired

variable {R : Type u} [CommRing R]

def maps (X Y : Paired R) : Submodule R (X.M →ₗ[R] Y.M) where
  carrier := {f | ∀ p ∈ Y.tests, p.comp f ∈ X.tests}
  zero_mem' := by intro p hp; simp
  add_mem' := by
    intro f g hf hg p hp
    rw [LinearMap.comp_add]
    exact X.tests.add_mem (hf p hp) (hg p hp)
  smul_mem' := by
    intro a f hf p hp
    rw [LinearMap.comp_smul]
    exact X.tests.smul_mem a (hf p hp)

instance : Category (Paired R) where
  Hom X Y := maps X Y
  id X := ⟨LinearMap.id, fun p hp => by simp only [LinearMap.comp_id]; exact hp⟩
  comp f g := ⟨g.val.comp f.val, fun p hp => f.property _ (g.property _ hp)⟩
  id_comp f := by apply Subtype.ext; exact LinearMap.comp_id _
  comp_id f := by apply Subtype.ext; exact LinearMap.id_comp _
  assoc f g h := by rfl

abbrev lin {X Y : Paired R} (f : X ⟶ Y) : X.M →ₗ[R] Y.M := f.val

lemma hom_ext {X Y : Paired R} (f g : X ⟶ Y)
    (h : ∀ x, lin f x = lin g x) : f = g :=
  Subtype.ext (LinearMap.ext h)

instance : Preadditive (Paired R) where
  homGroup X Y := inferInstanceAs (AddCommGroup (maps X Y))
  add_comp _ _ _ f g h := hom_ext _ _ (fun x => map_add (lin h) (lin f x) (lin g x))
  comp_add _ _ _ _ _ _ := rfl

abbrev forget : Paired R ⥤ ModuleCat.{u} R where
  obj := Paired.M
  map f := ModuleCat.ofHom (lin f)

instance : (forget (R := R)).Faithful where
  map_injective h := Subtype.ext (congrArg ModuleCat.Hom.hom h)

instance : (forget (R := R)).Additive where
  map_add := by intros; rfl

def sectionL {X Y : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] (p : (X ⊗[R] Y) →ₗ[R] R) (y : Y) : X →ₗ[R] R :=
  p.comp ((TensorProduct.mk R X Y).flip y)

def sectionR {X Y : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] (p : (X ⊗[R] Y) →ₗ[R] R) (x : X) : Y →ₗ[R] R :=
  p.comp (TensorProduct.mk R X Y x)

@[simp] lemma sectionL_apply {X Y : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] (p : (X ⊗[R] Y) →ₗ[R] R) (y : Y) (x : X) :
    sectionL p y x = p (x ⊗ₜ[R] y) := rfl

@[simp] lemma sectionR_apply {X Y : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] (p : (X ⊗[R] Y) →ₗ[R] R) (x : X) (y : Y) :
    sectionR p x y = p (x ⊗ₜ[R] y) := rfl

/-- A test of the tensor product has a permitted section in each variable. -/
abbrev tensor (X Y : Paired R) : Paired R where
  M := ModuleCat.of R (X.M ⊗[R] Y.M)
  tests :=
    { carrier := {p | (∀ y : Y.M, sectionL p y ∈ X.tests) ∧ (∀ x : X.M, sectionR p x ∈ Y.tests)}
      zero_mem' := by constructor <;> intro x <;> simp [sectionL, sectionR]
      add_mem' := by
        intro p q hp hq
        exact ⟨fun y => X.tests.add_mem (hp.1 y) (hq.1 y),
          fun x => Y.tests.add_mem (hp.2 x) (hq.2 x)⟩
      smul_mem' := by
        intro a p hp
        exact ⟨fun y => X.tests.smul_mem a (hp.1 y),
          fun x => Y.tests.smul_mem a (hp.2 x)⟩ }

def tensorMap {X X' Y Y' : Paired R} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensor X Y ⟶ tensor X' Y' :=
  ⟨TensorProduct.map (lin f) (lin g), by
    intro p hp
    constructor
    · intro y
      have h : sectionL (p.comp (TensorProduct.map (lin f) (lin g))) y =
          (sectionL p (lin g y)).comp (lin f) := LinearMap.ext (by intro x; simp)
      rw [h]
      exact f.property _ (hp.1 _)
    · intro x
      have h : sectionR (p.comp (TensorProduct.map (lin f) (lin g))) x =
          (sectionR p (lin f x)).comp (lin g) := LinearMap.ext (by intro y; simp)
      rw [h]
      exact g.property _ (hp.2 _)⟩

abbrev unit : Paired R where
  M := ModuleCat.of R R
  tests := ⊤

lemma sectionL_tmul {X Y Z : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z] (p : (X ⊗[R] (Y ⊗[R] Z)) →ₗ[R] R)
    (S : Submodule R (X →ₗ[R] R)) (h : ∀ y z, sectionL p (y ⊗ₜ[R] z) ∈ S)
    (w : Y ⊗[R] Z) : sectionL p w ∈ S := by
  induction w using TensorProduct.induction_on with
  | zero =>
    have h₀ : sectionL p 0 = 0 := LinearMap.ext (by intro x; simp)
    rw [h₀]; exact S.zero_mem
  | tmul y z => exact h y z
  | add a b ha hb =>
    have hadd : sectionL p (a + b) = sectionL p a + sectionL p b :=
      LinearMap.ext (by intro x; simp [TensorProduct.tmul_add])
    exact hadd ▸ S.add_mem ha hb

lemma sectionR_tmul {X Y Z : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z] (p : ((X ⊗[R] Y) ⊗[R] Z) →ₗ[R] R)
    (S : Submodule R (Z →ₗ[R] R)) (h : ∀ x y, sectionR p (x ⊗ₜ[R] y) ∈ S)
    (w : X ⊗[R] Y) : sectionR p w ∈ S := by
  induction w using TensorProduct.induction_on with
  | zero =>
    have h₀ : sectionR p 0 = 0 := LinearMap.ext (by intro x; simp)
    rw [h₀]; exact S.zero_mem
  | tmul x y => exact h x y
  | add a b ha hb =>
    have hadd : sectionR p (a + b) = sectionR p a + sectionR p b :=
      LinearMap.ext (by intro x; simp [TensorProduct.add_tmul])
    exact hadd ▸ S.add_mem ha hb

def fromLinearIso {X Y : Paired R} (e : X.M ≃ₗ[R] Y.M)
    (h : ∀ p ∈ Y.tests, p.comp e.toLinearMap ∈ X.tests)
    (k : ∀ p ∈ X.tests, p.comp e.symm.toLinearMap ∈ Y.tests) : X ≅ Y where
  hom := ⟨e.toLinearMap, h⟩
  inv := ⟨e.symm.toLinearMap, k⟩
  hom_inv_id := hom_ext _ _ e.symm_apply_apply
  inv_hom_id := hom_ext _ _ e.apply_symm_apply

def assoc (X Y Z : Paired R) : tensor (tensor X Y) Z ≅ tensor X (tensor Y Z) := by
  apply fromLinearIso (TensorProduct.assoc R X.M Y.M Z.M)
  · intro p hp
    constructor
    · intro z
      constructor
      · intro y
        convert hp.1 (y ⊗ₜ[R] z) using 1
        ext x; rfl
      · intro x
        convert (hp.2 x).1 z using 1
        ext y; rfl
    · apply sectionR_tmul
      intro x y
      convert (hp.2 x).2 y using 1
      ext z; rfl
  · intro p hp
    constructor
    · apply sectionL_tmul
      intro y z
      convert (hp.1 z).1 y using 1
      ext x; rfl
    · intro x
      constructor
      · intro z
        convert (hp.1 z).2 x using 1
        ext y; rfl
      · intro y
        convert hp.2 (x ⊗ₜ[R] y) using 1
        ext z; rfl

def leftUnit (X : Paired R) : tensor unit X ≅ X := by
  apply fromLinearIso (TensorProduct.lid R X.M)
  · intro p hp
    constructor
    · intro; exact Submodule.mem_top
    · intro r
      convert X.tests.smul_mem r hp using 1
      ext x
      change p (r • x) = r * p x
      exact map_smul p r x
  · intro p hp
    convert hp.2 (1 : R) using 1
    ext x
    rfl

def rightUnit (X : Paired R) : tensor X unit ≅ X := by
  apply fromLinearIso (TensorProduct.rid R X.M)
  · intro p hp
    constructor
    · intro r
      convert X.tests.smul_mem r hp using 1
      ext x
      change p (r • x) = r * p x
      exact map_smul p r x
    · intro; exact Submodule.mem_top
  · intro p hp
    convert hp.1 (1 : R) using 1
    ext x
    rfl

instance : MonoidalCategoryStruct (Paired R) where
  tensorObj := tensor
  whiskerLeft X _ _ f := tensorMap (𝟙 X) f
  whiskerRight f Y := tensorMap f (𝟙 Y)
  tensorHom := tensorMap
  tensorUnit := unit
  associator := assoc
  leftUnitor := leftUnit
  rightUnitor := rightUnit

def inducing : Monoidal.InducingFunctorData (forget (R := R)) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq := by intros; simp [Iso.refl]; rfl
  whiskerRight_eq := by intros; simp [Iso.refl]; rfl
  tensorHom_eq := by intros; simp [Iso.refl]; rfl
  associator_eq _ _ _ := by ext1; exact TensorProduct.ext (TensorProduct.ext rfl)
  leftUnitor_eq _ := by ext1; exact TensorProduct.ext rfl
  rightUnitor_eq _ := by ext1; exact TensorProduct.ext rfl

instance : MonoidalCategory (Paired R) := Monoidal.induced forget inducing

instance : (forget (R := R)).Monoidal := Monoidal.fromInducedMonoidal forget inducing

instance : MonoidalPreadditive (Paired R) := monoidalPreadditive_of_faithful forget

end Paired
end
end MO362353
namespace MO362353.Paired
noncomputable section

variable {R : Type u} [CommRing R]

def evalTest {X Y : Paired R} (x : X.M) (p : Y.tests) : maps X Y →ₗ[R] R where
  toFun f := p.val (lin f x)
  map_add' f g := map_add p.val (lin f x) (lin g x)
  map_smul' a f := map_smul p.val a (lin f x)

/-- The internal hom uses the submodule of permitted maps, with tests generated by evaluation. -/
abbrev internal (X Y : Paired R) : Paired R where
  M := ModuleCat.of R (maps X Y)
  tests := Submodule.span R (Set.range (fun xp : X.M × Y.tests => evalTest xp.1 xp.2))

lemma evalTest_mem {X Y : Paired R} (x : X.M) (p : Y.tests) :
    evalTest x p ∈ (internal X Y).tests :=
  Submodule.subset_span ⟨(x, p), rfl⟩

lemma pullbackTests {S T : Paired R} (f : S.M →ₗ[R] T.M) {G : Set (T.M →ₗ[R] R)}
    (hT : T.tests = Submodule.span R G)
    (h : ∀ p ∈ G, p.comp f ∈ S.tests) : ∀ p ∈ T.tests, p.comp f ∈ S.tests := by
  intro p hp
  rw [hT] at hp
  let pull : (T.M →ₗ[R] R) →ₗ[R] (S.M →ₗ[R] R) :=
    { toFun := fun q => q.comp f, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hle : Submodule.span R G ≤ S.tests.comap pull := Submodule.span_le.mpr h
  exact hle hp

def internalMap (X : Paired R) {Y Z : Paired R} (g : Y ⟶ Z) :
    internal X Y ⟶ internal X Z := by
  let lift : (internal X Y).M →ₗ[R] (internal X Z).M :=
    { toFun := fun f => f ≫ g
      map_add' := fun f h => Preadditive.add_comp X Y Z f h g
      map_smul' := fun a f => Subtype.ext (LinearMap.comp_smul _ _ _) }
  refine ⟨lift, pullbackTests lift rfl ?_⟩
  rintro _ ⟨⟨x, p⟩, rfl⟩
  exact evalTest_mem x ⟨p.val.comp (lin g), g.property _ p.property⟩

abbrev internalFunctor (X : Paired R) : Paired R ⥤ Paired R where
  obj Y := internal X Y
  map g := internalMap X g
  map_id Y := hom_ext _ _ (by
    intro f
    change f ≫ 𝟙 Y = f
    exact Category.comp_id (show X ⟶ Y from f))
  map_comp f g := hom_ext _ _ (by
    intro h
    change h ≫ (f ≫ g) = (h ≫ f) ≫ g
    exact (Category.assoc h f g).symm)

def curry {X Y Z : Paired R} (f : tensor X Y ⟶ Z) : Y ⟶ internal X Z := by
  let raw : Y.M →ₗ[R] X.M →ₗ[R] Z.M :=
    (LinearMap.compr₂ (TensorProduct.mk R X.M Y.M) (lin f)).flip
  let lift : Y.M →ₗ[R] (internal X Z).M := raw.codRestrict (maps X Z) (by
    intro y p hp
    exact (f.property p hp).1 y)
  refine ⟨lift, pullbackTests lift rfl ?_⟩
  rintro _ ⟨⟨x, p⟩, rfl⟩
  exact (f.property p.val p.property).2 x

def uncurry {X Y Z : Paired R} (f : Y ⟶ internal X Z) : tensor X Y ⟶ Z := by
  let raw : Y.M →ₗ[R] X.M →ₗ[R] Z.M := (maps X Z).subtype.comp (lin f)
  let lift := TensorProduct.lift raw.flip
  refine ⟨lift, ?_⟩
  intro p hp
  constructor
  · intro y
    have h : sectionL (p.comp lift) y = p.comp (lin (lin f y)) :=
      LinearMap.ext (by intro x; simp [lift, raw])
    rw [h]
    exact (lin f y).property p hp
  · intro x
    have h : sectionR (p.comp lift) x = (evalTest x ⟨p, hp⟩).comp (lin f) :=
      LinearMap.ext (by intro y; simp [lift, raw, evalTest])
    rw [h]
    exact f.property _ (evalTest_mem x ⟨p, hp⟩)

@[simp] lemma curry_apply {X Y Z : Paired R} (f : tensor X Y ⟶ Z) (x : X.M) (y : Y.M) :
    lin (lin (curry f) y) x = lin f (x ⊗ₜ[R] y) := rfl

@[simp] lemma uncurry_apply {X Y Z : Paired R} (f : Y ⟶ internal X Z) (x : X.M) (y : Y.M) :
    lin (uncurry f) (x ⊗ₜ[R] y) = lin (lin f y) x := rfl

lemma tensorHom_ext {X Y Z : Paired R} (f g : tensor X Y ⟶ Z)
    (h : ∀ x y, lin f (x ⊗ₜ[R] y) = lin g (x ⊗ₜ[R] y)) : f = g :=
  Subtype.ext (TensorProduct.ext' h)

def homEquiv (X Y Z : Paired R) : (tensor X Y ⟶ Z) ≃ (Y ⟶ internal X Z) where
  toFun := curry
  invFun := uncurry
  left_inv f := tensorHom_ext _ _ (by
    intro x y
    rw [uncurry_apply, curry_apply])
  right_inv f := hom_ext _ _ (fun y => hom_ext _ _ (by
    intro x
    rw [curry_apply, uncurry_apply]))

def closedCore (X : Paired R) : Adjunction.CoreHomEquiv (tensorLeft X) (internalFunctor X) where
  homEquiv Y Z := by
    change (tensor X Y ⟶ Z) ≃ (Y ⟶ internal X Z)
    exact homEquiv X Y Z
  homEquiv_naturality_left_symm := by
    intros
    apply tensorHom_ext
    intro x y
    rfl
  homEquiv_naturality_right := by
    intros
    apply hom_ext
    intro y
    apply hom_ext
    intro x
    rfl

instance : MonoidalClosed (Paired R) where
  closed X := ⟨internalFunctor X, Adjunction.mkOfHomEquiv (closedCore X)⟩

lemma curry_eq {X Y Z : Paired R} (f : tensor X Y ⟶ Z) :
    MonoidalClosed.curry (A := X) (X := Z) (Y := Y) f =
      (show Y ⟶ (ihom X).obj Z from curry f) := by
  change (Adjunction.mkOfHomEquiv (closedCore X)).homEquiv Y Z f = _
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  rfl

end
end MO362353.Paired
namespace MO362353
noncomputable section

open Paired

variable {A : Type u} [Ring A] [StarRing A]

abbrev Coords (A : Type u) := Fin 3 → A

/-- The square-zero ideal holds the three values of the form without using a noncommutative scalar ring. -/
abbrev Scalar (A : Type u) [Ring A] := TrivSqZeroExt ℤ (Coords A)

instance : Module ℤᵐᵒᵖ (Coords A) :=
  Module.compHom _ (RingEquiv.toOpposite ℤ).symm.toRingHom

instance : IsCentralScalar ℤ (Coords A) where
  op_smul_eq_smul _ _ := rfl

def scalarFst (A : Type u) [Ring A] : Scalar A →+* ℤ where
  toFun := TrivSqZeroExt.fst
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

instance : Module (Scalar A) (Coords A) := Module.compHom _ (scalarFst A)

def next (i : Fin 3) : Fin 3 := i + 1

lemma next_ne : ∀ i : Fin 3, next i ≠ i := by decide
lemma next_next_ne : ∀ i : Fin 3, next (next i) ≠ i := by decide
lemma next_three : ∀ i : Fin 3, next (next (next i)) = i := by decide

def vec (i : Fin 3) : Coords A := fun j => if j = i then 1 else 0

/-- Each directed edge of the three-cycle contributes one component of the symmetric form. -/
def pair (x y : Coords A) : Coords A :=
  fun i => star (x i) * y (next i) + star (y i) * x (next i)

lemma pair_symm (x y : Coords A) : pair x y = pair y x :=
  funext (fun _ => add_comm _ _)

def pairAdd (x : Coords A) : Coords A →+ Coords A where
  toFun := pair x
  map_zero' := by ext i; simp [pair]
  map_add' y z := by
    ext i
    simp [pair, mul_add, add_mul, add_add_add_comm]

def formLinearRight (x : Coords A) : Coords A →ₗ[Scalar A] Scalar A where
  toFun y := TrivSqZeroExt.inr (pair x y)
  map_add' y z := by
    change TrivSqZeroExt.inr (pairAdd x (y + z)) = _
    rw [map_add, TrivSqZeroExt.inr_add]
    rfl
  map_smul' r y := by
    change TrivSqZeroExt.inr (pairAdd x (r.fst • y)) = r * TrivSqZeroExt.inr (pairAdd x y)
    rw [map_zsmul]
    ext
    · simp [TrivSqZeroExt.fst_mul]
    · simp [TrivSqZeroExt.snd_mul]

def formLinear : Coords A →ₗ[Scalar A] Coords A →ₗ[Scalar A] Scalar A where
  toFun := formLinearRight
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change TrivSqZeroExt.inr (R := ℤ) (pair (x + y) z) =
      TrivSqZeroExt.inr (pair x z) + TrivSqZeroExt.inr (pair y z)
    rw [pair_symm (x + y), pair_symm x z, pair_symm y z]
    exact (formLinearRight z).map_add x y
  map_smul' r x := by
    apply LinearMap.ext
    intro z
    change TrivSqZeroExt.inr (R := ℤ) (pair (r • x) z) = r * TrivSqZeroExt.inr (pair x z)
    rw [pair_symm (r • x), pair_symm x z]
    exact (formLinearRight z).map_smul r x

lemma formLinear_symm (x y : Coords A) : formLinear x y = formLinear y x :=
  congrArg TrivSqZeroExt.inr (pair_symm x y)

abbrev object (A : Type u) [Ring A] [StarRing A] : Paired (Scalar A) where
  M := ModuleCat.of _ (Coords A)
  tests := LinearMap.range formLinear

lemma section_mem (x : Coords A) : formLinear x ∈ (object A).tests := ⟨x, rfl⟩

lemma unit_map_mem (p : (object A).M →ₗ[Scalar A] Scalar A)
    (hp : p ∈ (object A).tests) : ∀ q ∈ (unit (R := Scalar A)).tests,
      q.comp p ∈ (object A).tests := by
  intro q hq
  have hq' : q.comp p = q 1 • p := by
    apply LinearMap.ext
    intro x
    change q (p x) = q 1 * p x
    rw [mul_comm]
    have h := map_smul q (p x) (1 : Scalar A)
    change q (p x * 1) = p x * q 1 at h
    simpa only [mul_one] using h
  rw [hq']
  exact (object A).tests.smul_mem _ hp

lemma test_of_unit_map (f : object A ⟶ unit) : lin f ∈ (object A).tests := by
  have h := f.property (LinearMap.id : Scalar A →ₗ[Scalar A] Scalar A) Submodule.mem_top
  simpa only [LinearMap.id_comp] using h

def form : tensor (object A) (object A) ⟶ unit := by
  let p := TensorProduct.lift (formLinear : Coords A →ₗ[Scalar A] Coords A →ₗ[Scalar A] Scalar A)
  refine ⟨p, ?_⟩
  intro q hq
  constructor
  · intro y
    have h : sectionL (q.comp p) y = q.comp (formLinear y) := LinearMap.ext (by
      intro x
      change q (p (x ⊗ₜ[Scalar A] y)) = q (formLinear y x)
      simp [p, formLinear_symm x y])
    rw [h]
    exact unit_map_mem _ (section_mem y) q hq
  · intro x
    have h : sectionR (q.comp p) x = q.comp (formLinear x) := LinearMap.ext (by
      intro y
      change q (p (x ⊗ₜ[Scalar A] y)) = q (formLinear x y)
      simp [p])
    rw [h]
    exact unit_map_mem _ (section_mem x) q hq

@[simp] lemma form_apply (x y : Coords A) :
    lin (form (A := A)) (x ⊗ₜ[Scalar A] y) = TrivSqZeroExt.inr (pair x y) :=
  rfl

lemma formLinear_injective : Function.Injective (formLinear (A := A)) := by
  intro x y h
  funext i
  have h' : pair x (vec (next i)) i = pair y (vec (next i)) i :=
    congrFun (TrivSqZeroExt.inr_injective (congrArg (fun f : Coords A →ₗ[Scalar A] Scalar A =>
      f (vec (next i))) h)) i
  have hs : star (x i) = star (y i) := by simpa [pair, vec, Ne.symm (next_ne i)] using h'
  simpa using congrArg star hs

def curriedLinear : (object A).M →ₗ[Scalar A] (internal (object A) unit).M :=
  lin (curry (form (A := A)))

lemma curriedLinear_apply (x y : Coords A) :
    lin (X := object A) (Y := unit) (curriedLinear (A := A) x) y = formLinear x y := by
  change lin (lin (curry (form (A := A))) x) y = _
  rw [curry_apply, form_apply]
  exact formLinear_symm _ _

lemma curriedLinear_bijective : Function.Bijective (curriedLinear (A := A)) := by
  constructor
  · intro x y h
    apply formLinear_injective
    apply LinearMap.ext
    intro z
    have hz := congrArg (fun f : (internal (object A) unit).M => lin f z) h
    exact (curriedLinear_apply x z).symm.trans (hz.trans (curriedLinear_apply y z))
  · intro f
    obtain ⟨x, hx⟩ := test_of_unit_map f
    refine ⟨x, hom_ext _ _ (fun y => ?_)⟩
    rw [curriedLinear_apply, hx]

def curriedIso : object A ≅ internal (object A) unit := by
  let e := LinearEquiv.ofBijective (curriedLinear (A := A)) curriedLinear_bijective
  apply fromLinearIso e (curry (form (A := A))).property
  intro p hp
  obtain ⟨x, rfl⟩ := hp
  have heq : (formLinear x).comp e.symm.toLinearMap =
      evalTest (Y := unit) x ⟨LinearMap.id, Submodule.mem_top⟩ := by
    apply LinearMap.ext
    intro f
    change formLinear x (e.symm f) = lin f x
    rw [formLinear_symm, ← curriedLinear_apply]
    change lin (e (e.symm f)) x = _
    rw [e.apply_symm_apply]
  rw [heq]
  exact evalTest_mem _ _

lemma form_perfect : IsIso (MonoidalClosed.curry (form (A := A))) := by
  rw [curry_eq]
  have h : curry (form (A := A)) = (curriedIso (A := A)).hom := by
    apply hom_ext
    intro x
    rfl
  rw [h]
  change IsIso ((curriedIso (A := A)).hom)
  infer_instance

end
end MO362353
namespace MO362353
noncomputable section

open Paired

variable {A : Type u} [Ring A] [StarRing A]

def mulCoords (a : A) (x : Coords A) : Coords A := fun i => a * x i

lemma mulCoords_adjoint (a : A) (x y : Coords A) :
    pair (mulCoords a x) y = pair x (mulCoords (star a) y) := by
  funext i
  simp [pair, mulCoords, star_mul, mul_assoc]

def mulMap (a : A) : (object A).M →ₗ[Scalar A] (object A).M where
  toFun := mulCoords a
  map_add' x y := funext (fun i => mul_add a (x i) (y i))
  map_smul' r x := by
    funext i
    change a * (r.fst • x i) = r.fst • (a * x i)
    exact (AddMonoidHom.mulLeft a).map_zsmul r.fst (x i)

def rep (a : A) : End (object A) :=
  ⟨mulMap a, by
    intro p hp
    obtain ⟨x, rfl⟩ := hp
    refine ⟨mulCoords (star a) x, LinearMap.ext (fun y => ?_)⟩
    change TrivSqZeroExt.inr (pair (mulCoords (star a) x) y) =
      TrivSqZeroExt.inr (pair x (mulCoords a y))
    rw [mulCoords_adjoint, star_star]⟩

lemma adjoint_symm {f g : Coords A → Coords A}
    (h : ∀ x y, pair (f x) y = pair x (g y)) :
    ∀ x y, pair (g x) y = pair x (f y) := by
  intro x y
  rw [pair_symm, ← h, pair_symm (f y)]

lemma off_diagonal {f g : Coords A → Coords A}
    (h : ∀ x y, pair (f x) y = pair x (g y)) (i : Fin 3) :
    f (vec i) (next i) = 0 ∧ f (vec i) (next (next i)) = 0 := by
  have h₁ := congrFun (h (vec i) (vec (next (next i)))) (next i)
  have h₂ := congrFun (h (vec i) (vec (next i))) (next i)
  have h₁' : star (f (vec i) (next i)) = 0 := by
    simpa [pair, vec, next_ne, next_next_ne, Ne.symm (next_ne (next i))] using h₁
  exact ⟨by simpa using congrArg star h₁',
    by simpa [pair, vec, next_ne, next_next_ne] using h₂⟩

lemma diagonal {f g : Coords A → Coords A}
    (h : ∀ x y, pair (f x) y = pair x (g y)) :
    ∃ c : Fin 3 → A, ∀ x i, f x i = c i * x i := by
  refine ⟨fun i => star (g (vec (next (next i))) (next (next i))), ?_⟩
  intro x i
  let j := next (next i)
  have hj : next j = i := next_three i
  have hn : i ≠ j := Ne.symm (next_next_ne i)
  have hz : g (vec j) i = 0 := hj ▸ (off_diagonal (adjoint_symm h) j).1
  have h' := congrFun (h x (vec j)) j
  simpa [pair, vec, hj, hn, hz] using h'

/-- The odd cycle identifies the three left-multiplication coefficients. -/
lemma regular_of_adjoint {f g : Coords A → Coords A}
    (h : ∀ x y, pair (f x) y = pair x (g y)) :
    ∃ a : A, ∀ x i, f x i = a * x i := by
  obtain ⟨c, hc⟩ := diagonal h
  obtain ⟨d, hd⟩ := diagonal (adjoint_symm h)
  have hcd (i : Fin 3) : star (c i) = d (next i) := by
    have hi := congrFun (h (vec i) (vec (next i))) i
    simpa [pair, hc, hd, vec, next_ne, Ne.symm (next_ne i)] using hi
  have hdc (i : Fin 3) : star (d i) = c (next i) := by
    have hi := congrFun (adjoint_symm h (vec i) (vec (next i))) i
    simpa [pair, hc, hd, vec, next_ne, Ne.symm (next_ne i)] using hi
  have htwo (i : Fin 3) : c (next (next i)) = c i := by
    rw [← hdc, ← hcd, star_star]
  have hstep (i : Fin 3) : c (next i) = c i := by
    calc
      c (next i) = c (next (next (next (next i)))) := by rw [next_three]
      _ = c (next (next i)) := htwo _
      _ = c i := htwo _
  refine ⟨c 0, fun x i => ?_⟩
  rw [hc]
  congr 1
  fin_cases i
  · rfl
  · exact hstep 0
  · exact (hstep 1).trans (hstep 0)

lemma rep_surjective : Function.Surjective (rep (A := A)) := by
  intro f
  have hex (y : Coords A) : ∃ z, formLinear z = (formLinear y).comp (lin f) :=
    f.property _ (section_mem y)
  let g : Coords A → Coords A := fun y => Classical.choose (hex y)
  have h (x y : Coords A) : pair (lin f x) y = pair x (g y) := by
    rw [pair_symm (lin f x) y, pair_symm x (g y)]
    apply TrivSqZeroExt.inr_injective (R := ℤ)
    have hs := Classical.choose_spec (hex y)
    exact (congrArg (fun φ : Coords A →ₗ[Scalar A] Scalar A => φ x) hs).symm
  obtain ⟨a, ha⟩ := regular_of_adjoint h
  exact ⟨a, hom_ext _ _ (fun x => funext (fun i => (ha x i).symm))⟩

lemma rep_injective : Function.Injective (rep (A := A)) := by
  intro a b h
  have h' := congrArg (fun f : End (object A) => lin f (vec 0) 0) h
  change a * vec 0 0 = b * vec 0 0 at h'
  simpa [vec] using h'

def equiv : A ≃+* End (object A) where
  toEquiv := Equiv.ofBijective rep ⟨rep_injective, rep_surjective⟩
  map_add' a b := hom_ext _ _ (fun x => funext (fun i => add_mul a b (x i)))
  map_mul' a b := hom_ext _ _ (fun x => funext (fun i => mul_assoc a b (x i)))

lemma rep_adjoint (a : A) :
    ((rep a : object A ⟶ object A) ▷ object A) ≫ form =
      (object A ◁ (rep (star a) : object A ⟶ object A)) ≫ form := by
  apply tensorHom_ext
  intro x y
  change lin (form (A := A)) (TensorProduct.map (mulMap a) LinearMap.id (x ⊗ₜ[Scalar A] y)) =
    lin (form (A := A)) (TensorProduct.map LinearMap.id (mulMap (star a)) (x ⊗ₜ[Scalar A] y))
  simp only [TensorProduct.map_tmul, LinearMap.id_apply]
  exact congrArg TrivSqZeroExt.inr (mulCoords_adjoint a x y)

end
end MO362353

theorem OMA.solution : type_of% @OMA.S_mo_362353.main := by
  intro A ring involution
  exact ⟨{ C := MO362353.Paired (MO362353.Scalar A)
           category := inferInstance
           preadditive := inferInstance
           monoidal := inferInstance
           enrichedTensor := inferInstance
           closed := inferInstance
           V := MO362353.object A
           form := MO362353.form
           perfect := MO362353.form_perfect
           equiv := MO362353.equiv
           adjoint := MO362353.rep_adjoint }⟩
