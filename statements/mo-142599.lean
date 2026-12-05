import Mathlib

/-!
# Epimorphisms between external tensor products

Source: https://mathoverflow.net/questions/142599
Question by Martin Brandenburg.
Credit: MattGaiser

Formalization notes: FP bundles a finitely presented module and its compatible
scalar restriction from the field. The module instance on each external tensor
product uses Mathlib's tensor-product-algebra module induced by its commuting
factor actions. Arrow is the ordinary linear map over R tensor S, identified
with the tensor-category morphisms by the fully faithful isomorphism stated in
the question. Surjectivity is the module epimorphism condition, since cokernels
of maps between finitely presented modules are finitely presented. Good is the
finite closure of diagonal epimorphisms under composition and right cancellation
specified in the question; all intermediate module pairs are finitely presented.
-/

open scoped TensorProduct

namespace OMA.S_mo_142599

variable (k R S : Type) [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
structure FP where
  carrier : Type
  addGroup : AddCommGroup carrier
  rMod : @Module R carrier _ addGroup.toAddCommMonoid
  kMod : @Module k carrier _ addGroup.toAddCommMonoid
  scalarTower : @IsScalarTower k R carrier _ _ _
  finitePresentation : @Module.FinitePresentation R carrier _ addGroup.toAddCommMonoid rMod
instance (M : FP k R) : AddCommGroup M.carrier := M.addGroup
instance (M : FP k R) : Module R M.carrier := M.rMod
instance (M : FP k R) : Module k M.carrier := M.kMod
instance (M : FP k R) : IsScalarTower k R M.carrier := M.scalarTower

abbrev Pair := FP k R × FP k S
abbrev TProd (X : Pair k R S) := X.1.carrier ⊗[k] X.2.carrier

def scalarMap {T : Type} [CommRing T] [Algebra k T] (M : FP k T) (r : T) : M.carrier →ₗ[k] M.carrier where
  toFun x := r • x
  map_add' x y := smul_add r x y
  map_smul' c x := by simp only [RingHom.id_apply]; exact smul_comm r c x

def leftAct (X : Pair k R S) (r : R) : TProd k R S X →ₗ[k] TProd k R S X :=
  TensorProduct.map (scalarMap k X.1 r) LinearMap.id

def rightAct (X : Pair k R S) (s : S) : TProd k R S X →ₗ[k] TProd k R S X :=
  TensorProduct.map LinearMap.id (scalarMap k X.2 s)

section ExternalModule
variable (A B : Type) [AddCommGroup A] [Module R A] [Module k A] [IsScalarTower k R A]
  [AddCommGroup B] [Module S B] [Module k B] [IsScalarTower k S B]
local instance rightMod : Module S (A ⊗[k] B) := (TensorProduct.comm k A B).toAddEquiv.module S
local instance commRS : SMulCommClass R S (A ⊗[k] B) where
  smul_comm r s x := by
    have right_tmul (s : S) (a : A) (b : B) : s • (a ⊗ₜ[k] b) = a ⊗ₜ[k] (s • b) := by
      change (TensorProduct.comm k A B).symm (s • (TensorProduct.comm k A B) (a ⊗ₜ[k] b)) = _
      simp only [TensorProduct.comm_tmul, TensorProduct.smul_tmul', TensorProduct.comm_symm_tmul]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp only [right_tmul, TensorProduct.smul_tmul']
    | add x y hx hy => simp only [smul_add, hx, hy]
local instance towerRight : IsScalarTower k S (A ⊗[k] B) where
  smul_assoc c s x := by
    have right_tmul (s : S) (a : A) (b : B) : s • (a ⊗ₜ[k] b) = a ⊗ₜ[k] (s • b) := by
      change (TensorProduct.comm k A B).symm (s • (TensorProduct.comm k A B) (a ⊗ₜ[k] b)) = _
      simp only [TensorProduct.comm_tmul, TensorProduct.smul_tmul', TensorProduct.comm_symm_tmul]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp only [right_tmul, TensorProduct.smul_tmul', smul_assoc, TensorProduct.tmul_smul]
    | add x y hx hy => simp only [smul_add, hx, hy]
def extModule : Module (R ⊗[k] S) (A ⊗[k] B) :=
  @TensorProduct.Algebra.module k R S (A ⊗[k] B) _ _ (@TensorProduct.leftModule k k _ _ A B _ _ _ _ _ _) _ _
    (@TensorProduct.leftModule k R _ _ A B _ _ _ _ _ _) (rightMod k S A B) _ _
    (@TensorProduct.isScalarTower_left k R _ _ A B _ _ _ _ _ _ k _ _ _ _ _) (towerRight k S A B) (commRS k R S A B)

end ExternalModule


instance externalPairModule (X : Pair k R S) : Module (R ⊗[k] S) (TProd k R S X) :=
  @extModule k R S _ _ _ _ _ X.1.carrier X.2.carrier X.1.addGroup X.1.rMod X.1.kMod X.1.scalarTower
    X.2.addGroup X.2.rMod X.2.kMod X.2.scalarTower

abbrev Arrow (X Y : Pair k R S) := TProd k R S X →ₗ[R ⊗[k] S] TProd k R S Y

def mkArrow {X Y : Pair k R S} (f : TProd k R S X →ₗ[k] TProd k R S Y)
    (hl : ∀ r x, f (leftAct k R S X r x) = leftAct k R S Y r (f x))
    (hr : ∀ s x, f (rightAct k R S X s x) = rightAct k R S Y s (f x)) : Arrow k R S X Y where
  toFun := f
  map_add' := map_add f
  map_smul' z x := by
    have ext_tmul_smul (X : Pair k R S) (r : R) (s : S) (z : TProd k R S X) :
        (r ⊗ₜ[k] s : R ⊗[k] S) • z = leftAct k R S X r (rightAct k R S X s z) := by
      induction z using TensorProduct.induction_on with
      | zero => simp [leftAct, rightAct]
      | tmul a b =>
          letI : Module S (X.1.carrier ⊗[k] X.2.carrier) := rightMod k S X.1.carrier X.2.carrier
          letI : Module R (X.1.carrier ⊗[k] X.2.carrier) := TensorProduct.leftModule
          change (r • (s • (a ⊗ₜ[k] b))) = _
          simp only [leftAct, rightAct, TensorProduct.map_tmul, LinearMap.id_apply, scalarMap,
            LinearMap.coe_mk, AddHom.coe_mk]
          have ht (s : S) (a : X.1.carrier) (b : X.2.carrier) : s • (a ⊗ₜ[k] b) = a ⊗ₜ[k] (s • b) := by
            change (TensorProduct.comm k X.1.carrier X.2.carrier).symm
              (s • (TensorProduct.comm k X.1.carrier X.2.carrier) (a ⊗ₜ[k] b)) = _
            simp only [TensorProduct.comm_tmul, TensorProduct.smul_tmul', TensorProduct.comm_symm_tmul]
          rw [ht, TensorProduct.smul_tmul']
      | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul r s =>
        simp only [RingHom.id_apply, ext_tmul_smul, hl, hr]
    | add z w hz hw => simp only [add_smul, map_add, RingHom.id_apply, hz, hw]

namespace Arrow
variable {k R S} {X Y Z : Pair k R S}
def diagonal (a : X.1.carrier →ₗ[R] Y.1.carrier) (b : X.2.carrier →ₗ[S] Y.2.carrier) : Arrow k R S X Y := by
  apply mkArrow k R S (TensorProduct.map (a.restrictScalars k) (b.restrictScalars k))
  · intro r x
    induction x using TensorProduct.induction_on with
    | zero => simp [leftAct]
    | tmul x y => simp [leftAct, scalarMap, map_smul]
    | add x y hx hy => simp [hx, hy]
  · intro r x
    induction x using TensorProduct.induction_on with
    | zero => simp [rightAct]
    | tmul x y => simp [rightAct, scalarMap, map_smul]
    | add x y hx hy => simp [hx, hy]
end Arrow

inductive Good : {X Y : Pair k R S} → Arrow k R S X Y → Prop
  | diagonal {X Y : Pair k R S} (a : X.1.carrier →ₗ[R] Y.1.carrier) (b : X.2.carrier →ₗ[S] Y.2.carrier)
      (h : Function.Surjective (Arrow.diagonal a b)) : Good (Arrow.diagonal a b)
  | comp {X Y Z} (f : Arrow k R S X Y) (g : Arrow k R S Y Z) :
      Good f → Good g → Good (g.comp f)
  | cancel {X Y Z} (f : Arrow k R S X Y) (g : Arrow k R S Z X) :
      Good (f.comp g) → Good f


theorem main : ∀ {X Y : Pair k R S} (f : Arrow k R S X Y), Function.Surjective f →
    @Good k R S _ _ _ _ _ X Y f := by
  sorry

end OMA.S_mo_142599
