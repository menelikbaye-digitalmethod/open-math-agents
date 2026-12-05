import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R2_H2_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Ext
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finsupp.Fintype
import Mathlib.Data.Finsupp.MonomialOrder
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Setoid.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Rank
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Logic.Function.Iterate
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Iterate
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

-- Step Erdos1160.erdos_1160.variants.sum.R1.H2.R2.H2.R1.H2: the hypothesis is the same as that of step Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1; its proof, adapted.


/-
Class-two moment research dependencies.
Reused proof text: @kamaleshanantha, open-math-agents PR2379.
This file is an attributed extraction, not a new proof of that author's lemmas.
This submission uses the upstream g from the required target import.
The modular research replay instead uses its explicit copied definition.
-/



namespace Erdos1160.CentralLifts
end Erdos1160.CentralLifts
namespace Erdos1160.SylowActions
end Erdos1160.SylowActions

/- BinaryFactor -/
section
namespace BinaryFactor
abbrev Bit := ZMod 2
lemma add_self (a : Bit) : a+a=0 := (show ∀ a : Bit,a+a=0 by decide) a
lemma bit_cases (a : Bit) : a=0 ∨ a=1 := (show ∀ a : Bit,a=0 ∨ a=1 by decide) a
variable {G : Type*} [Group G]
abbrev C₁ (G : Type*) := G → Bit
abbrev C₂ (G : Type*) := G → G → Bit
abbrev C₃ (G : Type*) := G → G → G → Bit
def d₂ (F : C₂ G) (x y z : G) : Bit := F y z + F (x*y) z + F x (y*z) + F x y
structure Cocycle (G : Type*) [Group G] where
  val : C₂ G
  norm_left : ∀ x,val 1 x=0
  norm_right : ∀ x,val x 1=0
  condition : ∀ x y z,d₂ val x y z=0
namespace Cocycle
variable (c : Cocycle G)
def prod (v w : G × Bit) : G × Bit := (v.1*w.1,v.2+w.2+c.val v.1 w.1)
lemma prod_assoc (u v w : G×Bit) : c.prod (c.prod u v) w = c.prod u (c.prod v w) := by
  apply Prod.ext (mul_assoc ..)
  change _+_+c.val (u.1*v.1) w.1 = _+_+c.val u.1 (v.1*w.1)
  have h := c.condition u.1 v.1 w.1
  dsimp [d₂] at h
  change u.2+v.2+c.val u.1 v.1+w.2+c.val (u.1*v.1) w.1 =
    u.2+(v.2+w.2+c.val v.1 w.1)+c.val u.1 (v.1*w.1)
  linear_combination h - (add_self (c.val v.1 w.1)) - (add_self (c.val u.1 (v.1*w.1)))
def base (x : G) : G×Bit := (x,0)
def unit : G×Bit := (1,0)
def bock (x y z : G) : Bit :=
  c.val x y*c.val (x*y) z + c.val y z*c.val x (y*z)
def form (u : C₂ G) (chi : C₁ G) (eps : Bit) (x y : G×Bit) : Bit :=
  u x.1 y.1 + chi x.1*y.2 + eps*(x.2*y.2+(x.2+y.2)*c.val x.1 y.1)
end Cocycle
end BinaryFactor
end

/- BinaryDescent -/
section
namespace BinaryFactor.Cocycle
open BinaryFactor
variable {G : Type*} [Group G] (c : Cocycle G)
end BinaryFactor.Cocycle
end

/- BinaryInflation -/
section
namespace BinaryFactor.Cocycle
open BinaryFactor
variable {G : Type*} [Group G] (c : Cocycle G)
def norm₂ (u : C₂ G) : Prop := (∀x,u 1 x=0) ∧ (∀x,u x 1=0)
def character (a : C₁ G) : Prop := ∀ x y,a (x*y)=a x+a y
end BinaryFactor.Cocycle
end

/- BinarySpaces -/
section
namespace BinaryFactor
open Cocycle
variable (G : Type*) [Group G]
def normalOne : Submodule Bit (C₁ G) where
  carrier := {u | u 1=0}
  zero_mem' := rfl
  add_mem' := by intro x y hx hy; change x 1+y 1=0; rw [show x 1=0 from hx,show y 1=0 from hy,add_zero]
  smul_mem' := by intro k x hx; change k*x 1=0; rw [show x 1=0 from hx,mul_zero]
def normalTwo : Submodule Bit (C₂ G) where
  carrier := {u | norm₂ u}
  zero_mem' := ⟨fun _=>rfl,fun _=>rfl⟩
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨fun i=>(congrArg₂ (·+·) (hx i) (hy i)).trans (zero_add _),fun i=>(congrArg₂ (·+·) (hx' i) (hy' i)).trans (zero_add _)⟩
  smul_mem' := by
    rintro k x ⟨hx,hx'⟩
    exact ⟨fun i=>(congrArg (k*·) (hx i)).trans (mul_zero _),fun i=>(congrArg (k*·) (hx' i)).trans (mul_zero _)⟩
def characters : Submodule Bit (C₁ G) where
  carrier := {u | character u}
  zero_mem' := fun _ _ => by change (0:Bit)=0+0;simp
  add_mem' := by
    intro a b ha hb x y
    change a (x*y)+b (x*y)=(a x+b x)+(a y+b y)
    rw [ha x y,hb x y];abel
  smul_mem' := by
    intro k a ha x y
    change k*a (x*y)=k*a x+k*a y
    rw [ha x y,mul_add]
def d₁Linear : (normalOne G) →ₗ[Bit] (normalTwo G) where
  toFun g := ⟨fun x y => g.val y+g.val (x*y)+g.val x,by
    have hz : g.val 1=0 := g.property
    exact ⟨fun y=>by simp [one_mul,hz,add_self],fun x=>by simp [mul_one,hz,add_self]⟩⟩
  map_add' u v := by apply Subtype.ext;funext x y;change (u.val y+v.val y)+(u.val (x*y)+v.val (x*y))+(u.val x+v.val x)=_;dsimp;abel
  map_smul' k u := by apply Subtype.ext;funext x y;change k*_+k*_+k*_=k*(_+_+_);ring
def d₂Linear : (normalTwo G) →ₗ[Bit] C₃ G where
  toFun := fun u => d₂ u.val
  map_add' u v := by funext x y z;dsimp [d₂];abel
  map_smul' k u := by funext x y z;dsimp [d₂];simp [mul_add]
abbrev boundaries₃ := LinearMap.range (d₂Linear G)
abbrev cycles₂ := LinearMap.ker (d₂Linear G)
variable {G} (c : Cocycle G)
end BinaryFactor
end

/- BinaryTwist -/
section
namespace BinaryFactor.Cocycle
open BinaryFactor
variable {G : Type*} [Group G] (c : Cocycle G)
def Twist (_ : Cocycle G) := G × Bit
instance : Group c.Twist where
  one := unit
  mul := c.prod
  mul_assoc := c.prod_assoc
  one_mul x := by
    obtain ⟨x,j⟩ := x
    change c.prod unit (x,j)=(x,j)
    simp [prod,unit,c.norm_left]
  mul_one x := by
    obtain ⟨x,j⟩ := x
    change c.prod (x,j) unit=(x,j)
    simp [prod,unit,c.norm_right]
  inv x := (x.1⁻¹,x.2+c.val x.1⁻¹ x.1)
  inv_mul_cancel x := by
    obtain ⟨x,j⟩ := x
    change (x⁻¹*x,j+c.val x⁻¹ x+j+c.val x⁻¹ x)=unit
    rw [inv_mul_cancel]
    apply congrArg (fun b:Bit => ((1:G),b))
    change j+c.val x⁻¹ x+j+c.val x⁻¹ x=0
    ring_nf
    simp [show (2:Bit)=0 by decide]
instance [Finite G] : Finite c.Twist := inferInstanceAs (Finite (G×Bit))
def projTwist : c.Twist →* G where
  toFun := Prod.fst
  map_one' := rfl
  map_mul' _ _ := rfl
theorem projTwist_onto : Function.Surjective c.projTwist := fun x => ⟨base x,rfl⟩
theorem projTwist_central : c.projTwist.ker ≤ Subgroup.center c.Twist := by
  rintro ⟨x,j⟩ (hx : x=1)
  subst x
  apply Subgroup.mem_center_iff.mpr
  rintro ⟨y,k⟩
  change c.prod (y,k) (1,j) = c.prod (1,j) (y,k)
  simp [prod,c.norm_left,c.norm_right,add_comm]
end BinaryFactor.Cocycle
end

/- BinaryMarks -/
section
namespace BinaryFactor.Cocycle
open BinaryFactor
variable {G : Type*} [Group G] (c : Cocycle G)
end BinaryFactor.Cocycle
end

/- BinaryGauges -/
section
namespace BinaryFactor.Cocycle
open BinaryFactor
variable {G : Type*} [Group G] (c : Cocycle G)
end BinaryFactor.Cocycle
end

/- BinaryBetti -/
section
namespace BinaryFactor
open Cocycle
variable (G : Type*) [Group G]
def boundaryLinear : normalOne G →ₗ[Bit] cycles₂ G :=
  (d₁Linear G).codRestrict _ (fun g=>by
    funext x y z
    change (g.val z+g.val (y*z)+g.val y)+(g.val z+g.val ((x*y)*z)+g.val (x*y))+
      (g.val (y*z)+g.val (x*(y*z))+g.val x)+(g.val y+g.val (x*y)+g.val x)=0
    rw [mul_assoc]
    ring_nf <;> simp [show (2:Bit)=0 by decide])
abbrev H₂ := (cycles₂ G) ⧸ LinearMap.range (boundaryLinear G)
variable {G} (c : Cocycle G)
end BinaryFactor
end

/- BilinearExtension -/
section
namespace Erdos1160Growth
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]
structure BilinearExtension (B : V →+ V →+ W) where
  base : V
  fiber : W
namespace BilinearExtension
variable {B : V →+ V →+ W}
theorem ext {x y : BilinearExtension B} (hb : x.base = y.base) (hf : x.fiber = y.fiber) : x = y := by
  cases x
  cases y
  congr
instance : Mul (BilinearExtension B) :=
  ⟨fun x y => ⟨x.base + y.base, x.fiber + y.fiber + B x.base y.base⟩⟩
instance : One (BilinearExtension B) := ⟨⟨0,0⟩⟩
instance : Inv (BilinearExtension B) :=
  ⟨fun x => ⟨-x.base, -x.fiber + B x.base x.base⟩⟩
@[simp] theorem mul_base (x y : BilinearExtension B) :
    (x*y).base = x.base + y.base := rfl
@[simp] theorem mul_fiber (x y : BilinearExtension B) :
    (x*y).fiber = x.fiber + y.fiber + B x.base y.base := rfl
@[simp] theorem inv_base (x : BilinearExtension B) : (x⁻¹).base = -x.base := rfl
@[simp] theorem inv_fiber (x : BilinearExtension B) :
    (x⁻¹).fiber = -x.fiber + B x.base x.base := rfl
@[simp] theorem one_base : (1 : BilinearExtension B).base = 0 := rfl
@[simp] theorem one_fiber : (1 : BilinearExtension B).fiber = 0 := rfl
instance : Group (BilinearExtension B) where
  mul_assoc x y z := by
    apply BilinearExtension.ext <;> simp [map_add] <;> abel
  one_mul x := by
    apply BilinearExtension.ext <;> simp
  mul_one x := by
    apply BilinearExtension.ext <;> simp
  inv_mul_cancel x := by
    apply BilinearExtension.ext <;> simp
def coordinateEquiv (B : V →+ V →+ W) : BilinearExtension B ≃ V × W where
  toFun x := (x.base, x.fiber)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
theorem card (B : V →+ V →+ W) :
    Nat.card (BilinearExtension B) = Nat.card V * Nat.card W := by
  rw [Nat.card_congr (coordinateEquiv B), Nat.card_prod]
open scoped commutatorElement
variable {V' W' : Type*} [AddCommGroup V'] [AddCommGroup W'] {C : V' →+ V' →+ W'}
end BilinearExtension
end Erdos1160Growth
end

/- SharpSlots -/
section
namespace Erdos1160Growth.SharpFamily
end Erdos1160Growth.SharpFamily
end

/- LowerTriangularUpper -/
section
namespace Erdos1160Growth.LowerTriangularUpper
open CategoryTheory
abbrev V (d : ℕ) := Fin d → ZMod 2
abbrev Slot (d : ℕ) := (Σ i : Fin d, Fin i.val) ⊕ Fin d
abbrev P (d s : ℕ) := Slot d → V s
variable {d s : ℕ}
def row : Slot d → Fin d := Sum.elim Sigma.fst id
def col : Slot d → Fin d :=
  Sum.elim (fun h => ⟨h.2.val, h.2.isLt.trans h.1.isLt⟩) id
def form (a : P d s) : V d →+ V d →+ V s where
  toFun x :=
    { toFun := fun y => ∑ l, (x (row l) * y (col l)) • a l
      map_zero' := by simp
      map_add' := by
        intro y z
        simp only [Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib] }
  map_zero' := by ext y; simp
  map_add' := by
    intro x y
    ext z
    simp [add_mul, add_smul, Finset.sum_add_distrib]
abbrev G (a : P d s) := BilinearExtension (form a)
instance (a : P d s) : Finite (G a) := Finite.of_equiv _ (BilinearExtension.coordinateEquiv _).symm
end Erdos1160Growth.LowerTriangularUpper
end

/- Normalize -/
section
namespace Erdos1160Growth.LowerTriangularUpper
variable {d s : ℕ}
lemma form_add (a b : P d s) : form (a+b) = form a + form b := by
  apply AddMonoidHom.ext
  intro x
  apply AddMonoidHom.ext
  intro y
  change (∑ l, (x (row l) * y (col l)) • (a l+b l)) =
    (∑ l, (x (row l) * y (col l)) • a l) + ∑ l, (x (row l) * y (col l)) • b l
  simp only [smul_add,Finset.sum_add_distrib]
lemma two_copies_zero (v : V s) : v+v = 0 := by
  ext i
  exact (show ∀ z : ZMod 2, z+z = 0 by decide) (v i)
def normalizedIso (A B : V d →+ V d →+ V s) :
    BilinearExtension (A + B.flip) ≃* BilinearExtension (A + B) where
  toFun x := ⟨x.base, x.fiber + B x.base x.base⟩
  invFun x := ⟨x.base, x.fiber - B x.base x.base⟩
  left_inv x := by apply BilinearExtension.ext; · rfl
                   exact add_sub_cancel_right _ _
  right_inv x := by apply BilinearExtension.ext; · rfl
                    exact sub_add_cancel _ _
  map_mul' x y := by
    apply BilinearExtension.ext
    · rfl
    · change (x.fiber + y.fiber + (A x.base y.base + B y.base x.base)) +
        B (x.base+y.base) (x.base+y.base) =
        (x.fiber+B x.base x.base) + (y.fiber+B y.base y.base) +
          (A x.base y.base + B x.base y.base)
      simp only [map_add,AddMonoidHom.add_apply]
      nth_rewrite 2 [← add_zero (B x.base y.base)]
      rw [← two_copies_zero (B y.base x.base)]
      abel
noncomputable def normalize_arrays (a b : P d s) :
    BilinearExtension (form a + (form b).flip) ≃* G (a+b) := by
  unfold G
  rw [form_add]
  exact normalizedIso (form a) (form b)
end Erdos1160Growth.LowerTriangularUpper
end

/- AllBilinear -/
section
namespace Erdos1160Growth.LowerTriangularUpper
variable {d s : ℕ}
def bit (i : Fin d) : V d := Pi.single i 1
lemma col_le_row (l : Slot d) : col l ≤ row l := by
  rcases l with ⟨i,j⟩|i
  · exact j.isLt.le
  · exact le_rfl
lemma slot_inj : Function.Injective (fun l : Slot d => (row l,col l)) := by
  rintro (⟨i,j⟩|i) (⟨k,n⟩|k) h
  · obtain rfl : i = k := congrArg Prod.fst h
    have hval : j.val = n.val := congrArg (fun p => (p.2 : Fin d).val) h
    obtain rfl : j = n := Fin.ext hval
    rfl
  · have h1 : i = k := congrArg Prod.fst h
    have h2 : j.val = k.val := congrArg (fun p => (p.2 : Fin d).val) h
    have hj := j.isLt
    subst k
    omega
  · have h1 : i = k := congrArg Prod.fst h
    have h2 : i.val = n.val := congrArg (fun p => (p.2 : Fin d).val) h
    have hn := n.isLt
    subst i
    omega
  · obtain rfl : i = k := congrArg Prod.fst h
    rfl
lemma form_at_slot (a : P d s) (l : Slot d) :
    form a (bit (row l)) (bit (col l)) = a l := by
  change (∑ k, (bit (row l) (row k) * bit (col l) (col k)) • a k) = a l
  rw [Fintype.sum_eq_single l]
  · simp [bit]
  · intro k hk
    by_cases hr : row k = row l
    · have hc : col k ≠ col l := fun hc => hk (slot_inj <| Prod.ext hr hc)
      simp [bit,Pi.single_apply,hc]
    · simp [bit,Pi.single_apply,hr]
lemma form_above (a : P d s) (i j : Fin d) (h : i < j) :
    form a (bit i) (bit j) = 0 := by
  change (∑ l, (bit i (row l) * bit j (col l)) • a l) = 0
  apply Finset.sum_eq_zero
  intro l _
  by_cases hr : row l = i
  · have hc : col l ≠ j := by
      intro hc
      have hrc := col_le_row l
      rw [hr,hc] at hrc
      exact h.not_ge hrc
    simp [bit,Pi.single_apply,hc]
  · simp [bit,Pi.single_apply,hr]
lemma addhom_eq_bits {W : Type*} [AddCommGroup W] (b c : V d →+ W)
    (h : ∀ i, b (bit i) = c (bit i)) : b = c := by
  apply AddMonoidHom.ext
  intro x
  induction x using Pi.single_induction with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single i a =>
    have hbit : ∀ b : ZMod 2, b=0 ∨ b=1 := by decide
    rcases hbit a with rfl|rfl
    · simp
    · exact h i
def lowerArray (B : V d →+ V d →+ V s) : P d s := fun l => B (bit (row l)) (bit (col l))
def upperArray (B : V d →+ V d →+ V s) : P d s := fun l =>
  if row l = col l then 0 else B (bit (col l)) (bit (row l))
lemma split_matrix (B : V d →+ V d →+ V s) :
    B = form (lowerArray B) + (form (upperArray B)).flip := by
  apply addhom_eq_bits
  intro i
  apply addhom_eq_bits
  intro j
  change B (bit i) (bit j) = form (lowerArray B) (bit i) (bit j) +
    form (upperArray B) (bit j) (bit i)
  rcases lt_trichotomy i j with hij | rfl | hji
  · let l : Slot d := .inl ⟨j,⟨i.val,hij⟩⟩
    rw [form_above _ _ _ hij,zero_add]
    change _ = form (upperArray B) (bit (row l)) (bit (col l))
    rw [form_at_slot]
    simp [upperArray,l,row,col,ne_of_gt hij]
  · let l : Slot d := .inr i
    change _ = form (lowerArray B) (bit (row l)) (bit (col l)) +
      form (upperArray B) (bit (row l)) (bit (col l))
    rw [form_at_slot,form_at_slot]
    simp [l,row,col,lowerArray,upperArray]
  · let l : Slot d := .inl ⟨i,⟨j.val,hji⟩⟩
    rw [form_above _ _ _ hji,add_zero]
    change _ = form (lowerArray B) (bit (row l)) (bit (col l))
    rw [form_at_slot]
    rfl
noncomputable def allBilinear_normal (B : V d →+ V d →+ V s) :
    BilinearExtension B ≃* G (lowerArray B + upperArray B) := by
  let castLaw {b c : V d →+ V d →+ V s} (h : b = c) : BilinearExtension b ≃* BilinearExtension c := h ▸ MulEquiv.refl _
  apply (castLaw (split_matrix B)).trans
  exact normalize_arrays _ _
end Erdos1160Growth.LowerTriangularUpper
end

/- ExtensionBasics -/
section
namespace Erdos1160Growth.LowerTriangularUpper
open scoped commutatorElement
structure CentralData (E : Type*) [Group E] (d s : ℕ) where
  incl : Multiplicative (V s) →* E
  proj : E →* Multiplicative (V d)
  incl_inj : Function.Injective incl
  proj_onto : Function.Surjective proj
  exact_ker : proj.ker = incl.range
  central : ∀ v : Multiplicative (V s), ∀ x : E, Commute (incl v) x
namespace CentralData
variable {E : Type*} [Group E] {d s : ℕ} (S : CentralData E d s)
def liftK (w : V s) : E := S.incl (Multiplicative.ofAdd w)
def base (x : E) : V d := (S.proj x).toAdd
@[simp] lemma liftK_zero : S.liftK 0 = 1 := S.incl.map_one
@[simp] lemma liftK_add (a b : V s) : S.liftK (a+b) = S.liftK a * S.liftK b := S.incl.map_mul ..
@[simp] lemma base_one : S.base 1 = 0 := congrArg Multiplicative.toAdd S.proj.map_one
@[simp] lemma base_mul (x y : E) : S.base (x*y) = S.base x + S.base y :=
  congrArg Multiplicative.toAdd (S.proj.map_mul ..)
lemma liftK_comm (v : V s) (x : E) : Commute (S.liftK v) x := S.central _ _
lemma liftK_inj : Function.Injective S.liftK := fun _ _ h => congrArg Multiplicative.toAdd (S.incl_inj h)
lemma liftK_mem (v : V s) : S.base (S.liftK v) = 0 := by
  change S.liftK v ∈ S.proj.ker
  rw [S.exact_ker]
  exact ⟨_,rfl⟩
lemma exists_lift {x : E} (hx : S.base x = 0) : ∃ w : V s, S.liftK w = x := by
  change x ∈ S.proj.ker at hx
  rw [S.exact_ker] at hx
  exact hx
lemma base_onto : Function.Surjective S.base := fun w => S.proj_onto (Multiplicative.ofAdd w)
lemma exists_square (x : E) : ∃ w, S.liftK w = x*x := by
  apply S.exists_lift
  rw [base_mul,two_copies_zero]
end CentralData
end Erdos1160Growth.LowerTriangularUpper
end

/- ElementaryCoords -/
section
namespace Erdos1160Growth.LowerTriangularUpper
lemma exist_elementary_coords {G : Type*} [Group G] [Finite G] {d : ℕ}
    (h : ∀ x : G, x*x=1) (hcard : Nat.card G = 2^d) :
    Nonempty (G ≃* Multiplicative (V d)) := by
  classical
  have hinv (x : G) : x⁻¹=x := inv_eq_of_mul_eq_one_left (h x)
  let _ : CommGroup G := { ‹Group G› with
    mul_comm := fun x y => by
      calc x*y = (x*y)⁻¹ := (hinv _).symm
           _ = y*x := by rw [mul_inv_rev,hinv,hinv] }
  let _ : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule (fun x => by
    rw [two_nsmul]
    exact h x.toMul)
  let _ : Fintype (Additive G) := Fintype.ofFinite _
  have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := Additive G)
  rw [← Nat.card_eq_fintype_card, ZMod.card] at hc
  change Nat.card G = 2^Module.finrank (ZMod 2) (Additive G) at hc
  rw [hcard] at hc
  have hd : Module.finrank (ZMod 2) (Additive G) = d :=
    Nat.pow_right_injective (by decide : 2 ≤ 2) hc.symm
  let e := (Module.finBasisOfFinrankEq (ZMod 2) (Additive G) hd).equivFun
  exact ⟨e.toAddEquiv.toMultiplicativeRight⟩
noncomputable def dataOfSubgroup {G : Type*} [Group G] (H : Subgroup G) [H.Normal] {d s : ℕ}
    (hc : H ≤ Subgroup.center G) (h : H ≃* Multiplicative (V s))
    (q : G ⧸ H ≃* Multiplicative (V d)) : CentralData G d s where
  incl := H.subtype.comp h.symm.toMonoidHom
  proj := q.toMonoidHom.comp (QuotientGroup.mk' H)
  incl_inj := Subtype.val_injective.comp h.symm.injective
  proj_onto := q.surjective.comp (QuotientGroup.mk'_surjective H)
  exact_ker := by
    ext x
    constructor
    · intro hx
      change q ((QuotientGroup.mk' H) x) = 1 at hx
      have hh : x ∈ H := (QuotientGroup.eq_one_iff x).mp (q.injective (hx.trans q.map_one.symm))
      exact ⟨h ⟨x,hh⟩,by simp⟩
    · rintro ⟨w,rfl⟩
      change q ((QuotientGroup.mk' H) ((h.symm w : H) : G)) = 1
      simp
  central v x := by
    have hcomm := Subgroup.mem_center_iff.mp (hc (h.symm v).property) x
    exact hcomm.symm
end Erdos1160Growth.LowerTriangularUpper
end

/- SectionEquiv -/
section
namespace Erdos1160Growth.LowerTriangularUpper.CentralData
open CategoryTheory
variable {E : Type*} [Group E] {d s : ℕ}
variable (S : CentralData E d s) (σ : V d → E) (B : V d →+ V d →+ V s)
variable (hπ : ∀ x, S.base (σ x) = x)
variable (hmul : ∀ x y, σ x * σ y = S.liftK (B x y) * σ (x+y))
include hmul in
theorem section_zero : σ 0 = 1 := by
  have he := hmul 0 0
  simp only [map_zero,S.liftK_zero,one_mul,zero_add] at he
  exact mul_right_cancel (b := σ 0) (he.trans (one_mul _).symm)
include hπ in
theorem section_decomp (z : E) : ∃ w, S.liftK w * σ (S.base z) = z := by
  have hb : S.base (z * (σ (S.base z))⁻¹) = 0 := by
    change (S.proj (z * (σ (S.base z))⁻¹)).toAdd = 0
    rw [map_mul, map_inv]
    change S.base z + -S.base (σ (S.base z)) = 0
    rw [hπ,add_neg_cancel]
  obtain ⟨w,hw⟩ := S.exists_lift hb
  exact ⟨w, by rw [hw, mul_assoc, inv_mul_cancel, mul_one]⟩
def sectionHom : BilinearExtension B →* E where
  toFun z := S.liftK z.fiber * σ z.base
  map_one' := by simp [section_zero S σ B hmul]
  map_mul' x y := by
    change S.liftK (x.fiber+y.fiber+B x.base y.base)*σ (x.base+y.base) = _
    rw [S.liftK_add, S.liftK_add, mul_assoc, mul_assoc, ← hmul]
    rw [mul_assoc, (S.liftK_comm y.fiber (σ x.base)).symm.left_comm]
noncomputable def sectionEquiv : BilinearExtension B ≃* E := by
  apply MulEquiv.ofBijective (sectionHom S σ B hmul)
  constructor
  · rintro ⟨u,w⟩ ⟨v,t⟩ h
    change S.liftK w * σ u = S.liftK t * σ v at h
    have hb := congrArg S.base h
    simp only [S.base_mul, S.liftK_mem, zero_add, hπ] at hb
    subst v
    obtain rfl := S.liftK_inj (mul_right_cancel h)
    rfl
  · intro z
    obtain ⟨w,hw⟩ := S.section_decomp σ hπ z
    exact ⟨⟨S.base z,w⟩,hw⟩
end Erdos1160Growth.LowerTriangularUpper.CentralData
end

/- CommCode -/
section
namespace Erdos1160Growth.LowerTriangularUpper.CentralData
open scoped commutatorElement
theorem exists_commCode {E : Type*} [Group E] {d s : ℕ} (S : CentralData E d s) (g : E) :
    ∃ h : E →* Multiplicative (V s), (∀ x, g * x = S.liftK (h x).toAdd * x * g) ∧
      (∀ w, h (S.liftK w) = 1) := by
  classical
  have hc (x : E) : ⁅g, x⁆ ∈ S.incl.range := by
    rw [← S.exact_ker]
    change S.proj ⁅g, x⁆ = 1
    simpa only [map_commutatorElement] using
      (commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm (S.proj g) (S.proj x)))
  choose c he using hc
  have central (x y : E) : Commute ⁅g, x⁆ y := he x ▸ S.central (c x) y
  let h : E →* Multiplicative (V s) := {
    toFun := c
    map_one' := S.incl_inj (by rw [he, commutatorElement_one_right, S.incl.map_one])
    map_mul' := fun x y => S.incl_inj (by
      rw [he, S.incl.map_mul, he, he, commutatorElement_mul_right_eq_mul_conj]
      rw [mul_assoc ⁅g, x⁆ x, (central y x).symm.eq, ← mul_assoc, mul_inv_cancel_right]) }
  refine ⟨h, ?_, ?_⟩
  · intro x
    change g * x = S.incl (c x) * x * g
    rw [he, commutatorElement_def]
    group
  · intro w
    apply S.incl_inj
    change S.incl (c (S.liftK w)) = S.incl 1
    rw [he, S.incl.map_one]
    exact (S.liftK_comm w g).symm.commutator_eq
end Erdos1160Growth.LowerTriangularUpper.CentralData
end

/- Collect -/
section
namespace Erdos1160Growth.LowerTriangularUpper.CentralData
variable {E : Type*} [Group E] {d s : ℕ} (S : CentralData E d s)
structure Collected where
  sec : V d → E
  bil : V d →+ V d →+ V s
  sec_zero : sec 0 = 1
  sec_mul : ∀ x y, sec x * sec y = S.liftK (bil x y) * sec (x+y)
private lemma two_bits (b : ZMod 2) : b = 0 ∨ b = 1 :=
  (show ∀ b : ZMod 2, b=0 ∨ b=1 by decide) b
def useBit (g : E) (b : ZMod 2) : E := if b=1 then g else 1
lemma bit_product (g : E) (z : V s) (hz : S.liftK z = g*g) (a b : ZMod 2) :
    useBit g a * useBit g b = S.liftK ((a*b) • z) * useBit g (a+b) := by
  rcases two_bits a with rfl|rfl <;> rcases two_bits b with rfl|rfl <;>
    simp [useBit,show (1+1 : ZMod 2) = 0 by decide,hz]
lemma bit_cross (g y : E) (v : V s) (h : g*y = S.liftK v * y * g) (u : ZMod 2) :
    useBit g u * y = S.liftK (u • v) * y * useBit g u := by
  rcases two_bits u with rfl|rfl <;> simp [useBit,h]
lemma product_collect (x b y b' X B : E) (a c z : V s)
    (hbase : x*y = S.liftK a * X)
    (hcross : b*y = S.liftK c * y * b)
    (hbit : b*b' = S.liftK z * B) :
    (x*b)*(y*b') = S.liftK (a+c+z) * (X*B) := by
  calc
    _ = x*(b*y)*b' := by group
    _ = (x*S.liftK c)*(y*(b*b')) := by rw [hcross]; group
    _ = S.liftK c*((x*y)*(b*b')) := by rw [←(S.liftK_comm c x).eq]; group
    _ = S.liftK c*((S.liftK a*X)*(S.liftK z*B)) := by rw [hbase,hbit]
    _ = S.liftK c*(S.liftK a*(X*S.liftK z)*B) := by group
    _ = S.liftK (c+a+z)*(X*B) := by rw [←(S.liftK_comm z X).eq]; simp [mul_assoc]
    _ = _ := by rw [add_comm c a]
def crossBilinear (i : Fin d) (L : V d →+ V s) (z : V s) : V d →+ V d →+ V s where
  toFun x :=
    { toFun := fun y => x i • L y + (x i * y i) • z
      map_zero' := by simp
      map_add' := by intro a b; simp [map_add,smul_add,mul_add,add_smul]; abel }
  map_zero' := by apply AddMonoidHom.ext; intro x; simp
  map_add' := by
    intro x y
    apply AddMonoidHom.ext
    intro v
    simp [add_mul, add_smul]
    abel
noncomputable def codeLinear (C : Collected S) (h : E →* Multiplicative (V s))
    (hc : ∀ w, h (S.liftK w) = 1) : V d →+ V s where
  toFun x := (h (C.sec x)).toAdd
  map_zero' := by rw [C.sec_zero,map_one]; rfl
  map_add' x y := by
    have hm := congrArg h (C.sec_mul x y)
    rw [map_mul, map_mul, hc, one_mul] at hm
    exact congrArg Multiplicative.toAdd hm.symm
noncomputable def adjoin (C : Collected S) (g : E) (i : Fin d) : Collected S := by
  let z := Classical.choose (S.exists_square g)
  have hz : S.liftK z = g*g := Classical.choose_spec (S.exists_square g)
  let h := Classical.choose (S.exists_commCode g)
  have hh := Classical.choose_spec (S.exists_commCode g)
  let L := S.codeLinear C h hh.2
  exact
    { sec := fun x => C.sec x * useBit g (x i)
      bil := C.bil + crossBilinear i L z
      sec_zero := by simp [C.sec_zero,useBit]
      sec_mul := by
        intro x y
        exact S.product_collect _ _ _ _ _ _ (C.bil x y) (x i • L y) ((x i*y i) • z)
          (C.sec_mul x y) (S.bit_cross g (C.sec y) (L y) (hh.1 _) (x i))
          (S.bit_product g z hz (x i) (y i)) |>.trans (by
            congr 2
            exact add_assoc _ _ _) }
end Erdos1160Growth.LowerTriangularUpper.CentralData
end

/- SectionCoverage -/
section
namespace Erdos1160Growth.LowerTriangularUpper.CentralData
variable {E : Type*} [Group E] {d s : ℕ} (S : CentralData E d s)
def emptyCollected : Collected S where
  sec _ := 1
  bil := 0
  sec_zero := rfl
  sec_mul x y := by change 1*1 = S.liftK 0 * 1; simp
lemma base_useBit (g : E) (i : Fin d) (hg : S.base g = bit i) (b : ZMod 2) :
    S.base (useBit g b) = Pi.single i b := by
  rcases (show ∀ z : ZMod 2, z=0 ∨ z=1 by decide) b with rfl|rfl <;>
    simp [useBit,bit,hg]
theorem collected_on (I : Finset (Fin d)) :
    ∃ C : Collected S, ∀ x, S.base (C.sec x) = ∑ i ∈ I, Pi.single i (x i) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨S.emptyCollected, fun x => by simp [emptyCollected]⟩
  | insert i I hi ih =>
    obtain ⟨C,hC⟩ := ih
    obtain ⟨g,hg⟩ := S.base_onto (bit i)
    refine ⟨S.adjoin C g i, ?_⟩
    intro x
    change S.base (C.sec x * useBit g (x i)) = _
    rw [S.base_mul, hC, S.base_useBit g i hg, Finset.sum_insert hi, add_comm]
theorem exists_bilinear_section :
    ∃ (σ : V d → E) (B : V d →+ V d →+ V s),
      (∀ x, S.base (σ x) = x) ∧ (∀ x y, σ x * σ y = S.liftK (B x y) * σ (x+y)) := by
  obtain ⟨C,hC⟩ := S.collected_on Finset.univ
  refine ⟨C.sec,C.bil,?_,C.sec_mul⟩
  intro x
  exact (hC x).trans (Finset.univ_sum_single x)
end Erdos1160Growth.LowerTriangularUpper.CentralData
end

/- SquareCoreCount -/
section
namespace Erdos1160Growth.LowerTriangularUpper
open CategoryTheory
def squareCore (E : Type*) [Group E] : Subgroup E :=
  Subgroup.closure (Set.range fun x : E => x*x)
end Erdos1160Growth.LowerTriangularUpper
end

/- FrattiniContainment -/
section
namespace Erdos1160Growth.LowerTriangularUpper
private lemma frattini_f2 : frattini (Multiplicative (ZMod 2)) = ⊥ := by
  let _ : Fact (Nat.card (Multiplicative (ZMod 2))).Prime := ⟨by
    change (Nat.card (ZMod 2)).Prime
    rw [Nat.card_zmod]
    decide⟩
  apply le_antisymm _ bot_le
  apply frattini_le_coatom
  refine ⟨bot_ne_top, ?_⟩
  intro H h
  exact H.eq_bot_or_eq_top_of_prime_card.resolve_left (ne_of_gt h)
instance squareCore_normal {E : Type*} [Group E] : (squareCore E).Normal := by
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  apply Subgroup.le_normalizer_closure_iff.mpr
  rintro h _ _ ⟨g,rfl⟩
  apply Subgroup.subset_closure
  exact ⟨h*g*h⁻¹, by group⟩
theorem frattini_le_squareCore {E : Type*} [Group E] [Finite E] : frattini E ≤ squareCore E := by
  let K := squareCore E
  let π := QuotientGroup.mk' K
  have hq (x : E ⧸ K) : x*x=1 := by
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective K x
    rw [← map_mul]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure ⟨y,rfl⟩)
  have htwo : IsPGroup 2 (E ⧸ K) := fun x => ⟨1, by rw [pow_one,pow_two]; exact hq x⟩
  obtain ⟨n,hn⟩ := htwo.exists_card_eq
  obtain ⟨e⟩ := exist_elementary_coords hq hn
  intro x hx
  apply (QuotientGroup.eq_one_iff x).mp
  apply e.injective
  rw [map_one]
  have heval (i : Fin n) :
      ((e (π x)).toAdd i) = 0 := by
    let f : Multiplicative (V n) →* Multiplicative (ZMod 2) :=
      { toFun := fun v => Multiplicative.ofAdd (v.toAdd i)
        map_mul' := fun _ _ => rfl
        map_one' := rfl }
    have onto_f : Function.Surjective f := fun v => ⟨Multiplicative.ofAdd (fun _ => v.toAdd),rfl⟩
    let ψ := f.comp (e.toMonoidHom.comp π)
    have hφ : Function.Surjective ψ := onto_f.comp (e.surjective.comp (QuotientGroup.mk'_surjective K))
    have hmem := (frattini_le_comap_frattini_of_surjective hφ) hx
    change ψ x ∈ frattini (Multiplicative (ZMod 2)) at hmem
    rw [frattini_f2] at hmem
    exact congrArg Multiplicative.toAdd (Subgroup.mem_bot.mp hmem)
  exact congrArg Multiplicative.ofAdd (funext heval)
end Erdos1160Growth.LowerTriangularUpper
end

/- FrattiniSquare -/
section
namespace Erdos1160Growth.LowerTriangularUpper
theorem coatom_index_prime_pow {G : Type*} [Group G] [Finite G] {p m : ℕ} [Fact p.Prime]
    (hc : Nat.card G = p^m) (H : Subgroup G) (hH : IsCoatom H) : H.index = p := by
  let hp := (Fact.out : p.Prime)
  have hg : IsPGroup p G := IsPGroup.of_card hc
  obtain ⟨h,hh⟩ := (hg.to_subgroup H).exists_card_eq
  have hlt : h < m := by
    have ht : Nat.card H < Nat.card G := lt_of_le_of_ne (H.card_le_card_group) (fun he => hH.1 (H.eq_top_of_card_eq he))
    rw [hh,hc] at ht
    exact lt_of_not_ge (fun hi => ht.not_ge (Nat.pow_le_pow_right hp.pos hi))
  obtain ⟨J,hJ,hle⟩ := Sylow.exists_subgroup_card_pow_succ (G := G)
    (hc ▸ pow_dvd_pow p (show h+1 ≤ m by omega)) hh
  have hne : H ≠ J := by
    intro he
    rw [← he,hh] at hJ
    exact (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self h)).ne hJ
  have htop := hH.2 J (lt_of_le_of_ne hle hne)
  have heq := H.index_mul_card
  rw [htop,Subgroup.card_top] at hJ
  rw [hJ,hh,pow_succ,Nat.mul_comm (p^h) p] at heq
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos) heq
theorem squares_le_frattini {G : Type*} [Group G] [Finite G] {m : ℕ}
    (hc : Nat.card G = 2^m) :
    Subgroup.closure (Set.range (fun z : G => z*z)) ≤ frattini G := by
  simp only [frattini,Order.radical,le_iInf_iff]
  intro H hH
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨z,rfl⟩
  exact H.mul_self_mem_of_index_two (coatom_index_prime_pow hc H hH) z
end Erdos1160Growth.LowerTriangularUpper
end

/- FrattiniCount -/
section
namespace Erdos1160Growth.LowerTriangularUpper
open CategoryTheory
theorem frattini_eq_squareCore {G : Type*} [Group G] [Finite G] {m : ℕ}
    (h : Nat.card G = 2^m) : frattini G = squareCore G :=
  le_antisymm frattini_le_squareCore (squares_le_frattini h)
end Erdos1160Growth.LowerTriangularUpper
end

/- BinaryRecurrence -/
section
namespace BinaryFactor
open Cocycle
variable {G : Type*} [Group G] (c : Cocycle G)
end BinaryFactor
end

/- InflationMap -/
section
namespace BinaryFactor
open Cocycle
variable {G H J : Type*} [Group G] [Group H] [Group J]
end BinaryFactor
end

/- CochainAlternation -/
section
namespace BinaryFactor
open Cocycle
variable {A : Type*} [CommGroup A]
def cupRaw {X : Type*} (chi : C₁ X) (u : C₂ X) (x y z : X) : Bit := chi x*u y z
variable {Y : Type*} [Group Y]
end BinaryFactor
end

/- TwistRealization -/
section
namespace BinaryFactor
variable {E G : Type*} [Group E] [Group G]
end BinaryFactor
end

/- GenuineInflation -/
section
namespace BinaryFactor
open Cocycle
variable {E G H : Type*} [Group E] [Group G] [Group H]
end BinaryFactor
end

/- CupFunctor -/
section
namespace BinaryFactor
open Cocycle
variable {E G : Type*} [Group E] [Group G]
def cupCycle (a : characters G) : cycles₂ G →ₗ[Bit] C₃ G where
  toFun u := cupRaw a.val u.val.val
  map_add' u v := by funext x y z;change a.val x*(u.val.val y z+v.val.val y z)=_;rw [mul_add];rfl
  map_smul' k u := by funext x y z;change a.val x*(k*u.val.val y z)=k*(a.val x*u.val.val y z);ring
def cupClass (a : characters G) : H₂ G →ₗ[Bit] (C₃ G ⧸ boundaries₃ G) :=
  (LinearMap.range (boundaryLinear G)).mapQ (boundaries₃ G) (cupCycle a) (by
    rintro _ ⟨t,rfl⟩
    have ha : a.val 1=0 := by simpa using a.property 1 1
    have ht : t.val 1=0 := t.property
    let u (x y : G) : Bit := a.val x*t.val y
    refine ⟨⟨u,⟨fun x=>by simp [u,ha],fun x=>by simp [u,ht]⟩⟩,?_⟩
    funext x y z
    change d₂ u x y z=a.val x*(t.val z+t.val (y*z)+t.val y)
    dsimp [d₂,u]
    rw [a.property]
    ring_nf <;> simp [show (2:Bit)=0 by decide])
end BinaryFactor
end

/- BinaryNonsplit -/
section
namespace BinaryFactor
open Cocycle
variable {G : Type*} [Group G] (c : Cocycle G)
def bockClass : C₃ G ⧸ boundaries₃ G := (boundaries₃ G).mkQ c.bock
end BinaryFactor
end

/- GaugeClasses -/
section
namespace BinaryFactor
open Cocycle
variable {G : Type*} [Group G]
def ofCycle (z : cycles₂ G) : Cocycle G :=
  ⟨z.val.val,z.val.property.1,z.val.property.2,
    fun x y w => congrFun (congrFun (congrFun z.property x) y) w⟩
end BinaryFactor
end

/- BockFunctor -/
section
namespace BinaryFactor
open Cocycle
variable {G E : Type*} [Group G] [Group E]
private theorem add_identity :
    ∀ a b c d A B C D : Bit, a+b+c+d=0 → A+B+C+D=0 →
    a*A+b*B+c*C+d*D =
      (d+D)*(b+B)+(a+A)*(c+C)-(d*b+a*c + (D*B+A*C)) := by decide
private def gaugeBit (u v w : Bit) := w+u*v+u*w+v*w
private theorem gauge_identity :
    ∀ x y z xy yz xyz : Bit,
      gaugeBit y z yz + gaugeBit xy z xyz + gaugeBit x yz xyz + gaugeBit x y xy =
      (y+xy+x)*(z+xyz+xy)+(z+yz+y)*(yz+xyz+x) := by decide
private theorem scalar_zero (u : Bit) : gaugeBit 0 u u=0 ∧ gaugeBit u 0 u=0 :=
  (show ∀u : Bit,gaugeBit 0 u u=0 ∧ gaugeBit u 0 u=0 by decide) u
private def bockCycles (G : Type*) [Group G] : cycles₂ G →ₗ[Bit] (C₃ G ⧸ boundaries₃ G) where
  toFun u := bockClass (ofCycle u)
  map_add' u v := by
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
    rw [←Submodule.Quotient.mk_add]
    apply (Submodule.Quotient.eq _).mpr
    let F (x y : G) := u.val.val x y * v.val.val x y
    refine ⟨⟨F,⟨fun y => by simp [F,u.val.property.1],fun x => by simp [F,u.val.property.2]⟩⟩,?_⟩
    funext x y z
    have hu := (ofCycle u).condition x y z
    have hv := (ofCycle v).condition x y z
    exact add_identity _ _ _ _ _ _ _ _ hu hv
  map_smul' k u := by
    change bockClass (ofCycle (k • u)) = k • bockClass (ofCycle u)
    rcases bit_cases k with rfl|rfl
    · rw [zero_smul,zero_smul]
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact ⟨0,by funext x y z; change (0:Bit)=0*0+0*0;simp⟩
    · rw [one_smul,one_smul]
def bockH (G : Type*) [Group G] : H₂ G →ₗ[Bit] (C₃ G ⧸ boundaries₃ G) :=
  (LinearMap.range (boundaryLinear G)).liftQ (bockCycles G) (by
    rintro _ ⟨t,rfl⟩
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    let F (x y : G) := gaugeBit (t.val x) (t.val y) (t.val (x*y))
    have h0 : t.val 1=0 := t.property
    refine ⟨⟨F,⟨fun y => by simpa only [F,h0,one_mul] using (scalar_zero (t.val y)).1,
      fun x=>by simpa only [F,h0,mul_one] using (scalar_zero (t.val x)).2⟩⟩,?_⟩
    funext x y z
    change gaugeBit _ _ _ + gaugeBit _ _ (t.val ((x*y)*z)) +
      gaugeBit _ _ _ +gaugeBit _ _ _ =
      (t.val y+t.val (x*y)+t.val x)*(t.val z+t.val ((x*y)*z)+t.val (x*y))+
      (t.val z+t.val (y*z)+t.val y)*(t.val (y*z)+t.val (x*(y*z))+t.val x)
    rw [mul_assoc]
    exact gauge_identity ..)
end BinaryFactor
end

/- ElementaryParameters -/
section
namespace BinaryFactor.Elementary
open Erdos1160Growth.LowerTriangularUpper
open BinaryFactor
abbrev Vectors (d : ℕ) := Multiplicative (Fin d → Bit)
abbrev Coeffs (d : ℕ) := Slot d → Bit
def expand {d : ℕ} (u : Coeffs d) : P d 1 := fun l _ => u l
def bilCycle {d : ℕ} (B : V d →+ V d →+ V 1) : cycles₂ (Vectors d) :=
  ⟨⟨fun x y => B x.toAdd y.toAdd 0,
    fun y => by change B 0 y.toAdd 0=0; simp,
    fun x => by change B x.toAdd 0 0=0; simp⟩,by
    funext x y z
    change B y.toAdd z.toAdd 0+B (x.toAdd+y.toAdd) z.toAdd 0+
      B x.toAdd (y.toAdd+z.toAdd) 0+B x.toAdd y.toAdd 0=0
    simp only [map_add,AddMonoidHom.add_apply,Pi.add_apply]
    ring_nf <;> simp [show (2:Bit)=0 by decide]⟩
def coeffCycles (d : ℕ) : Coeffs d →ₗ[Bit] cycles₂ (Vectors d) where
  toFun u := bilCycle (form (expand u))
  map_add' u v := by
    apply Subtype.ext;apply Subtype.ext;funext x y
    change form (expand u+expand v) x.toAdd y.toAdd 0=_
    rw [form_add];rfl
  map_smul' a u := by
    rcases bit_cases a with rfl|rfl
    · simp only [zero_smul,map_zero]
      apply Subtype.ext; apply Subtype.ext; funext x y
      change form (0: P d 1) x.toAdd y.toAdd 0=0
      simp [form]
    · simp
def coeffMap (d : ℕ) : Coeffs d →ₗ[Bit] H₂ (Vectors d) :=
  (LinearMap.range (boundaryLinear (Vectors d))).mkQ.comp (coeffCycles d)
theorem coeffMap_inj (d : ℕ) : Function.Injective (coeffMap d) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_bot_iff.mp
  intro u hu
  obtain ⟨g,hg⟩ := (Submodule.Quotient.mk_eq_zero _).mp (show coeffMap d u=0 from hu)
  let C (x y : V d) : Bit := form (expand u) x y 0
  have eq (x y : V d) : g.val (.ofAdd y) + g.val (.ofAdd (x+y)) + g.val (.ofAdd x)=C x y :=
    congrArg (fun z : cycles₂ (Vectors d) => z.val.val (.ofAdd x) (.ofAdd y)) hg
  have sym (x y : V d) : C x y=C y x := by
    rw [←eq,←eq y x,add_comm y x]
    abel
  have diag (x : V d) : C x x=0 := by
    rw [←eq,two_copies_zero]
    rw [show g.val (.ofAdd 0)=0 from g.property,add_zero,add_self]
  change u=0
  funext l
  rcases l with p | i
  · let k := (Sum.inl p : Slot d)
    have hlt : col k < row k := p.2.isLt
    calc
      u (.inl p) = C (bit (row k)) (bit (col k)) := (congrFun (form_at_slot (expand u) k) 0).symm
      _ = C (bit (col k)) (bit (row k)) := sym _ _
      _ = 0 := congrFun (form_above (expand u) _ _ hlt) 0
  · exact (congrFun (form_at_slot (expand u) (.inr i)) 0).symm.trans (diag (bit i))
end BinaryFactor.Elementary
end

/- ElementaryH2 -/
section
namespace BinaryFactor.Elementary
open Erdos1160Growth.LowerTriangularUpper
open BinaryFactor Cocycle
private def kernelMap {d : ℕ} (c : Cocycle (Vectors d)) : Multiplicative (V 1) →* c.Twist where
  toFun w := (1,w.toAdd 0)
  map_one' := rfl
  map_mul' u v := by
    change ((1 : Vectors d),u.toAdd 0+v.toAdd 0) = c.prod (1,u.toAdd 0) (1,v.toAdd 0)
    simp [prod,c.norm_left]
private def data {d : ℕ} (c : Cocycle (Vectors d)) : CentralData c.Twist d 1 where
  incl := kernelMap c
  proj := c.projTwist
  incl_inj := by
    intro w z h
    have eq : w.toAdd 0=z.toAdd 0 := congrArg Prod.snd h
    apply Multiplicative.toAdd.injective; funext j
    exact (Subsingleton.elim j (0:Fin 1)) ▸ eq
  proj_onto := c.projTwist_onto
  exact_ker := by
    ext z
    constructor
    · intro h
      refine ⟨.ofAdd (fun _=>z.2),?_⟩
      exact Prod.ext (show 1=z.1 from h.symm) rfl
    · rintro ⟨w,rfl⟩; rfl
  central w x := (Subgroup.mem_center_iff.mp (c.projTwist_central (show kernelMap c w ∈ c.projTwist.ker from rfl)) x).symm
private theorem factor_equation {d : ℕ} (c : Cocycle (Vectors d)) :
    ∃ (B : V d →+ V d →+ V 1) (u : C₁ (Vectors d)), u 1=0 ∧
      ∀ x y : Vectors d, u x + u y + c.val x y = B x.toAdd y.toAdd 0 + u (x*y) := by
  obtain ⟨σ,B,hπ,hm⟩ := (data c).exists_bilinear_section
  refine ⟨B,fun x => (σ x.toAdd).2,congrArg Prod.snd (CentralData.section_zero (data c) σ B hm),?_⟩
  intro x y
  have h := congrArg Prod.snd (hm x.toAdd y.toAdd)
  have hx (a : Vectors d) : (σ a.toAdd).1=a := congrArg Multiplicative.ofAdd (hπ a.toAdd)
  change (σ x.toAdd).2+(σ y.toAdd).2+c.val (σ x.toAdd).1 (σ y.toAdd).1 =
    B x.toAdd y.toAdd 0+(σ (x.toAdd+y.toAdd)).2+c.val 1 (σ (x.toAdd+y.toAdd)).1 at h
  rw [hx,hx,c.norm_left,add_zero] at h
  exact h
theorem coeffMap_surj (d : ℕ) : Function.Surjective (coeffMap d) := by
  intro z
  obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range (boundaryLinear (Vectors d))) z
  let c := ofCycle b
  obtain ⟨B,u,hu,he⟩ := factor_equation c
  let U := form (upperArray B)
  let T := lowerArray B+upperArray B
  let t : Coeffs d := fun l => T l 0
  have het : expand t=T := by
    funext l i
    exact congrArg (T l) (Subsingleton.elim (0:Fin 1) i)
  refine ⟨t,(Submodule.Quotient.eq _).mpr ?_⟩
  let f : normalOne (Vectors d) := ⟨fun x => u x+U x.toAdd x.toAdd 0,by
    change u 1+U 0 0 0=0; rw [hu,U.map_zero];rfl⟩
  refine ⟨f,Subtype.ext (Subtype.ext (funext (fun x => funext (fun y => ?_))))⟩
  have split := congrArg (fun Z : V d →+ V d →+ V 1 => Z x.toAdd y.toAdd 0) (split_matrix B)
  change B x.toAdd y.toAdd 0=form (lowerArray B) x.toAdd y.toAdd 0+U y.toAdd x.toAdd 0 at split
  have h := he x y
  change (u y+U y.toAdd y.toAdd 0)+(u (x*y)+U (x.toAdd+y.toAdd) (x.toAdd+y.toAdd) 0)+
    (u x+U x.toAdd x.toAdd 0)=form (expand t) x.toAdd y.toAdd 0 - c.val x y
  rw [het,show form T=form (lowerArray B)+U from form_add ..]
  simp only [map_add,AddMonoidHom.add_apply,Pi.add_apply]
  linear_combination (norm := (ring_nf <;> simp [show (2:Bit)=0 by decide])) h + split
noncomputable def coordinateEquiv (d : ℕ) : Coeffs d ≃ₗ[Bit] H₂ (Vectors d) :=
  LinearEquiv.ofBijective (coeffMap d) ⟨coeffMap_inj d,coeffMap_surj d⟩
end BinaryFactor.Elementary
end

/- ElementaryDimension -/
section
namespace BinaryFactor.Elementary
open Erdos1160Growth.LowerTriangularUpper
end BinaryFactor.Elementary
end

/- CharacterBasis -/
section
namespace BinaryFactor.Elementary
open Erdos1160Growth.LowerTriangularUpper
end BinaryFactor.Elementary
end

/- AdaptedCoordinates -/
section
namespace BinaryFactor.Elementary
open Erdos1160Growth.LowerTriangularUpper
end BinaryFactor.Elementary
end

/- OrbitUp -/
section
namespace OrbitUp
open scoped BigOperators Matrix
abbrev K := ZMod 2
abbrev V (d : ℕ) := Fin d → K
abbrev Q (d s : ℕ) := QuadraticMap K (V d) (V s)
abbrev L (d : ℕ) := V d ≃ₗ[K] V d
def basis {d : ℕ} (i : Fin d) : V d := Pi.single i 1
private theorem twozero {d : ℕ} (w : V d) : w+w = 0 := by
  funext i
  have h : ∀ z : K, z+z = 0 := by decide
  exact h (w i)
private theorem maps_eq_on_basis {d s : ℕ} {f g : V d → V s} (hz : f 0 = g 0)
    (hadd : ∀ x y, f x = g x → f y = g y → f (x+y) = g (x+y))
    (hb : ∀ i, f (basis i) = g (basis i)) (x : V d) : f x = g x := by
  induction x using Pi.single_induction with
  | zero => exact hz
  | add a b ha hb' => exact hadd a b ha hb'
  | single i x =>
    have h : ∀ b : K, b=0 ∨ b=1 := by decide
    rcases h x with rfl | rfl
    · simpa only [Pi.single_zero] using hz
    · exact hb i
abbrev Slots (d : ℕ) := Fin d ⊕ ((i : Fin d) × Fin i.val)
def coefficients {d s : ℕ} (q : Q d s) : Slots d → V s :=
  Sum.elim (fun i => q (basis i))
    (fun z => QuadraticMap.polar q (basis z.1) (basis ⟨z.2.val, z.2.isLt.trans z.1.isLt⟩))
theorem coefficients_injective {d s : ℕ} : Function.Injective (@coefficients d s) := by
  intro q r he
  have hd (i : Fin d) : q (basis i) = r (basis i) := congrFun he (.inl i)
  have lower (i j : Fin d) (h : j < i) : QuadraticMap.polar q (basis i) (basis j) =
      QuadraticMap.polar r (basis i) (basis j) := congrFun he (.inr ⟨i,⟨j.val,h⟩⟩)
  have entries (i j : Fin d) : QuadraticMap.polar q (basis i) (basis j) =
      QuadraticMap.polar r (basis i) (basis j) := by
    rcases lt_trichotomy i j with h | rfl | h
    · rw [QuadraticMap.polar_comm q, QuadraticMap.polar_comm r]
      exact lower j i h
    · simp only [QuadraticMap.polar_self, two_nsmul, twozero]
    · exact lower i j h
  have eq2 (x y : V d) : QuadraticMap.polar q x y = QuadraticMap.polar r x y := by
    apply maps_eq_on_basis _ _ _ x
    · simp
    · intro u v hu hv
      simp only [QuadraticMap.polar_add_left,hu,hv]
    · intro i
      apply maps_eq_on_basis _ _ (entries i) y
      · simp
      · intro u v hu hv
        simp only [QuadraticMap.polar_add_right, hu,hv]
  apply QuadraticMap.ext
  intro x
  apply maps_eq_on_basis _ _ hd x
  · simp
  · intro u v hu hv
    rw [QuadraticMap.map_add q, QuadraticMap.map_add r, hu, hv, eq2]
theorem count_forms (d s : ℕ) :
    Nat.card (Q d s) ≤ 2^(s*(d+d*(d-1)/2)) := by
  have h := Nat.card_le_card_of_injective (@coefficients d s) coefficients_injective
  have slots : Nat.card (Slots d) = d + d*(d-1)/2 := by
    rw [Slots, Nat.card_sum, Nat.card_fin, Nat.card_sigma]
    simp only [Nat.card_fin]
    congr 1
    exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => i) d).trans (Finset.sum_range_id d)
  simpa only [Nat.card_fun, slots, V, Nat.card_fin, Nat.card_zmod, ← pow_mul] using h
theorem gl_lower (d : ℕ) : 2^(d*(d-1)) ≤ Nat.card (L d) := by
  let e : GL (Fin d) K ≃* L d := Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K (V d))
  rw [← Nat.card_congr e.toEquiv, Matrix.card_GL_field (𝔽 := K) d, ZMod.card]
  cases d with
  | zero => simp
  | succ n =>
    have hfactor (i : Fin (n+1)) : 2^n ≤ 2^(n+1)-2^i.val := by
      have hi : 2^i.val ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.pow_succ]
      omega
    calc
      2^((n+1)*(n+1-1)) = ∏ _i : Fin (n+1), 2^n := by simp [← pow_mul, Nat.mul_comm]
      _ ≤ _ := Finset.prod_le_prod' (fun i _ => hfactor i)
end OrbitUp
end

/- Rigid -/
section
namespace OrbitUp
abbrev Change (d s : ℕ) := L d × L s
noncomputable def change {d s : ℕ} (g : Change d s) (q : Q d s) : Q d s :=
  g.2.toLinearMap.compQuadraticMap (q.comp g.1.symm.toLinearMap)
noncomputable instance {d s : ℕ} : MulAction (Change d s) (Q d s) where
  smul := change
  one_smul q := by ext x; rfl
  mul_smul g h q := by ext x; rfl
private instance forms_finite (d s : ℕ) : Finite (Q d s) :=
  Finite.of_injective (@coefficients d s) coefficients_injective
private instance linear_finite (d : ℕ) : Finite (L d) :=
  Finite.of_injective (fun e : L d => (e : V d → V d)) (by intro f g h; exact LinearEquiv.ext (fun v => congrFun h v))
abbrev Classes (d s : ℕ) := MulAction.orbitRel.Quotient (Change d s) (Q d s)
end OrbitUp
end

/- Mixed -/
section
namespace OrbitUp
def fixedSubspace {s : ℕ} (b : L s) : Submodule K (V s) :=
  LinearMap.ker (b.toLinearMap - LinearMap.id)
theorem mem_fixedSubspace {s : ℕ} (b : L s) (w : V s) :
    w ∈ fixedSubspace b ↔ b w = w := by
  change b w - w = 0 ↔ b w = w
  exact sub_eq_zero
abbrev mixedFix {d s : ℕ} (a : L d) (b : L s) := {q : Q d s // ∀ x, b (q x) = q (a x)}
end OrbitUp
end

/- Conjugate -/
section
namespace OrbitUp
theorem gl_upper (d : ℕ) : Nat.card (L d) ≤ 2^(d*d) := by
  have inj : Function.Injective (fun a : L d => a.toLinearMap) := by
    intro a b hb
    exact LinearEquiv.ext (fun x => LinearMap.congr_fun hb x)
  letI : Finite (V d →ₗ[K] V d) := Finite.of_injective (fun f => (f : V d → V d)) DFunLike.coe_injective
  have bd := Nat.card_le_card_of_injective _ inj
  rw [Module.natCard_eq_pow_finrank (K := K) (V := V d →ₗ[K] V d),Module.finrank_linearMap] at bd
  simpa [V,K] using bd
end OrbitUp
end

/- LargeMove -/
section
namespace OrbitUp
private def entry {k s : ℕ} (t : Slots k → V s) (i j : Fin k) : V s :=
  if h : j < i then t (.inr ⟨i,⟨j.val,h⟩⟩)
  else if i=j then t (.inl i) else 0
private def bilin {k s : ℕ} (t : Slots k → V s) : V k →ₗ[K] V k →ₗ[K] V s :=
  LinearMap.mk₂ K (fun a b c => ∑ i, ∑ j, a i * b j * entry t i j c)
    (by intro a b y; funext c; simp [add_mul,Finset.sum_add_distrib])
    (by intro x a b; funext c; simp [Finset.mul_sum,mul_assoc])
    (by intro a b y; funext c; simp [mul_add,add_mul,Finset.sum_add_distrib])
    (by intro x a b; funext c; simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring)
private theorem bilin_basis {k s : ℕ} (t : Slots k → V s) (i j : Fin k) :
    bilin t (basis i) (basis j) = entry t i j := by
  funext c
  change (∑ a, ∑ b, basis i a * basis j b * entry t a b c) = _
  simp [basis, Pi.single_apply, ite_mul, mul_ite, Finset.sum_ite_eq']
private theorem build_injective {k s : ℕ} :
    Function.Injective (fun t : Slots k → V s => LinearMap.BilinMap.toQuadraticMap (bilin t)) := by
  intro t u he
  funext z
  rcases z with i | ⟨i,j⟩
  · have eq := congrArg (fun f : Q k s => f (basis i)) he
    simpa only [LinearMap.BilinMap.toQuadraticMap_apply,bilin_basis,entry,lt_self_iff_false,
      dite_false,ite_true] using eq
  · let l : Fin k := ⟨j.val,j.isLt.trans i.isLt⟩
    have hl : l < i := j.isLt
    have eq := congrArg (fun f : Q k s => QuadraticMap.polar f (basis i) (basis l)) he
    simpa [LinearMap.BilinMap.polar_toQuadraticMap,bilin_basis,entry,hl,
      not_lt_of_ge (le_of_lt hl),ne_of_lt hl,l] using eq
theorem card_forms_exact (k s : ℕ) : Nat.card (Q k s) = 2^(s*(k+k*(k-1)/2)) := by
  apply Nat.le_antisymm (count_forms k s)
  have bd := Nat.card_le_card_of_injective _ (@build_injective k s)
  have slots : Nat.card (Slots k) = k + k*(k-1)/2 := by
    rw [Slots, Nat.card_sum, Nat.card_fin, Nat.card_sigma]
    simp only [Nat.card_fin]
    congr 1
    exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => i) k).trans (Finset.sum_range_id k)
  simpa only [Nat.card_fun,slots,V,Nat.card_fin,Nat.card_zmod,←pow_mul] using bd
def Moves {d : ℕ} (a : L d) (k : ℕ) : Prop :=
  ∃ (u : V k →ₗ[K] V d) (c : V d →ₗ[K] V k), (∀ x, c (u x) = 0) ∧ (∀ x, c (a (u x)) = x)
theorem moved_fixed_card {d s k : ℕ} {a : L d} (b : L s) (ha : Moves a k) :
    Nat.card (mixedFix a b) * 2^(s*(k+k*(k-1)/2)) ≤ 2^(s*(d+d*(d-1)/2)) := by
  obtain ⟨u,c,zero,decode⟩ := ha
  let enc (p : mixedFix a b × Q k s) : Q d s := p.1.val + p.2.comp c
  have inj : Function.Injective enc := by
    rintro ⟨q,t⟩ ⟨r,v⟩ he
    have hv (x : V d) : q.val x + t (c x) = r.val x + v (c x) :=
      congrArg (fun f : Q d s => f x) he
    have hu (x : V k) : q.val (u x) = r.val (u x) := by simpa [zero] using hv (u x)
    have ht : t = v := by
      apply QuadraticMap.ext
      intro x
      have := hv (a (u x))
      rw [decode,←q.property,←r.property,hu] at this
      exact add_left_cancel this
    subst v
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    apply QuadraticMap.ext
    intro x
    exact add_right_cancel (hv x)
  have bd := Nat.card_le_card_of_injective enc inj
  rw [Nat.card_prod,card_forms_exact,card_forms_exact] at bd
  exact bd
end OrbitUp
end

/- RankCount -/
section
namespace OrbitUp
private theorem low_rank_factor {d r : ℕ} (f : V d →ₗ[K] V d)
    (h : Module.finrank K (LinearMap.range f) ≤ r) :
    ∃ t : (V d →ₗ[K] V r) × (V r →ₗ[K] V d), t.2.comp t.1 = f := by
  have hdim : Module.finrank K (LinearMap.range f) ≤ Module.finrank K (V r) := by
    simpa only [Module.finrank_fin_fun] using h
  obtain ⟨i, hi⟩ := finrank_le_iff_exists_linearMap.mp hdim
  obtain ⟨p, hp⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨⟨i.comp f.rangeRestrict, (LinearMap.range f).subtype.comp p⟩, ?_⟩
  apply LinearMap.ext
  intro x
  exact congrArg Subtype.val (DFunLike.congr_fun hp (f.rangeRestrict x))
private lemma card_rectangular (d r : ℕ) :
    Nat.card (V d →ₗ[K] V r) = 2^(d*r) := by
  rw [Nat.card_congr (LinearMap.toMatrix' : (V d →ₗ[K] V r) ≃ₗ[K] Matrix (Fin r) (Fin d) K).toEquiv]
  change Nat.card (Fin r → Fin d → ZMod 2) = _
  simp only [Nat.card_fun, Nat.card_fin, Nat.card_zmod, pow_mul]
theorem count_small_rank_changes (d r : ℕ) :
    Nat.card {a : L d // Module.finrank K (LinearMap.range (a.toLinearMap - LinearMap.id)) ≤ r}
      ≤ 2^(2*d*r) := by
  classical
  let _ (p q : ℕ) : Finite (V p →ₗ[K] V q) :=
    Finite.of_equiv (Matrix (Fin q) (Fin p) K) LinearMap.toMatrix'.symm.toEquiv
  let A := {a : L d // Module.finrank K (LinearMap.range (a.toLinearMap - LinearMap.id)) ≤ r}
  let f (a : A) := a.val.toLinearMap - LinearMap.id
  have fac (a : A) := low_rank_factor (r := r) (f a) a.property
  let code (a : A) := (fac a).choose
  have hi : Function.Injective code := by
    intro a b hab
    have he : f a = f b := (fac a).choose_spec.symm.trans
      ((congrArg (fun z : (V d →ₗ[K] V r) × (V r →ₗ[K] V d) => z.2.comp z.1) hab).trans (fac b).choose_spec)
    change a.val.toLinearMap - LinearMap.id = b.val.toLinearMap - LinearMap.id at he
    exact Subtype.ext (LinearEquiv.toLinearMap_injective (sub_left_inj.mp he))
  calc
    _ ≤ Nat.card ((V d →ₗ[K] V r) × (V r →ₗ[K] V d)) := Nat.card_le_card_of_injective code hi
    _ = _ := by
      rw [Nat.card_prod, card_rectangular, card_rectangular, ← pow_add]
      congr 1
      ring
end OrbitUp
end

/- RectangleRank -/
section
namespace OrbitUp
end OrbitUp
end

/- RankMinor -/
section
namespace OrbitUp
end OrbitUp
end

/- CoordinateSupport -/
section
namespace OrbitUp
end OrbitUp
end

/- ExteriorSupport -/
section
namespace OrbitUp
abbrev Face (J : Type) (p : ℕ) := {s : Finset J // s.card=p}
end OrbitUp
end

/- PairCup -/
section
namespace BinaryFactor.Elementary
open OrbitUp Cocycle Erdos1160Growth.LowerTriangularUpper
structure TripleRep {d : ℕ} (s : Face (Fin d) 3) where
  i : Fin d
  j : Fin d
  k : Fin d
  hij : i≠j
  hik : i≠k
  hjk : j≠k
  support : s.val={i,j,k}
end BinaryFactor.Elementary
end

/- FixedCupDirections -/
section
namespace BinaryFactor.Elementary
open OrbitUp Cocycle
variable {Y : Type} [Group Y] [Finite Y] {d r : ℕ}
end BinaryFactor.Elementary
end

/- FixedAffineCup -/
section
namespace BinaryFactor.Elementary
open Cocycle
variable {Y : Type} [Group Y] [Finite Y] {d r : ℕ}
end BinaryFactor.Elementary
end

/- CupRegular -/
section
namespace BinaryFactor.Elementary
open Cocycle Erdos1160Growth.LowerTriangularUpper
end BinaryFactor.Elementary
end

/- AdmissibleAffine -/
section
namespace BinaryFactor.Elementary
open Cocycle
end BinaryFactor.Elementary
end

/- CupSingle -/
section
namespace BinaryFactor.Elementary
open Cocycle
end BinaryFactor.Elementary
end

/- Erdos1160Tables -/
section
namespace Erdos1160.Tables
open CategoryTheory
def orderClasses (n : ℕ) : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
  Quotient.mk _ '' {G : FiniteGrp.{0} | Nat.card G = n}
def GroupTable (n : ℕ) :=
  { t : Fin n → Fin n → Fin n // ∃ s : Group (Fin n), s.mul = t }
instance {n : ℕ} : Finite (GroupTable n) := by
  unfold GroupTable
  infer_instance
noncomputable abbrev model {n : ℕ} (t : GroupTable n) : FiniteGrp.{0} :=
  @FiniteGrp.of (Fin n) t.property.choose inferInstance
def product (G : FiniteGrp) (a b : G) : G := a * b
theorem model_mul {n : ℕ} (t : GroupTable n) (a b : Fin n) :
    product (model t) a b = t.val a b :=
  congrFun (congrFun t.property.choose_spec a) b
noncomputable def groupClass {n : ℕ} (t : GroupTable n) :
    Quotient (isIsomorphicSetoid FiniteGrp.{0}) :=
  Quotient.mk _ (model t)
theorem iso_of_mul_equiv {G H : FiniteGrp} (e : G ≃ H)
    (h : ∀ a b, e (product G a b) = product H (e a) (e b)) : Nonempty (G ≅ H) := by
  let f : G ≃* H := { e with map_mul' := h }
  exact ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp) f.toGrpIso⟩
theorem range_groupClass (n : ℕ) : Set.range (@groupClass n) = orderClasses n := by
  ext c
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨model t, Nat.card_fin n, rfl⟩
  · rintro ⟨G, hG, rfl⟩
    let e : Fin n ≃ G := ((Nat.equivFinOfCardPos (α := G) Nat.card_pos.ne').trans
      (finCongr hG)).symm
    let law : Group (Fin n) := e.group
    let t : GroupTable n := ⟨law.mul, law, rfl⟩
    refine ⟨t, Quotient.sound ?_⟩
    apply iso_of_mul_equiv e
    intro a b
    exact (congrArg (fun z => e z) (model_mul t a b)).trans (e.apply_symm_apply (e a * e b))
theorem orderClasses_finite (n : ℕ) : (orderClasses n).Finite := by
  rw [← range_groupClass]
  exact Set.finite_range _
end Erdos1160.Tables
end

/- LiftPresentations -/
section
namespace Erdos1160.CentralLifts
open scoped commutatorElement
variable {I J : Type} {p : ℕ}
abbrev Grp (R : J → FreeGroup I) := PresentedGroup (Set.range R)
def newRel (R : J → FreeGroup I) (c : J → Fin p) : Unit ⊕ (I ⊕ J) → FreeGroup (Option I)
  | .inl _ => FreeGroup.of none ^ p
  | .inr (.inl i) => ⁅FreeGroup.of (none : Option I), FreeGroup.of (some i)⁆
  | .inr (.inr j) => FreeGroup.map some (R j) * (FreeGroup.of none ^ (c j).val)⁻¹
abbrev Lift (R : J → FreeGroup I) (c : J → Fin p) := Grp (newRel R c)
def z (R : J → FreeGroup I) (c : J → Fin p) : Lift R c := PresentedGroup.of none
def old (R : J → FreeGroup I) (c : J → Fin p) (i : I) : Lift R c := PresentedGroup.of (some i)
theorem relation {A B : Type} (S : B → FreeGroup A) (j : B) :
    PresentedGroup.mk (Set.range S) (S j) = 1 :=
  PresentedGroup.one_of_mem ⟨j,rfl⟩
theorem z_commutes_old (R : J → FreeGroup I) (c : J → Fin p) (i : I) :
    Commute (z R c) (old R c i) := by
  apply commutatorElement_eq_one_iff_commute.mp
  simpa only [newRel, map_commutatorElement, z, old, PresentedGroup.of] using
    relation (newRel R c) (.inr (.inl i))
theorem z_central (R : J → FreeGroup I) (c : J → Fin p) :
    z R c ∈ Subgroup.center (Lift R c) := by
  rw [Subgroup.center_eq_iInf (PresentedGroup.closure_range_of (Set.range (newRel R c)))]
  simp only [Subgroup.mem_iInf, Subgroup.mem_centralizer_singleton_iff]
  rintro _ ⟨_ | i,rfl⟩
  · rfl
  · exact (z_commutes_old R c i).eq
instance z_normal (R : J → FreeGroup I) (c : J → Fin p) :
    (Subgroup.zpowers (z R c)).Normal where
  conj_mem n hn g := by
    have hcenter : n ∈ Subgroup.center (Lift R c) := (Subgroup.zpowers_le.mpr (z_central R c)) hn
    have hc := Subgroup.mem_center_iff.mp hcenter g
    rwa [hc, mul_inv_cancel_right]
end Erdos1160.CentralLifts
end

/- RealizeLift -/
section
namespace Erdos1160.CentralLifts
open scoped commutatorElement
variable {I J : Type} {p : ℕ}
theorem normal_zpowers_of_central {G : Type} [Group G] (u : G) (hz : u ∈ Subgroup.center G) :
    (Subgroup.zpowers u).Normal where
  conj_mem n hn g := by
    have hc := Subgroup.mem_center_iff.mp ((Subgroup.zpowers_le.mpr hz) hn) g
    rwa [hc,mul_inv_cancel_right]
theorem card_quotient_prime {G : Type} [Group G] {u : G}
    [_n : (Subgroup.zpowers u).Normal] {p k : ℕ} (hp : 0 < p)
    (ho : orderOf u = p) (h : Nat.card G = p^(k+1)) :
    Nat.card (G ⧸ Subgroup.zpowers u) = p^k := by
  apply Nat.mul_left_cancel hp
  calc
    p * Nat.card (G ⧸ Subgroup.zpowers u) = Nat.card (Subgroup.zpowers u) * (Subgroup.zpowers u).index := by
      rw [Nat.card_zpowers, ho, Subgroup.index_eq_card]
    _ = Nat.card G := Subgroup.card_mul_index _
    _ = p*p^k := by rw [h, pow_succ, mul_comm]
end Erdos1160.CentralLifts
end

/- LiftCodes -/
section
namespace Erdos1160.CentralLifts
def Gen : ℕ → Type
  | 0 => Empty
  | k + 1 => Option (Gen k)
def Rel : ℕ → Type
  | 0 => Empty
  | k + 1 => Unit ⊕ (Gen k ⊕ Rel k)
instance genFinite (k : ℕ) : Finite (Gen k) := by
  induction k with
  | zero => exact inferInstanceAs (Finite Empty)
  | succ k ih => exact inferInstanceAs (Finite (Option (Gen k)))
instance relFinite (k : ℕ) : Finite (Rel k) := by
  induction k with
  | zero => exact inferInstanceAs (Finite Empty)
  | succ k ih => exact inferInstanceAs (Finite (Unit ⊕ (Gen k ⊕ Rel k)))
end Erdos1160.CentralLifts
end

/- PrimePowerUpper -/
section
namespace Erdos1160.CentralLifts
open CategoryTheory
end Erdos1160.CentralLifts
end

/- QuotientFiber -/
section
namespace Erdos1160.CentralLifts
open CategoryTheory
variable {p m : ℕ} {G Q : Type} [Group G] [Group Q] [Finite G] [Finite Q]
theorem central_prime_in_normal (hp : p.Prime) (hG : IsPGroup p G)
    (N : Subgroup G) [N.Normal] (hd : p ∣ Nat.card N) :
    ∃ u : G, u ∈ N ∧ u ∈ Subgroup.center G ∧ orderOf u = p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp' := hG.of_equiv ConjAct.toConjAct
  have hone : (1 : N) ∈ MulAction.fixedPoints (ConjAct G) N := fun _ => smul_one _
  obtain ⟨b,hb,hb1⟩ := hp'.exists_fixed_point_of_prime_dvd_card_of_fixed_point N hd hone
  let C := N ⊓ Subgroup.center G
  have hc : (b : G) ∈ Subgroup.center G := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    have h := congrArg ((↑) : N → G) (hb (ConjAct.toConjAct g))
    change g * (b:G) * g⁻¹ = b at h
    exact mul_inv_eq_iff_eq_mul.mp h
  have hn : Nontrivial C := (Subgroup.nontrivial_iff_exists_ne_one C).mpr
    ⟨b,⟨b.property,hc⟩,fun e => hb1 (Subtype.ext e.symm)⟩
  obtain ⟨k,hk,hC⟩ := (hG.to_subgroup C).nontrivial_iff_card.mp hn
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' (G := C) p (hC ▸ dvd_pow_self _ (Nat.ne_of_gt hk))
  exact ⟨u,u.property.1,u.property.2,(Subgroup.orderOf_coe u).trans hu⟩
omit [Finite G] [Finite Q] in
theorem ker_card_of_epi (hp : p.Prime) {e : ℕ} (hG : Nat.card G = p^(m+e))
    (hQ : Nat.card Q = p^m) (f : G →* Q) (hf : Function.Surjective f) :
    Nat.card f.ker = p^e := by
  apply Nat.mul_left_cancel (n := p^m) (pow_pos hp.pos _)
  calc
    p^m * Nat.card f.ker = f.ker.index * Nat.card f.ker := by
      rw [Subgroup.index_ker,MonoidHom.range_eq_top_of_surjective f hf]
      simp [hQ]
    _ = Nat.card G := f.ker.index_mul_card
    _ = p^m * p^e := hG.trans (pow_add _ _ _)
end Erdos1160.CentralLifts
end

/- InflationTower -/
section
namespace BinaryFactor
open Erdos1160.CentralLifts
end BinaryFactor
end

/- FixedFrattiniCup -/
section
namespace BinaryFactor.Elementary
open Cocycle
end BinaryFactor.Elementary
end

/- IndependentFrames -/
section
namespace BinaryFactor
end BinaryFactor
end

/- FrameIncidence -/
section
namespace BinaryFactor
open Finset
end BinaryFactor
end

/- CupAnnihilator -/
section
namespace BinaryFactor
open Cocycle
variable {G : Type*} [Group G]
def cupWith (v : H₂ G) : characters G →ₗ[Bit] (C₃ G ⧸ boundaries₃ G) where
  toFun a := cupClass a v
  map_add' a b := by
    induction v using Submodule.Quotient.induction_on with
    | _ u =>
      change (boundaries₃ G).mkQ _ = (boundaries₃ G).mkQ _+(boundaries₃ G).mkQ _
      rw [←map_add];congr 1;funext x y z
      change (a.val x+b.val x)*u.val.val y z=a.val x*u.val.val y z+b.val x*u.val.val y z
      rw [add_mul]
  map_smul' k a := by
    induction v using Submodule.Quotient.induction_on with
    | _ u =>
      change (boundaries₃ G).mkQ _ = k • (boundaries₃ G).mkQ _
      rw [←map_smul];congr 1;funext x y z
      change (k*a.val x)*u.val.val y z=k*(a.val x*u.val.val y z)
      rw [mul_assoc]
noncomputable def annRank (v : H₂ G) := Module.finrank Bit (LinearMap.ker (cupWith v))
end BinaryFactor
end

/- CupUnion -/
section
namespace BinaryFactor.Elementary
open Cocycle
end BinaryFactor.Elementary
end

/- SuXia55 -/
section
namespace BinaryFactor.Elementary
open Cocycle
def bockHit {Y : Type*} [Group Y] (v : H₂ Y) := ∃a : characters Y,(bockH Y-cupClass a) v=0
def exceptional {Y : Type*} [Group Y] (v : H₂ Y) := 0 < annRank v ∨ bockHit v
end BinaryFactor.Elementary
end

/- CollapseLift -/
section
namespace Erdos1160.CentralLifts
variable {I J : Type} {p : ℕ}
end Erdos1160.CentralLifts
end

/- TrimRelators -/
section
namespace Erdos1160.CentralLifts.Survival
abbrev Twist (r : ℕ) := {c : Fin r → Fin 2 // c ≠ 0}
end Erdos1160.CentralLifts.Survival
end

/- ScalarChild -/
section
namespace Erdos1160.CentralLifts.Survival
open scoped commutatorElement
variable {G H : Type} [Group G] [Group H] [Finite G] [Finite H] {d r : ℕ}
end Erdos1160.CentralLifts.Survival
end

/- DescendantCount -/
section
namespace Erdos1160.CentralLifts.Survival
open CategoryTheory
variable {d r m : ℕ} {Q G : Type} [Group Q] [Group G] [Finite Q] [Finite G]
end Erdos1160.CentralLifts.Survival
end

/- JacobiCount -/
section
namespace Erdos1160.DeepJacobi
abbrev Bit := ZMod 2
abbrev V (s : ℕ) := Fin s → Bit
abbrev W (q s : ℕ) := V q × V s
abbrev Pair (n : ℕ) := (i : Fin n) × Fin i.val
abbrev Old (q n : ℕ) := Pair q ⊕ (Fin q × Fin n)
abbrev Array (q n s : ℕ) := (Old q n → W q s) × (Pair n → W q s)
abbrev Code (q n s : ℕ) := (Old q n → W q s) × (Pair n → V s)
variable {q n s : ℕ}
def encode (a : Array q n s) : Code q n s := (a.1, fun ij => (a.2 ij).2)
def mixed (a : Array q n s) (c : Fin q) (i : Fin n) : W q s := a.1 (.inr (c,i))
def low (ij : Pair n) : Fin n := ⟨ij.2.val, lt_trans ij.2.isLt ij.1.isLt⟩
def compatible (core : W q s →+ V q) (outside : Fin n → W q s →+ Bit)
    (a : Array q n s) : Prop :=
  ∀ ij : Pair n, ∀ c : Fin q, core (a.2 ij) c =
    outside ij.1 (mixed a c (low ij)) - outside (low ij) (mixed a c ij.1)
lemma pivot_separates (core : W q s →+ V q)
    (h : Function.Injective (fun v : V q => core (v,0)))
    {u v : W q s} (hs : u.2 = v.2) (hc : core u = core v) : u = v := by
  apply Prod.ext _ hs
  apply h
  have hu : u = (u.1,0) + (0,u.2) := by simp
  have hv : v = (v.1,0) + (0,v.2) := by simp
  calc
    core (u.1,0) = core u - core (0,u.2) := by conv => rhs; rw [hu,map_add]; simp
    _ = core v - core (0,v.2) := by rw [hc,hs]
    _ = core (v.1,0) := by conv => lhs; rw [hv,map_add]; simp
theorem recover (core : W q s →+ V q) (outside : Fin n → W q s →+ Bit)
    (h : Function.Injective (fun v : V q => core (v,0)))
    {a b : Array q n s} (ha : compatible core outside a) (hb : compatible core outside b)
    (e : encode a = encode b) : a = b := by
  have hOld : a.1 = b.1 := congrArg (fun w : Code q n s => w.1) e
  have hRest : ∀ ij, (a.2 ij).2 = (b.2 ij).2 := congrFun (congrArg (fun w : Code q n s => w.2) e)
  apply Prod.ext hOld
  funext ij
  apply pivot_separates core h (hRest ij)
  funext c
  rw [ha ij c, hb ij c]
  simp only [mixed,hOld]
end Erdos1160.DeepJacobi
end

/- ClassThreeJacobi -/
section
namespace Erdos1160.DeepJacobi
open scoped commutatorElement
variable {G : Type*} [Group G]
end Erdos1160.DeepJacobi
end

/- DetectedTriple -/
section
namespace Erdos1160.DeepJacobi
open scoped commutatorElement
variable {G : Type*} [Group G]
end Erdos1160.DeepJacobi
end

/- IntrinsicTensor -/
section
namespace Erdos1160.DeepJacobi
open scoped commutatorElement
variable {G : Type*} [Group G]
abbrev Second (G : Type*) [Group G] := (⊤ : Subgroup G).lowerCentralSeries 1
def secondBracket (x y : G) : Second G :=
  ⟨⁅x,y⁆,Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)⟩
end Erdos1160.DeepJacobi
end

/- TerminalAlgebra -/
section
namespace FrattiniSurvival
open scoped commutatorElement
end FrattiniSurvival
end

/- JacobiTerminal -/
section
namespace Erdos1160.DeepJacobi
open scoped commutatorElement
abbrev C₂ := Multiplicative Bit
variable {E Q : Type*} [Group E] [Group Q]
end Erdos1160.DeepJacobi
end

/- DerivedThird -/
section
namespace ThirdLowerCentral
end ThirdLowerCentral
end

/- CentralCode -/
section
namespace CentralKernelCount
open scoped commutatorElement
end CentralKernelCount
end

/- CentralCoordinates -/
section
namespace CentralKernelCount
open scoped commutatorElement
abbrev BitGroup (d : ℕ) := Multiplicative (Fin d → ZMod 2)
def bit {d : ℕ} (i : Fin d) : BitGroup d := Multiplicative.ofAdd (Pi.single i 1)
end CentralKernelCount
end

/- PresentationCount -/
section
namespace Erdos1160.PresentationCount
open CategoryTheory
end Erdos1160.PresentationCount
end

/- CentralQuotient -/
section
namespace CentralKernelCount
open CategoryTheory Erdos1160Growth.LowerTriangularUpper
theorem squareCore_map {G H : Type*} [Group G] [Group H] (f : G →* H) (hf : Function.Surjective f) :
    (squareCore G).map f = squareCore H := by
  rw [squareCore,squareCore,MonoidHom.map_closure]
  congr 1
  ext y
  constructor
  · rintro ⟨_,⟨g,rfl⟩,rfl⟩
    exact ⟨f g,(f.map_mul ..).symm⟩
  · rintro ⟨g,rfl⟩
    obtain ⟨x,rfl⟩ := hf g
    exact ⟨x*x,⟨x,rfl⟩,f.map_mul ..⟩
end CentralKernelCount
end

/- TerminalTree -/
section
namespace Erdos1160.DeepJacobi
open scoped commutatorElement
open Erdos1160Growth.LowerTriangularUpper CentralLifts
def binaryThird (G : Type*) [Group G] : Subgroup G :=
  Subgroup.closure (Set.range (fun x : squareCore G => x.val*x.val) ∪
    Set.range (fun z : squareCore G × G => ⁅z.1.val,z.2⁆))
lemma binaryThird_map {G H : Type*} [Group G] [Group H] (q : G →* H) (hq : Function.Surjective q) :
    (binaryThird G).map q ≤ binaryThird H := by
  rw [binaryThird,MonoidHom.map_closure,Subgroup.closure_le]
  have h (u : squareCore G) : q u.val ∈ squareCore H :=
    (CentralKernelCount.squareCore_map q hq).le (show q u.val ∈ (squareCore G).map q from ⟨_,u.property,rfl⟩)
  rintro _ ⟨_,(⟨u,rfl⟩|⟨⟨u,x⟩,rfl⟩),rfl⟩
  · rw [map_mul]
    exact Subgroup.subset_closure (.inl ⟨⟨q u.val,h u⟩,rfl⟩)
  · rw [map_commutatorElement]
    exact Subgroup.subset_closure (.inr ⟨(⟨q u.val,h u⟩,q x),rfl⟩)
instance {G : Type*} [Group G] : (binaryThird G).Characteristic :=
  Subgroup.characteristic_iff_map_le.mpr fun e => binaryThird_map e.toMonoidHom e.surjective
variable {G Q : Type} [Group G] [Group Q] [Finite G] [Finite Q] {m : ℕ}
omit [Finite Q] in
theorem one_step_factor (hQ : Nat.card Q=2^m) (j : ℕ) (hG : Nat.card G=2^(m+(j+1)))
    (f : G →* Q) (hf : Function.Surjective f) :
    ∃ (Y : FiniteGrp.{0}) (q : G →* Y) (k : Y →* Q), Function.Surjective q ∧
      Function.Surjective k ∧ k.comp q=f ∧ Nat.card Y=2^(m+1) := by
  induction j generalizing G with
  | zero => exact ⟨FiniteGrp.of G,MonoidHom.id G,f,Function.surjective_id,hf,rfl,hG⟩
  | succ j ih =>
    have hcard := ker_card_of_epi Nat.prime_two hG hQ f hf
    obtain ⟨u,hu,hz,ho⟩ := central_prime_in_normal Nat.prime_two (IsPGroup.of_card hG) f.ker
      (hcard ▸ dvd_pow_self 2 (Nat.succ_ne_zero _))
    let N := Subgroup.zpowers u
    let _ : N.Normal := normal_zpowers_of_central u hz
    let π := QuotientGroup.mk' N
    let F := QuotientGroup.lift N f (Subgroup.zpowers_le.mpr hu)
    have ontoF : Function.Surjective F := fun y => by
      obtain ⟨x,rfl⟩ := hf y
      exact ⟨π x,rfl⟩
    obtain ⟨Y,q,k,hq,hk,he,hY⟩ := ih (card_quotient_prime (by decide : 0 < 2) ho (k := m+(j+1)) hG) F ontoF
    exact ⟨Y,q.comp π,k,hq.comp (QuotientGroup.mk'_surjective N),hk,
      by rw [←MonoidHom.comp_assoc,he];rfl,hY⟩
end Erdos1160.DeepJacobi
end

/- RelationCharacters -/
section
namespace Erdos1160.CentralLifts.Survival
open Erdos1160.DeepJacobi (C₂ one_step_factor)
variable {F Q : Type} [Group F] [Group Q]
def conjugateRelation (π : F →* Q) (g : F) (r : π.ker) : π.ker :=
  ⟨g*r.val*g⁻¹,(inferInstance : π.ker.Normal).conj_mem _ r.property _⟩
def RelCharacters (π : F →* Q) : Subgroup (π.ker →* C₂) where
  carrier := {chi | ∀g r,chi (conjugateRelation π g r)=chi r}
  one_mem' := fun _ _ => rfl
  mul_mem' := by intro a b ha hb g r; change a _ * b _ = a r * b r; rw [ha g r,hb g r]
  inv_mem' := by intro a ha g r; change (a _)⁻¹ = (a r)⁻¹; rw [ha g r]
instance {π : F →* Q} [Group.FG F] [Finite Q] : Finite (RelCharacters π) := by
  have hf : Group.FG π.ker := inferInstance
  obtain ⟨ι,_,f,hf⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp hf
  let C (a : RelCharacters π) (i : ι) : C₂ := a.val (f (FreeGroup.of i))
  apply Finite.of_injective C
  intro a b he
  apply Subtype.ext
  have h : a.val.comp f=b.val.comp f := FreeGroup.ext_hom _ _ (fun i => congrFun he i)
  apply MonoidHom.ext
  intro r
  obtain ⟨v,rfl⟩ := hf r
  exact DFunLike.congr_fun h v
instance (π : F →* Q) : Module (ZMod 2) (Additive (RelCharacters π)) :=
  AddCommGroup.zmodModule (fun x => by
    rw [two_nsmul]
    apply Subtype.ext
    apply MonoidHom.ext
    intro r
    change x.toMul.val r * x.toMul.val r=1
    exact (show ∀v : C₂,v*v=1 by decide) _)
def relEval (π : F →* Q) (r : π.ker) : Additive (RelCharacters π) →ₗ[ZMod 2] ZMod 2 :=
  (show Additive (RelCharacters π) →+ ZMod 2 from
    { toFun := fun a => (a.toMul.val r).toAdd
      map_zero' := rfl
      map_add' := fun _ _ => rfl }).toZModLinearMap 2
end Erdos1160.CentralLifts.Survival
end

/- MultiplicatorCount -/
section
namespace Erdos1160.CentralLifts.Survival
open Erdos1160.DeepJacobi (C₂)
variable {d m : ℕ} {Q : Type} [Group Q] [Finite Q]
end Erdos1160.CentralLifts.Survival
end

/- UniversalTwoCover -/
section
namespace Erdos1160.CentralLifts.Survival
variable {d : ℕ} {Q : Type} [Group Q] [Finite Q]
abbrev Adual (π : FreeGroup (Fin d) →* Q) := Module.Dual (ZMod 2) (Additive (RelCharacters π))
def evalHom (π : FreeGroup (Fin d) →* Q) : π.ker →* Multiplicative (Adual π) where
  toFun r := .ofAdd (relEval π r)
  map_one' := by
    apply Multiplicative.ofAdd.injective
    apply LinearMap.ext
    intro a
    exact congrArg Multiplicative.toAdd (a.toMul.val.map_one)
  map_mul' r s := by
    apply Multiplicative.ofAdd.injective
    apply LinearMap.ext
    intro a
    exact congrArg Multiplicative.toAdd (a.toMul.val.map_mul r s)
def universalKernel (π : FreeGroup (Fin d) →* Q) := (evalHom π).ker.map π.ker.subtype
instance (π : FreeGroup (Fin d) →* Q) : (universalKernel π).Normal where
  conj_mem := by
    rintro _ ⟨w,hw,rfl⟩ g
    refine ⟨conjugateRelation π g w,?_,rfl⟩
    change Multiplicative.ofAdd (relEval π (conjugateRelation π g w))=1
    apply Multiplicative.ofAdd.injective
    apply LinearMap.ext
    intro a
    have h := congrArg (fun v : Multiplicative (Adual π) => v.toAdd a)
      (show evalHom π w=1 from hw)
    exact (congrArg Multiplicative.toAdd (a.toMul.property g w)).trans h
end Erdos1160.CentralLifts.Survival
end

/- BinaryNucleus -/
section
namespace Erdos1160.CentralLifts.Survival
open Erdos1160.DeepJacobi Erdos1160Growth.LowerTriangularUpper
open scoped commutatorElement
variable {d : ℕ} {Q : Type} [Group Q]
lemma derived_le_squares (U : Type*) [Group U] : Second U ≤ squareCore U := by
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  have sq (z : U) : z*z∈squareCore U := Subgroup.subset_closure ⟨z,rfl⟩
  have he : ⁅x,y⁆=((x*x)*((x⁻¹*y)*(x⁻¹*y)))*(y⁻¹*y⁻¹) := by rw [commutatorElement_def];group
  rw [he]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (sq x) (sq (x⁻¹*y))) (sq y⁻¹)
lemma third_quot_squares (U : Type*) [Group U] :
    let Y := U ⧸ binaryThird U
    squareCore Y ≤ Subgroup.center Y ∧ ∀v:squareCore Y,v*v=1 := by
  dsimp only
  let π := QuotientGroup.mk' (binaryThird U)
  have hπ := QuotientGroup.mk'_surjective (binaryThird U)
  have lift (v : squareCore (U ⧸ binaryThird U)) : ∃u:squareCore U, π u.val=v.val := by
    have h : v.val ∈ (squareCore U).map π := (CentralKernelCount.squareCore_map π hπ).ge v.property
    obtain ⟨y,hy,he⟩ := h
    exact ⟨⟨y,hy⟩,he⟩
  constructor
  · intro v hv
    obtain ⟨u,hu⟩ := lift ⟨v,hv⟩
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨w,rfl⟩ := hπ y
    change π w * v = v * π w
    rw [←show π u.val=v from hu]
    apply Eq.symm
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [←map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure (.inr ⟨(u,w),rfl⟩))
  · intro v
    obtain ⟨u,hu⟩ := lift v
    apply Subtype.ext
    change v.val*v.val=1
    rw [←hu,←map_mul]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure (.inl ⟨u,rfl⟩))
end Erdos1160.CentralLifts.Survival
end

/- NucleusDescendants -/
section
namespace Erdos1160.CentralLifts.Survival
open Erdos1160.DeepJacobi Erdos1160Growth.LowerTriangularUpper
open scoped commutatorElement
variable {d m : ℕ} {Q : Type} [Group Q] [Finite Q]
lemma binaryThird_map_eq {G H : Type*} [Group G] [Group H] (f : G →* H) (hf : Function.Surjective f) :
    (binaryThird G).map f=binaryThird H := by
  apply le_antisymm (binaryThird_map f hf)
  have lift (w : squareCore H) : ∃u:squareCore G,f u.val=w.val := by
    obtain ⟨x,hx,e⟩ := (CentralKernelCount.squareCore_map f hf).ge w.property
    exact ⟨⟨x,hx⟩,e⟩
  apply (Subgroup.closure_le _).mpr
  rintro _ (⟨u,rfl⟩|⟨⟨u,x⟩,rfl⟩)
  · obtain ⟨w,hw⟩ := lift u
    exact ⟨w.val*w.val,Subgroup.subset_closure (.inl ⟨w,rfl⟩),by rw [map_mul,hw]⟩
  · obtain ⟨v,rfl⟩ := hf x
    obtain ⟨w,hw⟩ := lift u
    exact ⟨⁅w.val,v⁆,Subgroup.subset_closure (.inr ⟨(w,v),rfl⟩),by rw [map_commutatorElement,hw]⟩
lemma binaryThird_le_squares (Y : Type*) [Group Y] : binaryThird Y ≤ squareCore Y := by
  apply (Subgroup.closure_le _).mpr
  rintro _ (⟨u,rfl⟩|⟨⟨u,x⟩,rfl⟩)
  · exact (squareCore Y).mul_mem u.property u.property
  · exact derived_le_squares Y (secondBracket u.val x).property
end Erdos1160.CentralLifts.Survival
end

/- ExtensionClasses -/
section
namespace BinaryFactor
open CategoryTheory
end BinaryFactor
end

/- TreeMoments -/
section
namespace Erdos1160.DescendantTree
end Erdos1160.DescendantTree
end

/- ActualTree -/
section
namespace Erdos1160.DescendantTree.Actual
open CategoryTheory BinaryFactor BinaryFactor.Cocycle BinaryFactor.Elementary
open Erdos1160.DeepJacobi Erdos1160.CentralLifts Erdos1160.CentralLifts.Survival
structure Vertex (Q : Type) [Group Q] (m : ℕ) where
  group : FiniteGrp.{0}
  overData : group →* Q
  onto : Function.Surjective overData
  deep : overData.ker ≤ binaryThird group
  depth : ℕ
  size : Nat.card group=2^(m+depth)
  gain : ℕ
  exceptional : Bool
variable {Q : Type} [Group Q] {m : ℕ}
end Erdos1160.DescendantTree.Actual
end

/- MinimalCharacters -/
section
namespace Erdos1160.CentralLifts.Survival
open Erdos1160Growth.LowerTriangularUpper
end Erdos1160.CentralLifts.Survival
end

/- FrattiniTransgression -/
section
namespace Erdos1160.CentralLifts.Survival
open Erdos1160.DeepJacobi (C₂ binaryThird)
open Erdos1160Growth.LowerTriangularUpper
open BinaryFactor
open scoped commutatorElement
variable {Y V : Type} [Group Y] [Group V] (p : Y →* V) (hk : p.ker = squareCore Y)
end Erdos1160.CentralLifts.Survival
end

/- InflationTransgression -/
section
namespace Erdos1160.CentralLifts.Survival
open BinaryFactor
open Erdos1160.DeepJacobi (C₂)
variable {Y V : Type} [Group Y] [Group V] (p : Y →* V)
structure NormSection where
  s : V → Y
  one : s 1=1
  right : ∀x,p (s x)=x
variable {p} (S : NormSection p)
variable (a : Additive (RelCharacters p))
end Erdos1160.CentralLifts.Survival
end

/- OrbitMargins -/
section
namespace OrbitUp
abbrev slotsN (d : ℕ) := d + d*(d-1)/2
theorem twice_slots (d : ℕ) : 2*slotsN d = d^2+d := by
  cases d with
  | zero => decide
  | succ n =>
    have he : 2*((n+1)*n/2)=(n+1)*n := by
      rcases Nat.even_or_odd n with ⟨k,h⟩ | ⟨k,h⟩
      · have h' : (n+1)*n=2*((n+1)*k) := by rw [h];ring
        rw [h',Nat.mul_div_cancel_left _ (by decide)]
      · have h' : (n+1)*n=2*((k+1)*n) := by rw [h];ring
        rw [h',Nat.mul_div_cancel_left _ (by decide)]
    dsimp only [slotsN]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at *
    nlinarith only [he]
end OrbitUp
end

/- AllowableDimension -/
section
namespace Erdos1160.CentralLifts.Survival
open BinaryFactor Erdos1160Growth.LowerTriangularUpper
open Erdos1160.DeepJacobi (binaryThird)
end Erdos1160.CentralLifts.Survival
end

/- SuXia53 -/
section
namespace BinaryFactor.Elementary
open Cocycle
variable {Y : Type} [Group Y] [Finite Y]
end BinaryFactor.Elementary
end

/- ActualNodes -/
section
namespace Erdos1160.DescendantTree.Actual
open CategoryTheory BinaryFactor BinaryFactor.Cocycle BinaryFactor.Elementary
open Erdos1160.DeepJacobi (binaryThird binaryThird_map)
open Erdos1160.CentralLifts Erdos1160.CentralLifts.Survival
open Erdos1160Growth.LowerTriangularUpper
variable {Q : Type} [Group Q] {m d s : ℕ}
instance finite_h₂ (G : Type*) [Group G] [Finite G] : Finite (H₂ G) :=
  Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
end Erdos1160.DescendantTree.Actual
end

/- BitLifts -/
section
namespace Erdos1160.CentralLifts.Survival
open BinaryFactor BinaryFactor.Cocycle
open Erdos1160Growth.LowerTriangularUpper
open Erdos1160.DeepJacobi (binaryThird)
variable {Y V : Type} [Group Y] [Group V] (p : Y→*V) (c : Cocycle Y)
end Erdos1160.CentralLifts.Survival
end

/- BitKeyDetection -/
section
namespace Erdos1160.CentralLifts.Survival
open BinaryFactor Erdos1160Growth.LowerTriangularUpper
open Erdos1160.DeepJacobi (binaryThird)
variable {E Y V : Type} [Group E] [Group Y] [Group V]
end Erdos1160.CentralLifts.Survival
end

/- AllowableBit -/
section
namespace Erdos1160.CentralLifts.Survival
open BinaryFactor BinaryFactor.Cocycle
open Erdos1160Growth.LowerTriangularUpper
open Erdos1160.DeepJacobi (binaryThird)
variable {Y V : Type} [Group Y] [Group V] [Finite Y]
end Erdos1160.CentralLifts.Survival
end

/- TreeTails -/
section
namespace Erdos1160.DescendantTree
def tail {X : Type*} (S : Finset X) (a : X → ℕ) (j : ℕ) := (S.filter (fun x => j ≤ a x)).card
end Erdos1160.DescendantTree
end

/- GaussianTails -/
section
namespace Erdos1160.DescendantTree
end Erdos1160.DescendantTree
end

/- DescendantTreeBound -/
section
namespace Erdos1160.DescendantTree
end Erdos1160.DescendantTree
end

/- ActualTails -/
section
namespace Erdos1160.DescendantTree.Actual
open BinaryFactor BinaryFactor.Cocycle BinaryFactor.Elementary CategoryTheory
open Erdos1160.DeepJacobi (binaryThird)
open Erdos1160.CentralLifts Erdos1160.CentralLifts.Survival Erdos1160Growth.LowerTriangularUpper
structure Root (d s : ℕ) where
  group : FiniteGrp.{0}
  size : Nat.card group=2^(d+s)
  elementary : group →* Vectors d
  onto : Function.Surjective elementary
  ker_eq : elementary.ker=squareCore group
  deep_trivial : binaryThird group=⊥
  width : Nat.card (squareCore group)=2^s
variable {d s : ℕ} (R : Root d s)
end Erdos1160.DescendantTree.Actual
end

/- SubgroupCriterion -/
section
namespace BinaryCapacity
open Erdos1160.DeepJacobi Erdos1160.CentralLifts Erdos1160.CentralLifts.Survival
open Erdos1160Growth.LowerTriangularUpper CentralKernelCount
open scoped commutatorElement
end BinaryCapacity
end

/- ThirdCriterion -/
section
namespace BinaryCapacity
open Erdos1160.DeepJacobi Erdos1160.CentralLifts Erdos1160.CentralLifts.Survival
open Erdos1160Growth.LowerTriangularUpper
open scoped commutatorElement
end BinaryCapacity
end

/- PullThird -/
section
namespace BinaryCapacity
open Erdos1160.DeepJacobi Erdos1160.CentralLifts.Survival Erdos1160Growth.LowerTriangularUpper CentralKernelCount
open BinaryFactor BinaryFactor.Cocycle
end BinaryCapacity
end

/- BracketGenerators -/
section
namespace Erdos1160.DeepJacobi
open scoped commutatorElement
end Erdos1160.DeepJacobi
end

/- ElementaryKernel -/
section
namespace Erdos1160.ChiefFactors
end Erdos1160.ChiefFactors
end

/- SmallSubgroup -/
section
namespace Erdos1160.CohomCapacity
open Erdos1160.DeepJacobi Erdos1160Growth.LowerTriangularUpper
end Erdos1160.CohomCapacity
end

/- RestrictDimension -/
section
namespace BinaryCapacity
open Erdos1160.DeepJacobi (binaryThird)
open Erdos1160.CentralLifts.Survival Erdos1160Growth.LowerTriangularUpper
open BinaryFactor BinaryFactor.Cocycle BinaryFactor.Elementary
open CentralKernelCount
end BinaryCapacity
end

/- UnrestrictedCapacity -/
section
namespace BinaryCapacity
open Erdos1160.DeepJacobi (binaryThird)
open Erdos1160.CentralLifts.Survival Erdos1160Growth.LowerTriangularUpper
open BinaryFactor BinaryFactor.Elementary
end BinaryCapacity
end

/- ChartSize -/
section
namespace Erdos1160.DeepJacobi
lemma double_pairs (d : ℕ) : 2*(d*(d-1)/2) = d*(d-1) := by
  rw [mul_comm 2,Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self d)]
end Erdos1160.DeepJacobi
end

/- JointOrbit -/
section
namespace Erdos1160Growth.LowerTriangularUpper
open CategoryTheory
variable {d s : ℕ}
def diagonalQ (B : V d →+ V d →+ V s) : OrbitUp.Q d s :=
  LinearMap.BilinMap.toQuadraticMap
    (((AddMonoidHom.toZModLinearMapEquiv 2).toAddMonoidHom.comp B).toZModLinearMap 2)
def pushB (g : OrbitUp.Change d s) (B : V d →+ V d →+ V s) : V d →+ V d →+ V s where
  toFun x := g.2.toAddMonoidHom.comp ((B (g.1.symm x)).comp g.1.symm.toAddMonoidHom)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
def pushIso (g : OrbitUp.Change d s) (B : V d →+ V d →+ V s) :
    BilinearExtension B ≃* BilinearExtension (pushB g B) where
  toFun x := ⟨g.1 x.base, g.2 x.fiber⟩
  invFun x := ⟨g.1.symm x.base, g.2.symm x.fiber⟩
  left_inv _ := by apply BilinearExtension.ext <;> simp
  right_inv _ := by apply BilinearExtension.ext <;> simp
  map_mul' x y := by
    apply BilinearExtension.ext
    · exact map_add _ _ _
    · change g.2 (x.fiber+y.fiber+B x.base y.base) =
        g.2 x.fiber + g.2 y.fiber + g.2 (B (g.1.symm (g.1 x.base)) (g.1.symm (g.1 y.base)))
      simp
lemma normalizedArray_eq {B C : V d →+ V d →+ V s} (h : ∀ x, B x x = C x x) :
    lowerArray B + upperArray B = lowerArray C + upperArray C := by
  funext l
  rcases l with ⟨i,j⟩ | i
  · let k : Fin d := ⟨j.val, j.isLt.trans i.isLt⟩
    have hk : k < i := j.isLt
    change B (bit i) (bit k) + (if i = k then 0 else B (bit k) (bit i)) =
      C (bit i) (bit k) + (if i = k then 0 else C (bit k) (bit i))
    simp only [if_neg (ne_of_gt hk)]
    have H := h (bit i + bit k)
    simp only [map_add,AddMonoidHom.add_apply] at H
    rw [h (bit i),h (bit k)] at H
    apply add_left_cancel (a := C (bit i) (bit i) + C (bit k) (bit k))
    convert H using 1 <;> abel
  · change B (bit i) (bit i) + (if i=i then 0 else _) =
      C (bit i) (bit i) + (if i=i then 0 else _)
    simpa using h (bit i)
noncomputable def diagonalIso {B C : V d →+ V d →+ V s} (h : ∀ x, B x x = C x x) :
    BilinearExtension B ≃* BilinearExtension C := by
  have he := normalizedArray_eq h
  let e := allBilinear_normal B
  rw [he] at e
  exact e.trans (allBilinear_normal C).symm
end Erdos1160Growth.LowerTriangularUpper
end

/- FreeBinaryRoot -/
section
namespace Erdos1160.CentralLifts.Survival
open Erdos1160Growth Erdos1160Growth.LowerTriangularUpper Erdos1160.DeepJacobi
open scoped commutatorElement
private lemma slot_card (d : ℕ) : Fintype.card (Slot d)=d*(d+1)/2 := by
  classical
  change Fintype.card (((i : Fin d) × Fin i.val) ⊕ Fin d)=_
  rw [Fintype.card_sum,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i) d,Finset.sum_range_id]
  have h := Erdos1160.DeepJacobi.double_pairs d
  cases d with
  | zero => decide
  | succ n =>
    simp only [Nat.add_sub_cancel] at h ⊢
    have h' := Erdos1160.DeepJacobi.double_pairs (n+2)
    have : n+2-1=n+1 := by omega
    rw [this,Nat.mul_comm (n+2) (n+1)] at h'
    change (n+1)*n/2+(n+1)=(n+1)*(n+2)/2
    nlinarith only [h,h']
private noncomputable def slots (d : ℕ) : Slot d ≃ Fin (d*(d+1)/2) :=
  Fintype.equivFinOfCardEq (slot_card d)
variable (d : ℕ)
end Erdos1160.CentralLifts.Survival
end

/- ClassTwoCoverSize -/
section
namespace Erdos1160.DeepJacobi
open scoped commutatorElement
end Erdos1160.DeepJacobi
end

/- SpecialCoverSize -/
section
namespace Erdos1160.DeepJacobi
open scoped commutatorElement
end Erdos1160.DeepJacobi
end

/- CohomologyMultiplicator -/
section
namespace Erdos1160.CentralLifts.Survival
open BinaryFactor
open Erdos1160.DeepJacobi (C₂)
variable {d : ℕ} {Q : Type} [Group Q]
variable (π : FreeGroup (Fin d) →* Q)
end Erdos1160.CentralLifts.Survival
end

/- ExactRootInequality -/
section
namespace Erdos1160.CentralLifts.Survival
open Erdos1160.DeepJacobi Erdos1160Growth.LowerTriangularUpper
variable {d s m : ℕ} {Q : Type} [Group Q] [Finite Q]
end Erdos1160.CentralLifts.Survival
end

/- MultiplicatorGrowth -/
section
namespace Erdos1160.CentralLifts.Survival
open Erdos1160.DeepJacobi (C₂)
variable {d r m : ℕ} {Q : Type} [Group Q] [Finite Q]
def extensionKer (π : FreeGroup (Fin d) →* Q) (a : RelCharacters π) : Subgroup (FreeGroup (Fin d)) :=
  a.val.ker.map π.ker.subtype
instance (π : FreeGroup (Fin d) →* Q) (a : RelCharacters π) : (extensionKer π a).Normal where
  conj_mem := by
    rintro _ ⟨w,hw,rfl⟩ g
    exact ⟨conjugateRelation π g w,(a.property g w).trans hw,rfl⟩
end Erdos1160.CentralLifts.Survival
end

/- TransgressionEquality -/
section
namespace Erdos1160.CentralLifts.Survival
open BinaryFactor
open Erdos1160.DeepJacobi (C₂)
variable {d m : ℕ} {Q : Type} [Group Q] [Finite Q]
end Erdos1160.CentralLifts.Survival
end

/- FreeRootQuotient -/
section
namespace Erdos1160.CentralLifts.Survival
open Erdos1160Growth Erdos1160Growth.LowerTriangularUpper Erdos1160.DeepJacobi
variable {d m : ℕ} {Q : Type} [Group Q] [Finite Q]
end Erdos1160.CentralLifts.Survival
end

/- StripOptimization -/
section
namespace Erdos1160.DescendantTree
end Erdos1160.DescendantTree
end

/- Actual56 -/
section
namespace Erdos1160.DescendantTree.Actual
open BinaryFactor BinaryFactor.Cocycle BinaryFactor.Elementary CategoryTheory
open Erdos1160.DeepJacobi (binaryThird binaryThird_map)
open Erdos1160.CentralLifts Erdos1160.CentralLifts.Survival Erdos1160Growth.LowerTriangularUpper
variable {d s : ℕ} (R : Root d s)
end Erdos1160.DescendantTree.Actual
end

/- ActualSmall -/
section
namespace Erdos1160.DescendantTree.Actual
open BinaryFactor BinaryFactor.Cocycle BinaryFactor.Elementary CategoryTheory
open Erdos1160.DeepJacobi (binaryThird)
open Erdos1160.CentralLifts Erdos1160.CentralLifts.Survival Erdos1160Growth.LowerTriangularUpper
open scoped commutatorElement
end Erdos1160.DescendantTree.Actual
end

/- BoundedWidthPopulation -/
section
namespace Erdos1160.DescendantTree.Actual
open CategoryTheory
open Erdos1160.DeepJacobi (binaryThird)
open Erdos1160Growth.LowerTriangularUpper (squareCore)
open Erdos1160.CentralLifts.Survival (binaryThird_le_squares)
end Erdos1160.DescendantTree.Actual
end

/- KernelAutomorphisms -/
section
namespace Erdos1160.KernelAutomorphisms
def quotientAction {G : Type*} [Group G] (N : Subgroup G) [N.Characteristic] :
    MulAut G →* MulAut (G ⧸ N) where
  toFun e := QuotientGroup.congr N N e (Subgroup.characteristic_iff_map_eq.mp inferInstance e)
  map_one' := by apply MulEquiv.ext; rintro ⟨x⟩; rfl
  map_mul' _ _ := by apply MulEquiv.ext; rintro ⟨x⟩; rfl
end Erdos1160.KernelAutomorphisms
end

/- FrattiniKernel -/
section
namespace Erdos1160.KernelAutomorphisms
variable {G : Type*} [Group G] {d : ℕ}
abbrev FrattiniKernel (G : Type*) [Group G] := (quotientAction (frattini G)).ker
def GeneratingLifts (g : Fin d → G) := {x : Fin d → G // ∀ i,
  QuotientGroup.mk' (frattini G) (x i) = QuotientGroup.mk' (frattini G) (g i)}
private def liftCoord (g : Fin d → G) : GeneratingLifts g ≃ (Fin d → frattini G) where
  toFun x i := ⟨(g i)⁻¹*(x.val i), (QuotientGroup.eq_one_iff _).mp (by
    change QuotientGroup.mk' (frattini G) _ = 1
    rw [map_mul,map_inv,x.property,inv_mul_cancel])⟩
  invFun w := ⟨fun i => g i*w i,fun i => by simp⟩
  left_inv x := Subtype.ext (funext (fun i => mul_inv_cancel_left _ _))
  right_inv w := funext (fun i => Subtype.ext (inv_mul_cancel_left _ _))
theorem generating_lifts_generate [Finite G] (g : Fin d → G)
    (hg : Subgroup.closure (Set.range g) = ⊤) (x : GeneratingLifts g) :
    Subgroup.closure (Set.range x.val) = ⊤ := by
  apply frattini_nongenerating
  apply top_unique
  rw [← hg]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,rfl⟩
  have hm : (x.val i)⁻¹*g i ∈ frattini G := (QuotientGroup.eq_one_iff _).mp (by
    change QuotientGroup.mk' (frattini G) _ = 1
    rw [map_mul,map_inv,x.property,inv_mul_cancel])
  have hl : x.val i ∈ Subgroup.closure (Set.range x.val) := Subgroup.subset_closure ⟨i,rfl⟩
  let H := Subgroup.closure (Set.range x.val)
  have he := (H ⊔ frattini G).mul_mem ((show H ≤ H ⊔ frattini G from le_sup_left) hl)
    ((show frattini G ≤ H ⊔ frattini G from le_sup_right) hm)
  simpa using he
private instance liftAction (g : Fin d → G) : MulAction (FrattiniKernel G) (GeneratingLifts g) where
  smul a x := ⟨fun i => a.val (x.val i),fun i => by
    have ha : quotientAction (frattini G) a.val = 1 := a.property
    have he := DFunLike.congr_fun ha (QuotientGroup.mk' (frattini G) (x.val i))
    exact he.trans (x.property i)⟩
  one_smul x := rfl
  mul_smul a b x := rfl
theorem frattini_kernel_card_dvd [Finite G] (g : Fin d → G)
    (hg : Subgroup.closure (Set.range g) = ⊤) :
    Nat.card (FrattiniKernel G) ∣ (Nat.card (frattini G))^d := by
  classical
  let X := GeneratingLifts g
  let A := FrattiniKernel G
  let _ : Finite X := Finite.of_equiv _ (liftCoord g).symm
  have hi (x : X) : Function.Injective (fun a : A => a • x) := by
    intro a b he
    apply Subtype.ext
    apply MulEquiv.toMonoidHom_injective
    apply MonoidHom.eq_of_eqOn_dense (generating_lifts_generate g hg x)
    rintro _ ⟨i,rfl⟩
    exact congrFun (congrArg Subtype.val he) i
  have hc (x : X) : Nat.card A = Nat.card (MulAction.orbit A x) := by
    let f (a : A) : MulAction.orbit A x := ⟨a • x, ⟨a,rfl⟩⟩
    have onto : Function.Surjective f := by
      rintro ⟨y,⟨a,rfl⟩⟩
      exact ⟨a,rfl⟩
    exact Nat.card_congr (Equiv.ofBijective f ⟨fun _ _ h => hi x (congrArg Subtype.val h),onto⟩)
  have hcard : Nat.card X = (Nat.card (frattini G))^d := by
    rw [Nat.card_congr (liftCoord g),Nat.card_fun,Nat.card_fin]
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient A X)
  rw [← hcard,Nat.card_congr (MulAction.selfEquivSigmaOrbits A X),Nat.card_sigma]
  apply Finset.dvd_sum
  intro q _
  exact dvd_of_eq (hc q.out)
end Erdos1160.KernelAutomorphisms
end

/- SmallGenerators -/
section
namespace Erdos1160Enumeration
variable {G : Type*} [Group G] [Finite G]
private theorem double_card_le {H K : Subgroup G} (h : H < K) :
    2 * Nat.card H ≤ Nat.card K := by
  have hc : Nat.card H < Nat.card K := by
    change Nat.card (H : Set G) < Nat.card (K : Set G)
    simpa only [Nat.card_coe_set_eq] using
      (Set.ncard_lt_ncard (show (H : Set G) ⊂ (K : Set G) from h))
  obtain ⟨q, hq⟩ := Subgroup.card_dvd_of_le h.le
  have htwo : 2 ≤ q := by
    by_contra! hx
    have : q = 0 ∨ q = 1 := by omega
    rcases this with rfl | rfl <;> simp_all
  simpa [hq, Nat.mul_comm] using Nat.mul_le_mul_left (Nat.card H) htwo
private theorem compressed_generators (s : Finset G) :
    ∃ t : Finset G, Subgroup.closure (s : Set G) = Subgroup.closure (t : Set G) ∧
      2 ^ t.card ≤ Nat.card (Subgroup.closure (t : Set G)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨∅, rfl, ?_⟩
    simpa using Nat.card_pos (α := ↥(Subgroup.closure ((∅ : Finset G) : Set G)))
  | @insert x s hx ih =>
    obtain ⟨t, hst, ht⟩ := ih
    have hnew : Subgroup.closure ((insert x s : Finset G) : Set G) =
        Subgroup.closure ((insert x t : Finset G) : Set G) := by
      simp only [Finset.coe_insert, Set.insert_eq, Subgroup.closure_union, hst]
    by_cases hmem : x ∈ Subgroup.closure (t : Set G)
    · refine ⟨t, hnew.trans ?_, ht⟩
      apply le_antisymm
      · apply (Subgroup.closure_le _).mpr
        rw [Finset.coe_insert]
        exact Set.insert_subset hmem Subgroup.subset_closure
      · exact Subgroup.closure_mono (by simp)
    · have hlt : Subgroup.closure (t : Set G) <
          Subgroup.closure ((insert x t : Finset G) : Set G) := by
        apply lt_of_le_of_ne (Subgroup.closure_mono (by simp))
        intro he
        apply hmem
        rw [he]
        exact Subgroup.subset_closure (by simp)
      have hout : x ∉ t := fun hx => hmem (Subgroup.subset_closure hx)
      refine ⟨insert x t, hnew, ?_⟩
      rw [Finset.card_insert_of_notMem hout, pow_succ, Nat.mul_comm]
      exact (Nat.mul_le_mul_left 2 ht).trans (double_card_le hlt)
theorem exists_generating_tuple (G : Type*) [Group G] [Finite G] {m : ℕ}
    (hcard : Nat.card G ≤ 2^m) :
    ∃ f : Fin m → G, Subgroup.closure (Set.range f) = ⊤ := by
  classical
  letI := Fintype.ofFinite G
  obtain ⟨s, hgen, hs⟩ := compressed_generators (Finset.univ : Finset G)
  have hs' : Subgroup.closure (s : Set G) = ⊤ := by simpa using hgen.symm
  have hsize : s.card ≤ m := (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp <|
    hs.trans <| (Nat.card_le_card_of_injective _ Subtype.val_injective).trans hcard
  let f (i : Fin m) : G := if hi : i.val < s.card then
    (s.equivFin.symm ⟨i.val, hi⟩ : s).val else 1
  refine ⟨f, top_unique ?_⟩
  rw [← hs']
  apply Subgroup.closure_mono
  intro x hx
  let i := s.equivFin ⟨x, hx⟩
  refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hsize⟩, ?_⟩
  dsimp only [f]
  rw [dif_pos i.isLt]
  exact congrArg Subtype.val (s.equivFin.symm_apply_apply ⟨x, hx⟩)
end Erdos1160Enumeration
end

/- TwoValuation -/
section
namespace Erdos1160.KernelAutomorphisms
open Matrix
theorem frattini_has_rank_tuple {G : Type*} [Group G] [Finite G] {r : ℕ}
    (hq : (frattini G).index=2^r) : ∃ g : Fin r → G, Subgroup.closure (Set.range g)=⊤ := by
  let N := frattini G
  let π := QuotientGroup.mk' N
  obtain ⟨v,hv⟩ := Erdos1160Enumeration.exists_generating_tuple (G ⧸ N) (show Nat.card (G ⧸ N) ≤ 2^r from hq.le)
  choose g hg using fun i => QuotientGroup.mk'_surjective N (v i)
  refine ⟨g,frattini_nongenerating ?_⟩
  let D := Subgroup.closure (Set.range g)
  have hmap : D.map π = ⊤ := by
    change (Subgroup.closure (Set.range g)).map π = ⊤
    rw [MonoidHom.map_closure,←Set.range_comp]
    have he : π ∘ g = v := funext hg
    rwa [he]
  apply top_unique
  intro x _
  obtain ⟨y,hy,hxy⟩ := (show π x ∈ D.map π by rw [hmap]; trivial)
  have hn : y⁻¹*x ∈ N := (QuotientGroup.eq_one_iff _).mp (by
    change π _ = 1
    rw [map_mul,map_inv,hxy,inv_mul_cancel])
  have h := (D ⊔ N).mul_mem ((show D ≤ D ⊔ N from le_sup_left) hy)
    ((show N ≤ D ⊔ N from le_sup_right) hn)
  simpa using h
end Erdos1160.KernelAutomorphisms
end

/- MomentAutomorphisms25 -/
section
namespace Erdos1160.Paper85
open Erdos1160.DeepJacobi (binaryThird)
open Erdos1160.KernelAutomorphisms OrbitUp
private def linearAction {X : Type} [Group X] {d : ℕ}
    (v : X ≃* Multiplicative (V d)) (u : MulAut X) : L d :=
  let f : V d ≃+ V d := MulEquiv.toAdditive (v.symm.trans (u.trans v))
  { f with map_smul' := ZMod.map_smul f.toAddMonoidHom }
private theorem linearAction_coord {X : Type} [Group X] {d : ℕ}
    (v : X ≃* Multiplicative (V d)) (u : MulAut X) (x : X) :
    linearAction v u ((v x).toAdd) = (v (u x)).toAdd := by
  change (v (u (v.symm (v x)))).toAdd = _
  rw [v.symm_apply_apply]
private theorem linearAction_inj {X : Type} [Group X] {d : ℕ}
    (v : X ≃* Multiplicative (V d)) : Function.Injective (linearAction v) := by
  intro x y he
  apply MulEquiv.ext
  intro z
  apply v.injective
  exact congrArg Multiplicative.ofAdd ((linearAction_coord v x z).symm.trans
    ((DFunLike.congr_fun he _).trans (linearAction_coord v y z)))
variable {P : Type} [Group P] [Finite P] {d s : ℕ}
theorem automorphism_stabilizer_25
    (v : P ⧸ frattini P ≃* Multiplicative (V d))
    (w : frattini (P ⧸ binaryThird P) ≃* Multiplicative (V s)) (q : Q d s)
    (hsq : ∀ x : P, (w.symm (Multiplicative.ofAdd (q (v (QuotientGroup.mk' (frattini P) x)).toAdd)) : (P ⧸ binaryThird P))=
      (QuotientGroup.mk' (binaryThird P) x)^2) :
    Nat.card (MulAut P) ≤ Nat.card (MulAction.stabilizer (Change d s) q) * Nat.card (frattini P)^d := by
  classical
  let F := frattini P
  let f := quotientAction F
  let π := QuotientGroup.mk' F
  let ρ := QuotientGroup.mk' (binaryThird P)
  let base (x : P) := (v (π x)).toAdd
  have baseSurj : Function.Surjective base := fun x => by
    obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective F (v.symm (Multiplicative.ofAdd x))
    refine ⟨a,?_⟩
    exact congrArg (fun z => (v z).toAdd) ha |>.trans (congrArg Multiplicative.toAdd (v.apply_symm_apply _))
  let changes (u : MulAut P) : Change d s :=
    (linearAction v (f u),linearAction w (MulAut.characteristic (frattini (P ⧸ binaryThird P)) (quotientAction (binaryThird P) u)))
  have first (u : MulAut P) (x : P) : (changes u).1 (base x)=base (u x) := linearAction_coord v (f u) (π x)
  have inSt (u : MulAut P) : changes u ∈ MulAction.stabilizer (Change d s) q := by
    let k := quotientAction (binaryThird P) u
    let l := MulAut.characteristic (frattini (P ⧸ binaryThird P)) k
    have intertwine (x : P) : (changes u).2 (q (base x))=q (base (u x)) := by
      let z := w.symm (Multiplicative.ofAdd (q (base x)))
      have rz : (z : (P ⧸ binaryThird P))=(ρ x)^2 := hsq x
      have he : l z=w.symm (Multiplicative.ofAdd (q (base (u x)))) := by
        apply Subtype.ext
        change k (z : (P ⧸ binaryThird P))=_
        rw [rz,map_pow,hsq]
        rfl
      have conv := linearAction_coord w l z
      change linearAction w l (q (base x))=_
      dsimp only [z] at conv
      rw [w.apply_symm_apply] at conv
      exact conv.trans (congrArg (fun y => (w y).toAdd) he |>.trans (congrArg Multiplicative.toAdd (w.apply_symm_apply _)))
    rw [MulAction.mem_stabilizer_iff]
    apply QuadraticMap.ext
    intro t
    change (changes u).2 (q ((changes u).1.symm t)) = q t
    obtain ⟨x,hx⟩ := baseSurj ((changes u).1.symm t)
    have ht : (changes u).1 (base x)=t := by rw [hx,LinearEquiv.apply_symm_apply]
    rw [←hx,intertwine,←first,ht]
  choose pre hp using (f.rangeRestrict_surjective : Function.Surjective f.rangeRestrict)
  let encode (x : f.range) : MulAction.stabilizer (Change d s) q := ⟨changes (pre x),inSt _⟩
  have hi : Function.Injective encode := by
    intro x y he
    have eq : linearAction v (f (pre x))=linearAction v (f (pre y)) := congrArg (fun z => z.val.1) he
    have e₁ := congrArg Subtype.val (hp x)
    have e₂ := congrArg Subtype.val (hp y)
    exact Subtype.ext (e₁.symm.trans ((linearAction_inj v eq).trans e₂))
  have hr : F.index=2^d := by
    change Nat.card (P ⧸ frattini P)=_
    rw [Nat.card_congr v.toEquiv]
    change Nat.card (Fin d → ZMod 2) = _
    rw [Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card,ZMod.card]
  obtain ⟨g,hg⟩ := frattini_has_rank_tuple (G := P) hr
  have hc : Nat.card (MulAut P)=Nat.card f.range * Nat.card f.ker := by
    rw [←Subgroup.index_ker,Subgroup.index_mul_card]
  rw [hc]
  exact Nat.mul_le_mul (Nat.card_le_card_of_injective encode hi)
    (Nat.le_of_dvd (Nat.pow_pos Nat.card_pos) (frattini_kernel_card_dvd g hg))
end Erdos1160.Paper85
end

/- RootSquareCoordinates25 -/
section
namespace Erdos1160.Paper85
open Erdos1160.DeepJacobi (binaryThird)
open Erdos1160.CentralLifts.Survival (third_quot_squares binaryThird_le_squares)
open Erdos1160Growth.LowerTriangularUpper
open OrbitUp (Q)
variable {P : Type} [Group P] [Finite P]
private theorem quotient_base_equiv {m : ℕ} (hm : Nat.card P=2^m) :
    ∃ e : P ⧸ frattini P ≃* (P ⧸ binaryThird P) ⧸ frattini (P ⧸ binaryThird P), ∀ x : P,
      e (QuotientGroup.mk' (frattini P) x) =
      QuotientGroup.mk' (frattini (P ⧸ binaryThird P)) (QuotientGroup.mk' (binaryThird P) x) := by
  let π := QuotientGroup.mk' (binaryThird P)
  let φ := (QuotientGroup.mk' (frattini (P ⧸ binaryThird P))).comp π
  have hπ := QuotientGroup.mk'_surjective (binaryThird P)
  obtain ⟨b,hb⟩ := ((IsPGroup.of_card hm).to_quotient (binaryThird P)).exists_card_eq
  have hmF : (frattini P).map π=frattini (P ⧸ binaryThird P) := by
    rw [frattini_eq_squareCore hm,frattini_eq_squareCore hb]
    exact CentralKernelCount.squareCore_map π hπ
  have hk : π.ker ≤ frattini P := by
    rw [QuotientGroup.ker_mk',frattini_eq_squareCore hm]
    exact binaryThird_le_squares P
  have he : φ.ker=frattini P := by
    change (((QuotientGroup.mk' (frattini (P ⧸ binaryThird P))).comp π).ker)=_
    rw [←MonoidHom.comap_ker,QuotientGroup.ker_mk',←hmF,Subgroup.comap_map_eq_self hk]
  let e := (QuotientGroup.quotientMulEquivOfEq he.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ ((QuotientGroup.mk'_surjective _).comp hπ))
  refine ⟨e,fun x=>?_⟩
  rfl
theorem root_form_automorphism_model {m d s : ℕ} (hm : Nat.card P=2^m)
    (hd : (frattini P).index=2^d) (hs : Nat.card (frattini (P ⧸ binaryThird P))=2^s) :
    ∃ (q : Q d s) (v : P ⧸ frattini P ≃* Multiplicative (OrbitUp.V d))
        (w : frattini (P ⧸ binaryThird P) ≃* Multiplicative (OrbitUp.V s)),
      (∀x : P,(w.symm (Multiplicative.ofAdd (q (v (QuotientGroup.mk' (frattini P) x)).toAdd)) : (P ⧸ binaryThird P))=
        (QuotientGroup.mk' (binaryThird P) x)^2) ∧
      (∀ k : ℕ, Nat.card (MulAut P)^k ≤ 2^(k*d*(m-d))*
        Nat.card (MulAction.stabilizer (OrbitUp.Change d s) q)^k) ∧
      ∃ B : OrbitUp.V d →+ OrbitUp.V d →+ OrbitUp.V s, q=diagonalQ B ∧
        Nonempty (Erdos1160Growth.BilinearExtension B ≃* (P ⧸ binaryThird P)) := by
  classical
  obtain ⟨b,hb⟩ := ((IsPGroup.of_card hm).to_quotient (binaryThird P)).exists_card_eq
  have st := third_quot_squares P
  dsimp only at st
  rw [←frattini_eq_squareCore hb] at st
  obtain ⟨e,he⟩ := quotient_base_equiv hm
  obtain ⟨w⟩ := exist_elementary_coords st.2 hs
  have hidx : Nat.card ((P ⧸ binaryThird P) ⧸ frattini (P ⧸ binaryThird P))=2^d := (Nat.card_congr e.toEquiv).symm.trans hd
  have hz (x : (P ⧸ binaryThird P) ⧸ frattini (P ⧸ binaryThird P)) : x*x=1 := by
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (frattini (P ⧸ binaryThird P)) x
    rw [←map_mul]
    apply (QuotientGroup.eq_one_iff _).mpr
    rw [frattini_eq_squareCore hb]
    exact Subgroup.subset_closure ⟨y,rfl⟩
  obtain ⟨vQ⟩ := exist_elementary_coords hz hidx
  let v := e.trans vQ
  let S := dataOfSubgroup (frattini (P ⧸ binaryThird P)) st.1 w vQ
  obtain ⟨σ,B,hσ,hmul⟩ := S.exists_bilinear_section
  let q := diagonalQ B
  have hsq (x : P) : (w.symm (Multiplicative.ofAdd (q (v (QuotientGroup.mk' (frattini P) x)).toAdd)) : (P ⧸ binaryThird P))=
      (QuotientGroup.mk' (binaryThird P) x)^2 := by
    let z := QuotientGroup.mk' (binaryThird P) x
    have hb' : (v (QuotientGroup.mk' (frattini P) x)).toAdd = S.base z := by
      change (vQ (e _)).toAdd=_
      rw [he]; rfl
    rw [hb']
    change S.liftK (B (S.base z) (S.base z))=z^2
    obtain ⟨t,ht⟩ := S.section_decomp σ hσ z
    have hsq' : (S.liftK t * σ (S.base z))*(S.liftK t * σ (S.base z)) =
        S.liftK (B (S.base z) (S.base z)) := by
      rw [mul_assoc,(S.liftK_comm t (σ (S.base z))).symm.left_comm,←mul_assoc,←S.liftK_add,
        two_copies_zero,S.liftK_zero,one_mul,hmul,two_copies_zero,S.section_zero σ B hmul,mul_one]
    rwa [ht,←pow_two,eq_comm] at hsq'
  refine ⟨q,v,w,hsq,(fun k => ?_),B,rfl,⟨S.sectionEquiv σ B hσ hmul⟩⟩
  have h := automorphism_stabilizer_25 v w q hsq
  obtain ⟨sP,hsP⟩ := ((IsPGroup.of_card hm).to_subgroup (frattini P)).exists_card_eq
  have hc := (frattini P).index_mul_card
  rw [hd,hsP,hm,←pow_add] at hc
  have hds := Nat.pow_right_injective (by decide : 2 ≤ 2) hc
  have exp : sP=m-d := by omega
  rw [hsP,exp] at h
  calc
    _ ≤ (Nat.card (MulAction.stabilizer (OrbitUp.Change d s) q)*(2^(m-d))^d)^k := Nat.pow_le_pow_left h _
    _ = _ := by rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm];congr 2;ring
end Erdos1160.Paper85
end

/- StabilizerMoments33 -/
section
namespace Erdos1160.Paper85
open Finset Fintype
open scoped Classical
variable {G X : Type*} [Fintype G] [Fintype X]
noncomputable def stabilizing (fix : G → Finset X) (x : X) : Finset G := univ.filter (fun g=>x∈fix g)
noncomputable def commonFix {h : ℕ} (fix : G → Finset X) (t : Fin h → G) : Finset X :=
  univ.filter (fun x=>∀ i,x∈fix (t i))
theorem stabilizer_moment_expand (fix : G → Finset X) (h : ℕ) :
    (∑ x : X,(stabilizing fix x).card^h)=∑ t : Fin h → G,(commonFix fix t).card := by
  classical
  have row (x : X) : (stabilizing fix x).card^h=∑ t : Fin h → G, if ∀ i,x∈fix (t i) then 1 else 0 := by
    rw [←Fintype.card_piFinset_const]
    have he : Fintype.piFinset (fun _ : Fin h=>stabilizing fix x) =
        univ.filter (fun t : Fin h → G=>∀ i,x∈fix (t i)) := by ext t;simp [stabilizing]
    rw [he];simp
  simp_rw [row]
  rw [Finset.sum_comm]
  congr 1
  funext t
  simp [commonFix]
theorem stabilizer_moment_bounds (fix : G → Finset X) (h L H : ℕ) (Z B : Finset G)
    (hz : ∀ g∈Z,fix g=Finset.univ) (hL : ∀ g∉B,(fix g).card ≤ L)
    (hH : ∀ g∈B,g∉Z → (fix g).card ≤ H) :
    Fintype.card X*Z.card^h ≤ ∑ x : X,(stabilizing fix x).card^h ∧
    (∑ x : X,(stabilizing fix x).card^h) ≤
      Fintype.card X*Z.card^h + L*(Fintype.card G)^h + H*B.card^h := by
  classical
  constructor
  · calc
      _ = ∑ _x : X,Z.card^h := by simp
      _ ≤ _ := Finset.sum_le_sum (fun x _=>Nat.pow_le_pow_left (Finset.card_le_card (show Z⊆stabilizing fix x from
        fun g hg=>by simp [stabilizing,hz g hg])) _)
  rw [stabilizer_moment_expand]
  let T (s : Finset G) := Fintype.piFinset (fun _ : Fin h=>s)
  have ht (s : Finset G) : (T s).card=s.card^h := Fintype.card_piFinset_const _ _
  have sub (t : Fin h → G) (i : Fin h) : commonFix fix t⊆fix (t i) := fun x hx=>(Finset.mem_filter.mp hx).2 i
  have cap (t : Fin h → G) : (commonFix fix t).card ≤
      (if t∈T Z then Fintype.card X else 0)+L+(if t∈T B then H else 0) := by
    by_cases z : t∈T Z
    · have hx := Finset.card_le_univ (commonFix fix t)
      simp only [if_pos z]; omega
    by_cases b : t∈T B
    · have zz : ¬∀i,t i∈Z := by simpa [T] using z
      obtain ⟨i,hi⟩ := not_forall.mp zz
      have bb : ∀i,t i∈B := by simpa [T] using b
      simp only [if_pos b,if_neg z,zero_add]
      exact (Finset.card_le_card (sub t i)).trans ((hH _ (bb i) hi).trans (Nat.le_add_left ..))
    · have bb : ¬∀i,t i∈B := by simpa [T] using b
      obtain ⟨i,hi⟩ := not_forall.mp bb
      simpa only [if_neg z,if_neg b,zero_add,add_zero] using (Finset.card_le_card (sub t i)).trans (hL _ hi)
  apply (Finset.sum_le_sum (fun t _=>cap t)).trans_eq
  simp [Finset.sum_add_distrib, Finset.sum_ite_mem, ht, Nat.mul_comm]
theorem action_moment_bounds [Group G] [MulAction G X] (h L H : ℕ) (Z B : Finset G)
    (hz : ∀ g∈Z,∀ x : X,g • x=x)
    (hL : ∀ g∉B,(Finset.univ.filter (fun x : X=>g • x=x)).card ≤ L)
    (hH : ∀ g∈B,g∉Z → (Finset.univ.filter (fun x : X=>g • x=x)).card ≤ H) :
    Fintype.card X*Z.card^h ≤ ∑ x : X,Nat.card (MulAction.stabilizer G x)^h ∧
    (∑ x : X,Nat.card (MulAction.stabilizer G x)^h) ≤
      Fintype.card X*Z.card^h + L*(Fintype.card G)^h + H*B.card^h := by
  classical
  let fixes (g : G) := univ.filter (fun x : X=>g • x=x)
  have hc (x : X) : (stabilizing fixes x).card=Nat.card (MulAction.stabilizer G x) := by
    let e : ↥(stabilizing fixes x) ≃ MulAction.stabilizer G x :=
      Equiv.subtypeEquivRight (fun g=>by simp [stabilizing,fixes,MulAction.mem_stabilizer_iff])
    simpa using Nat.card_congr e
  simpa only [hc] using stabilizer_moment_bounds fixes h L H Z B
    (fun g hg=>by ext x;simp [fixes,hz g hg]) hL hH
theorem action_moment_scaled [Group G] [MulAction G X] (h u : ℕ) (hu : 0 < u) (B : Finset G)
    (hL : ∀ g∉B,(Finset.univ.filter (fun x : X=>g • x=x)).card*
      (Fintype.card G)^h*u ≤ Fintype.card X)
    (hH : ∀ g∈B,g≠1 → (Finset.univ.filter (fun x : X=>g • x=x)).card*
      B.card^h*u ≤ Fintype.card X) :
    (∑ x : X,Nat.card (MulAction.stabilizer G x)^h)*u ≤ Fintype.card X*(u+2) := by
  classical
  let F (g : G) := (Finset.univ.filter (fun x : X=>g • x=x)).card
  let L := (Finset.univ \ B).sup F
  let H := (B.erase 1).sup F
  have hl : L*(Fintype.card G)^h*u ≤ Fintype.card X := by
    apply Finset.sup_induction (p:=fun z=>z*(Fintype.card G)^h*u ≤ Fintype.card X) (s:=Finset.univ \ B) (f:=F)
    · simp
    · intro a ha b hb
      rcases le_total a b with h|h
      · simpa [sup_eq_right.mpr h] using hb
      · simpa [sup_eq_left.mpr h] using ha
    · intro g hg
      exact hL g (Finset.mem_sdiff.mp hg).2
  have hh : H*B.card^h*u ≤ Fintype.card X := by
    apply Finset.sup_induction (p:=fun z=>z*B.card^h*u ≤ Fintype.card X) (s:=B.erase 1) (f:=F)
    · simp
    · intro a ha b hb
      rcases le_total a b with h|h
      · simpa [sup_eq_right.mpr h] using hb
      · simpa [sup_eq_left.mpr h] using ha
    · intro g hg
      exact hH g (Finset.mem_of_mem_erase hg) (Finset.ne_of_mem_erase hg)
  have htop := (action_moment_bounds h L H ({1} : Finset G) B
    (fun g hg x=>by simp only [Finset.mem_singleton] at hg; simp [hg])
    (fun g hg=>Finset.le_sup (f:=F) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hg⟩))
    (fun g hg hn=>Finset.le_sup (f:=F) (Finset.mem_erase.mpr ⟨by simpa using hn,hg⟩))).2
  simp only [Finset.card_singleton,one_pow,mul_one] at htop
  have hm := Nat.mul_le_mul_right u htop
  rw [Nat.add_mul,Nat.add_mul] at hm
  nlinarith only [hm,hl,hh]
end Erdos1160.Paper85
end

/- TensorMomentMargins -/
section
namespace OrbitUp.Moment
abbrev divisor (A B h : ℕ) := 64*A*h*(B+1)+8
abbrev mass (h B : ℕ) := h*(1+B^2)+1
abbrev threshold (A B h : ℕ) := divisor A B h * (16*A*divisor A B h*mass h B + 8*mass h B + 8)
abbrev cut (d A B h : ℕ) := d/divisor A B h
abbrev saving (d A : ℕ) := d^2/(32*A)
abbrev nearExponent (d s A B h : ℕ) := h*(2*d*cut d A B h+2*s*cut d A B h)
abbrev farExponent (d s h : ℕ) := h*(d^2+s^2)
private theorem near_budget {d s A B h : ℕ} (hB : s ≤ B*d) :
    8*A*(nearExponent d s A B h + saving d A) ≤ d^2 := by
  let M := divisor A B h
  let R := cut d A B h
  have small : M*R ≤ d := Nat.mul_div_le ..
  have hmul := Nat.mul_le_mul_left (64*A*h*R) (Nat.add_le_add_left hB d)
  have cap := Nat.mul_le_mul_right d small
  have sav : 32*A*saving d A ≤ d^2 := Nat.mul_div_le _ _
  change 8*A*(h*(2*d*R+2*s*R)+saving d A) ≤ _
  dsimp only [M,divisor] at cap
  nlinarith only [hmul,cap,sav,Nat.zero_le (R*d)]
private theorem far_budget {d s h B A : ℕ} (hB : s ≤ B*d) :
    farExponent d s h+saving d A ≤ mass h B*d^2 := by
  have hb := Nat.mul_le_mul_left h (Nat.pow_le_pow_left hB 2)
  have hs := Nat.div_le_self (d^2) (32*A)
  dsimp only [farExponent,mass,saving]
  nlinarith only [hb,hs]
private theorem cut_bound (d A B h : ℕ) : 4*cut d A B h ≤ d := by
  exact (Nat.mul_le_mul_right _ (show 4 ≤ divisor A B h by dsimp [divisor];omega)).trans (Nat.mul_div_le ..)
private theorem fixed_big {d A B h f r : ℕ} (hr : r ≤ cut d A B h) (hf : r+f=d) (hd : 4 ≤ d) :
    d ≤ 2*(f-1) := by have := cut_bound d A B h;omega
theorem near_nontrivial_output {d s A B h f r : ℕ} (hA : 1 ≤ A) (hB : s ≤ B*d) (hd : 4 ≤ d)
    (hr : r ≤ cut d A B h) (hf : r+f=d) :
    nearExponent d s A B h+saving d A ≤ slotsN f := by
  have hb := near_budget (A:=A) (h:=h) hB
  have hf' : d ≤ 2*f := by have := fixed_big hr hf hd;omega
  have hh := (Nat.pow_le_pow_left hf' 2).trans (show (2*f)^2 ≤ 8*slotsN f by have := twice_slots f; nlinarith only [this])
  have ha := Nat.mul_le_mul_right (8*(nearExponent d s A B h+saving d A)) hA
  nlinarith only [hb,hh,ha]
theorem near_nontrivial_input {d s A B h f r : ℕ} (hA : 0 < A) (hlo : d ≤ A*s) (hB : s ≤ B*d) (hd : 4 ≤ d)
    (hr : r ≤ cut d A B h) (hf : r+f=d) :
    nearExponent d s A B h+saving d A ≤ s*(f-1) := by
  have hb := near_budget (A:=A) (h:=h) hB
  have hmul := Nat.mul_le_mul hlo (fixed_big hr hf hd)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 8*A by omega)
  nlinarith only [hmul,hb,Nat.zero_le (A*s*(f-1))]
private theorem cut_large {d A B h : ℕ} (hd : threshold A B h ≤ d) :
    16*A*divisor A B h*mass h B+8*mass h B+8 ≤ cut d A B h := by
  apply (Nat.le_div_iff_mul_le (by dsimp [divisor];omega)).mpr
  simpa only [threshold,Nat.mul_comm] using hd
theorem far_nontrivial_output {d s A B h f r u : ℕ} (hB : s ≤ B*d) (hd : threshold A B h ≤ d)
    (hr : r ≤ cut d A B h) (hf : r+f=d) (hu : cut d A B h < u) :
    farExponent d s h+saving d A ≤ u*slotsN f := by
  have dmin : 4 ≤ d := by have := cut_large hd;have := cut_bound d A B h;omega
  have df : d ≤ 2*f := by have := fixed_big hr hf dmin;omega
  have q := twice_slots f
  have sd : d^2 ≤ 8*slotsN f := by have hh := Nat.pow_le_pow_left df 2;nlinarith only [hh,q]
  have sl := Nat.mul_le_mul_left (mass h B) sd
  have big : 8*mass h B ≤ u := by have := cut_large hd;omega
  exact (far_budget hB).trans (sl.trans (by simpa only [←Nat.mul_assoc,Nat.mul_comm (mass h B) 8] using Nat.mul_le_mul_right (slotsN f) big))
theorem far_nontrivial_input {d s A B h r k : ℕ} (hlo : d ≤ A*s) (hB : s ≤ B*d)
    (hd : threshold A B h ≤ d) (hr : cut d A B h < r) (hk : r ≤ 2*k+2) :
    farExponent d s h+saving d A ≤ s*slotsN k := by
  let M := divisor A B h
  let C := mass h B
  have hi := cut_large hd
  have dM : d≤ M*r := (Nat.lt_mul_div_succ d (by dsimp [M,divisor];omega : 0 < M)).le.trans
    (Nat.mul_le_mul_left M (Nat.succ_le_of_lt hr))
  have kmin : 8*A*M*C ≤ k := by
    change 16*A*M*C+8*C+8 ≤ cut d A B h at hi
    rw [show 16*A*M*C=2*(8*A*M*C) by ring] at hi
    omega
  have kr : r ≤ 4*k := by omega
  have ds := (Nat.mul_le_mul_left M kr)
  have big := Nat.mul_le_mul_right (s*k) kmin
  have mult := Nat.mul_le_mul_left (2*C) (Nat.mul_le_mul hlo (dM.trans ds))
  have sqcost := Nat.mul_le_mul_left s (twice_slots k).symm.le
  apply (far_budget hB).trans
  change C*d^2 ≤ s*slotsN k
  nlinarith only [big,mult,sqcost,Nat.zero_le (s*k)]
end OrbitUp.Moment
end

/- FixedInput -/
section
namespace OrbitUp
theorem fixed_input_card {d s : ℕ} (a : L d) (b : L s) (hb : b ≠ 1) :
    let f := Module.finrank K (fixedSubspace a)
    Nat.card (mixedFix a b) * 2^(f+f*(f-1)/2) ≤ 2^(s*(d+d*(d-1)/2)) := by
  classical
  let f := Module.finrank K (fixedSubspace a)
  let e : fixedSubspace a ≃ₗ[K] V f := (Module.finBasis K _).equivFun
  let u : V f →ₗ[K] V d := (fixedSubspace a).subtype.comp e.symm.toLinearMap
  have au (x : V f) : a (u x) = u x := (mem_fixedSubspace a _).mp (e.symm x).property
  have injU : Function.Injective u := (fixedSubspace a).subtype_injective.comp e.symm.injective
  obtain ⟨c,cinv⟩ := u.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr injU)
  have cu (x : V f) : c (u x) = x := LinearMap.congr_fun cinv x
  obtain ⟨w,hw⟩ : ∃ w : V s, b w ≠ w := by
    by_contra! h
    exact hb (LinearEquiv.ext h)
  let line : V 1 →ₗ[K] V s := (LinearMap.id.smulRight w).comp (LinearMap.proj 0)
  let enc (p : mixedFix a b × Q f 1) : Q d s := p.1.val +
    line.compQuadraticMap (p.2.comp c)
  have delta (q : mixedFix a b) (t : Q f 1) (x : V f) :
      b (enc (q,t) (u x)) - enc (q,t) (u x) = t x 0 • (b w-w) := by
    change b (q.val (u x) + t (c (u x)) 0 • w) - (q.val (u x) + t (c (u x)) 0 • w) = _
    rw [cu,map_add,map_smul,q.property,au,smul_sub]
    abel
  have inj : Function.Injective enc := by
    rintro ⟨q,t⟩ ⟨r,v⟩ he
    have ht : t = v := by
      apply QuadraticMap.ext
      intro x
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      apply smul_left_injective K (sub_ne_zero.mpr hw)
      change (t x 0) • (b w - w) = (v x 0) • (b w - w)
      rw [←delta q t x,he,delta r v x]
    subst v
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    apply QuadraticMap.ext
    intro x
    apply add_right_cancel (b := line (t (c x)))
    exact congrArg (fun z : Q d s => z x) he
  have bd := Nat.card_le_card_of_injective enc inj
  rw [Nat.card_prod,card_forms_exact,card_forms_exact,one_mul] at bd
  exact bd
theorem rank_add_fixed {d : ℕ} (a : L d) :
    Module.finrank K (LinearMap.range (a.toLinearMap - LinearMap.id)) +
      Module.finrank K (fixedSubspace a) = d := by
  exact (a.toLinearMap - LinearMap.id).finrank_range_add_finrank_ker.trans (by simp [V])
end OrbitUp
end

/- Stratify -/
section
namespace OrbitUp
noncomputable abbrev rankChange {d : ℕ} (a : L d) := Module.finrank K (LinearMap.range (a.toLinearMap - LinearMap.id))
end OrbitUp
end

/- MoveRank -/
section
namespace OrbitUp
private theorem dimV (d : ℕ) : Module.finrank K (V d) = d := by
  simp [V]
private theorem cardW {d : ℕ} (W : Submodule K (V d)) :
    (W : Set (V d)).ncard = 2^Module.finrank K W := by
  classical
  let _ := Fintype.ofFinite W
  change Nat.card W = _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K), ZMod.card]
private theorem find_extra {d k : ℕ} (a : L d) (W : Submodule K (V d))
    (hW : Module.finrank K W ≤ 2*k)
    (high : 2*k+2 < Module.finrank K (LinearMap.range (a.toLinearMap-LinearMap.id))) :
    ∃ v : V d, v ∉ W ∧ a v ∉ W ∧ a v-v ∉ W := by
  classical
  let f := a.toLinearMap - LinearMap.id
  let T := W.comap f
  let U := W.comap a.toLinearMap
  have hr : Module.finrank K f.range ≤ d := f.range.finrank_le.trans_eq (dimV _)
  have hT : T ≠ ⊤ := by
    intro he
    have hle : f.range ≤ W := by
      rintro _ ⟨x,rfl⟩
      exact (show x ∈ T by rw [he]; trivial)
    have := Submodule.finrank_mono hle
    change 2*k+2 < Module.finrank K f.range at high
    omega
  have hTd := (Submodule.finrank_lt hT).trans_eq (dimV d)
  have hUd : Module.finrank K U ≤ 2*k := by
    let g : U →ₗ[K] W := (a.toLinearMap.comp U.subtype).codRestrict W (fun x => x.property)
    have hi : Function.Injective g := fun x y h => Subtype.ext (a.injective (congrArg Subtype.val h))
    exact (LinearMap.finrank_le_finrank_of_injective hi).trans hW
  change 2*k+2 < Module.finrank K f.range at high
  let n := d-3
  have hd : d = n+3 := by dsimp [n]; omega
  have hUW : 2*k ≤ n := by omega
  have hTn : Module.finrank K T ≤ n+2 := by omega
  by_contra! hen
  have hall : (Set.univ : Set (V d)) ⊆ (W : Set (V d)) ∪ U ∪ T := by
    intro v _
    by_cases h : v ∈ W
    · exact Or.inl (Or.inl h)
    by_cases h' : a v ∈ W
    · exact Or.inl (Or.inr h')
    exact Or.inr (hen v h h')
  have hu := Set.ncard_le_ncard hall
  have h1 := Set.ncard_union_le (W : Set (V d)) U
  have h2 := Set.ncard_union_le ((W : Set (V d)) ∪ U) T
  simp only [Set.ncard_univ, V,Nat.card_fun,Nat.card_fin,Nat.card_zmod] at hu
  rw [cardW,cardW] at h1
  rw [cardW] at h2
  have p1 := Nat.pow_le_pow_right (n := 2) (by decide) (hW.trans hUW)
  have p2 := Nat.pow_le_pow_right (n := 2) (by decide) (hUd.trans hUW)
  have p3 := Nat.pow_le_pow_right (n := 2) (by decide) hTn
  have hpow : 2^d = 2^n*8 := by rw [hd,Nat.pow_add]
  rw [hpow] at hu
  rw [Nat.pow_add] at p3
  have hp := Nat.two_pow_pos n
  omega
private def pairMap {k d : ℕ} (a : L d) (u : V k →ₗ[K] V d) :=
  u.coprod (a.toLinearMap.comp u)
private def prepend {k d : ℕ} (u : V k →ₗ[K] V d) (b : V d) : V (k+1) →ₗ[K] V d where
  toFun x := x 0 • b + u (Fin.tail x)
  map_add' x y := by
    change (x 0+y 0) • b + u (Fin.tail x + Fin.tail y) = _
    rw [add_smul,map_add]
    abel
  map_smul' z x := by
    change (z * x 0) • b + u (z • Fin.tail x) = z • (x 0 • b + u (Fin.tail x))
    rw [mul_smul,map_smul,smul_add]
private theorem extend_pair {k d : ℕ} (a : L d) (u : V k →ₗ[K] V d)
    (hu : (pairMap a u).ker = ⊥)
    (high : 2*k+2 < Module.finrank K (LinearMap.range (a.toLinearMap-LinearMap.id))) :
    ∃ u' : V (k+1) →ₗ[K] V d, (pairMap a u').ker = ⊥ := by
  let W := (pairMap a u).range
  have hd : Module.finrank K W ≤ 2*k := by
    simpa only [Module.finrank_prod,dimV,two_mul] using (pairMap a u).finrank_range_le
  obtain ⟨b,hb,ha,hab⟩ := find_extra a W hd high
  refine ⟨prepend u b,LinearMap.ker_eq_bot'.mpr ?_⟩
  rintro ⟨x,y⟩ h
  change (x 0 • b + u (Fin.tail x)) + a (y 0 • b + u (Fin.tail y)) = 0 at h
  rw [map_add,map_smul] at h
  have hout : x 0 • b + y 0 • a b ∈ W := by
    have he : x 0 • b + y 0 • a b = -((pairMap a u) (Fin.tail x, Fin.tail y)) := by
      change _ = -(u (Fin.tail x) + a (u (Fin.tail y)))
      apply eq_neg_of_add_eq_zero_left
      simpa only [add_assoc,add_left_comm,add_comm] using h
    rw [he]
    exact W.neg_mem ⟨_,rfl⟩
  have bits (z : K) : z=0 ∨ z=1 := (show ∀ w : K, w=0 ∨ w=1 by decide) z
  have hx : x 0 = 0 ∧ y 0 = 0 := by
    rcases bits (x 0) with hx|hx <;> rcases bits (y 0) with hy|hy
    · exact ⟨hx,hy⟩
    · exact False.elim (ha (by simpa [hx,hy] using hout))
    · exact False.elim (hb (by simpa [hx,hy] using hout))
    · apply False.elim (hab ?_)
      have hneg : -b=b := by
        funext i
        exact (show ∀ w : K, -w=w by decide) (b i)
      simpa [hx,hy,sub_eq_add_neg,hneg,add_comm] using hout
  simp [hx.1,hx.2] at h
  have ht : (Fin.tail x,Fin.tail y) = (0 : V k × V k) :=
    (LinearMap.ker_eq_bot'.mp hu) _ h
  apply Prod.ext
  · funext i
    exact Fin.cases hx.1 (congrFun (congrArg Prod.fst ht)) i
  · funext i
    exact Fin.cases hx.2 (congrFun (congrArg Prod.snd ht)) i
theorem exists_moves_rank {d : ℕ} (a : L d) : ∃ k,
    Module.finrank K (LinearMap.range (a.toLinearMap-LinearMap.id)) ≤ 2*k+2 ∧ Moves a k := by
  classical
  let P (k : ℕ) := ∃ u : V k →ₗ[K] V d, (pairMap a u).ker = ⊥
  have base : P 0 := ⟨0,LinearMap.ker_eq_bot'.mpr (fun x _ => Subsingleton.elim _ _)⟩
  let k := Nat.findGreatest P d
  obtain ⟨u,hu⟩ := Nat.findGreatest_spec (Nat.zero_le d) base
  refine ⟨k,?_,?_⟩
  · by_contra! h
    have hr := (LinearMap.range (a.toLinearMap-LinearMap.id)).finrank_le.trans_eq (dimV d)
    have hmax := Nat.findGreatest_is_greatest (P := P) (n := d) (k := k+1) (Nat.lt_succ_self _) (by omega)
    exact hmax (extend_pair a u hu h)
  · obtain ⟨g,hg⟩ := (pairMap a u).exists_leftInverse_of_injective hu
    refine ⟨u,(LinearMap.snd K (V k) (V k)).comp g,?_,?_⟩
    · intro x
      have h := congrArg Prod.snd (LinearMap.congr_fun hg (x,0))
      simpa [pairMap] using h
    · intro x
      have h := congrArg Prod.snd (LinearMap.congr_fun hg (0,x))
      simpa [pairMap] using h
end OrbitUp
end

/- TensorMomentFixed -/
section
namespace OrbitUp
theorem fixed_inputs_output_rank {d s : ℕ} (a : L d) (b : L s) :
    let f := Module.finrank K (fixedSubspace a)
    Nat.card (mixedFix a b) * 2^(rankChange b*(f+f*(f-1)/2)) ≤ Nat.card (Q d s) := by
  classical
  let f := Module.finrank K (fixedSubspace a)
  let e : fixedSubspace a ≃ₗ[K] V f := (Module.finBasis K _).equivFun
  let u := (fixedSubspace a).subtype.comp e.symm.toLinearMap
  have au (x : V f) : a (u x) = u x := (mem_fixedSubspace a _).mp (e.symm x).property
  obtain ⟨c,cinv⟩ := u.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ((fixedSubspace a).subtype_injective.comp e.symm.injective))
  have cu (x : V f) : c (u x) = x := LinearMap.congr_fun cinv x
  let D := b.toLinearMap - LinearMap.id
  let r := rankChange b
  let w : D.range ≃ₗ[K] V r := (Module.finBasis K _).equivFun
  obtain ⟨j,hj⟩ := D.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr D.surjective_rangeRestrict)
  let t := j.comp w.symm.toLinearMap
  have decode (x : V r) : D (t x)=(w.symm x).val := congrArg Subtype.val (LinearMap.congr_fun hj (w.symm x))
  let enc (p : mixedFix a b × Q f r) : Q d s := p.1.val+t.compQuadraticMap (p.2.comp c)
  have delta (q : mixedFix a b) (z : Q f r) (x : V f) : D (enc (q,z) (u x))=(w.symm (z x)).val := by
    change D (q.val (u x)+t (z (c (u x))))=_
    rw [cu,map_add,decode]
    change (b (q.val (u x))-q.val (u x))+_=_
    rw [q.property,au,sub_self,zero_add]
  have inj : Function.Injective enc := by
    rintro ⟨q,z⟩ ⟨g,y⟩ h
    have he : z=y := by
      apply QuadraticMap.ext
      intro x
      apply w.symm.injective
      apply Subtype.ext
      rw [←delta q z x,h,delta g y x]
    subst y
    refine Prod.ext (Subtype.ext (QuadraticMap.ext fun x => ?_)) rfl
    exact add_right_cancel (by exact congrArg (fun v : Q d s=>v x) h : q.val x+t (z (c x))=g.val x+t (z (c x)))
  simpa only [Nat.card_prod,card_forms_exact] using Nat.card_le_card_of_injective enc inj
end OrbitUp
end

/- TensorMomentPolar -/
section
namespace OrbitUp
theorem nontrivial_input_polar_saving {d s : ℕ} (a : L d) (ha : a≠1) :
    Nat.card (mixedFix a (1 : L s)) * 2^(s*(Module.finrank K (fixedSubspace a)-1)) ≤ Nat.card (Q d s) := by
  classical
  obtain ⟨x,hx⟩ : ∃ x : V d,a x≠x := by
    by_contra! h;exact ha (LinearEquiv.ext h)
  obtain ⟨i,hi⟩ : ∃ i : Fin d,a x i≠x i := by by_contra! h;exact hx (funext h)
  let l : V d →ₗ[K] K := LinearMap.proj i
  have diff : l (a x)-l x=1 := (show ∀ z : K,z≠0 → z=1 by decide) _
    (sub_ne_zero.mpr hi)
  let F := fixedSubspace a
  let coord :=  l.comp F.subtype
  let W := coord.ker
  let k := Module.finrank K W
  have hw : Module.finrank K F-1 ≤ k := by
    have eqn := coord.finrank_range_add_finrank_ker
    have up : Module.finrank K coord.range ≤ 1 := coord.range.finrank_le.trans_eq (Module.finrank_self K)
    dsimp [k,W]
    omega
  let e : W ≃ₗ[K] V k := (Module.finBasis K _).equivFun
  let u := F.subtype.comp (W.subtype.comp e.symm.toLinearMap)
  have au (y : V k) : a (u y)=u y := (mem_fixedSubspace a _).mp (e.symm y).val.property
  have lu (y : V k) : l (u y)=0 := (e.symm y).property
  obtain ⟨c,cinv⟩ := u.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr
    (F.subtype_injective.comp (W.subtype_injective.comp e.symm.injective)))
  have cu (y : V k) : c (u y)=y := LinearMap.congr_fun cinv y
  let M := V k →ₗ[K] V s
  let B (t : M) := (LinearMap.lsmul K (V s)).compl₁₂ l (t.comp c)
  let noise (t : M) := LinearMap.BilinMap.toQuadraticMap (B t)
  let enc (p : mixedFix a (1 : L s) × M) : Q d s := p.1.val+noise p.2
  let D (q : Q d s) (y : V k) := QuadraticMap.polar q (a x) (u y) - QuadraticMap.polar q x (u y)
  have addD (q t : Q d s) (y : V k) : D (q+t) y=D q y+D t y := by
    simp only [D,QuadraticMap.polar,QuadraticMap.add_apply]
    abel
  have invD (q : mixedFix a (1 : L s)) (y : V k) : D q.val y=0 := by
    have inv (v : V d) : q.val (a v)=q.val v := (q.property v).symm
    apply sub_eq_zero.mpr
    change q.val (a x+u y)-q.val (a x)-q.val (u y)=_
    rw [←au y,←map_add,inv,inv,au]
    rfl
  have decode (t : M) (y : V k) : D (noise t) y=t y := by
    dsimp only [D,noise]
    rw [LinearMap.BilinMap.polar_toQuadraticMap,LinearMap.BilinMap.polar_toQuadraticMap]
    change (l (a x) • t (c (u y)) + l (u y) • t (c (a x))) -
      (l x • t (c (u y)) + l (u y) • t (c x))=_
    rw [lu,zero_smul,zero_smul,add_zero,add_zero,cu,←sub_smul,diff,one_smul]
  have recover (q : mixedFix a (1 : L s)) (t : M) (y : V k) : D (enc (q,t)) y=t y := by
    change D (q.val+noise t) y=_
    rw [addD,invD,decode,zero_add]
  have inj : Function.Injective enc := by
    rintro ⟨q,t⟩ ⟨p,r⟩ h
    have he : t=r := LinearMap.ext (fun y => (recover q t y).symm.trans
      (h ▸ recover p r y))
    subst r
    exact Prod.ext (Subtype.ext (add_right_cancel (show q.val+noise t=p.val+noise t from h))) rfl
  have hcard : Nat.card M=2^(s*k) := by
    rw [Module.natCard_eq_pow_finrank (K := K),Nat.card_zmod,Module.finrank_linearMap]
    simp [V,Nat.mul_comm]
  have hcard' := Nat.card_le_card_of_injective enc inj
  rw [Nat.card_prod,hcard] at hcard'
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left s hw))).trans hcard'
end OrbitUp
end

/- CompleteStabilizerMoment81 -/
section
namespace OrbitUp.Moment
open Erdos1160.Paper85
open scoped Classical
private theorem fixes_card {d s : ℕ} (g : Change d s) (F : Finset (Q d s))
    (hF : ∀ q : Q d s, q ∈ F ↔ g • q = q) : F.card = Nat.card (mixedFix g.1 g.2) := by
  let e : F ≃ mixedFix g.1 g.2 := Equiv.subtypeEquivRight (fun q => by
    rw [hF]
    constructor
    · intro he x
      have h := congrArg (fun z : Q d s => z (g.1 x)) he
      change g.2 (q (g.1.symm (g.1 x))) = q (g.1 x) at h
      rwa [g.1.symm_apply_apply] at h
    · intro h
      apply QuadraticMap.ext
      intro x
      exact (h (g.1.symm x)).trans (congrArg q (g.1.apply_symm_apply x)))
  simpa using Nat.card_congr e
private theorem equiv_ball_card {d s R : ℕ} [Fintype (Change d s)] :
    (Finset.univ.filter (fun g : Change d s=>rankChange g.1 ≤ R ∧ rankChange g.2 ≤ R)).card ≤ 2^(2*d*R+2*s*R) := by
  classical
  let B := Finset.univ.filter (fun g : Change d s=>rankChange g.1 ≤ R ∧ rankChange g.2 ≤ R)
  let I := {a : L d // rankChange a ≤ R}
  let J := {b : L s // rankChange b ≤ R}
  let f (g : B) : I×J :=
    (⟨g.val.1,(Finset.mem_filter.mp g.property).2.1⟩,⟨g.val.2,(Finset.mem_filter.mp g.property).2.2⟩)
  have hi : Function.Injective f := fun _ _ eq => Subtype.ext
    (Prod.ext (congrArg (fun z : I×J=>z.1.val) eq) (congrArg (fun z : I×J=>z.2.val) eq))
  have h := Nat.card_le_card_of_injective f hi
  rw [Nat.card_prod] at h
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe,Nat.pow_add] using
    h.trans (Nat.mul_le_mul (count_small_rank_changes d R) (count_small_rank_changes s R))
theorem complete_form_stabilizer_moment {d s A B h : ℕ} (hA : 0 < A) (hlo : d ≤ A*s) (hhi : s ≤ B*d)
    (hd : threshold A B h ≤ d) [Fintype (Q d s)] :
    Fintype.card (Q d s) ≤ ∑ q : Q d s, Nat.card (MulAction.stabilizer (Change d s) q)^h ∧
      (∑ q : Q d s,Nat.card (MulAction.stabilizer (Change d s) q)^h)*2^(saving d A) ≤
        Fintype.card (Q d s)*(2^(saving d A)+2) := by
  classical
  let := Fintype.ofFinite (Change d s)
  let R := cut d A B h
  let ball := Finset.univ.filter (fun g : Change d s=>rankChange g.1 ≤ R ∧ rankChange g.2 ≤ R)
  have minimum : 4 ≤ d := by
    have m : 8 ≤ divisor A B h := Nat.le_add_left ..
    have bound : 1 ≤ 16*A*divisor A B h*mass h B+8*mass h B+8 := by omega
    have hd' := Nat.mul_le_mul m bound
    change divisor A B h*(16*A*divisor A B h*mass h B+8*mass h B+8) ≤ d at hd
    omega
  have allCard : Fintype.card (Change d s)^h ≤ 2^(farExponent d s h) := by
    have hle := Nat.mul_le_mul (gl_upper d) (gl_upper s)
    rw [←Nat.card_prod,←Nat.pow_add] at hle
    change Nat.card (Change d s)≤_ at hle
    rw [←Nat.card_eq_fintype_card,show farExponent d s h = (d*d+s*s)*h by dsimp [farExponent];ring,Nat.pow_mul]
    exact Nat.pow_le_pow_left hle _
  have ballCard : ball.card^h ≤ 2^(nearExponent d s A B h) := by
    change ball.card^h ≤ 2^(h*(2*d*R+2*s*R))
    rw [Nat.mul_comm h,Nat.pow_mul]
    exact Nat.pow_le_pow_left equiv_ball_card _
  refine ⟨?_,action_moment_scaled (G:=Change d s) (X:=Q d s) h _ (Nat.two_pow_pos _) ball ?_ ?_⟩
  · calc
      _ = ∑ _q : Q d s,1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun q _=>Nat.succ_le_of_lt (Nat.pow_pos Nat.card_pos))
  · intro g hg
    conv_lhs =>
      arg 1
      arg 1
      equals Nat.card (mixedFix g.1 g.2) =>
        apply fixes_card g
        intro q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [←Nat.card_eq_fintype_card (α:=Q d s)]
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ allCard)).trans
    rw [Nat.mul_assoc,←Nat.pow_add]
    by_cases ha : rankChange g.1 ≤ R
    · have hb : R < rankChange g.2 := lt_of_not_ge (fun h => hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,h⟩))
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (far_nontrivial_output hhi hd ha (rank_add_fixed g.1) hb))).trans (fixed_inputs_output_rank g.1 g.2)
    · obtain ⟨k,hk,move⟩ := exists_moves_rank g.1
      rw [card_forms_exact]
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (far_nontrivial_input hlo hhi hd (lt_of_not_ge ha) hk))).trans (moved_fixed_card g.2 move)
  · intro g hg gn
    conv_lhs =>
      arg 1
      arg 1
      equals Nat.card (mixedFix g.1 g.2) =>
        apply fixes_card g
        intro q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [←Nat.card_eq_fintype_card (α:=Q d s)]
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ballCard)).trans
    rw [Nat.mul_assoc,←Nat.pow_add]
    have hr := (Finset.mem_filter.mp hg).2.1
    by_cases hb : g.2=1
    · have ha : g.1≠1 := fun ha => gn (Prod.ext ha hb)
      rw [hb]
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (near_nontrivial_input hA hlo hhi minimum hr (rank_add_fixed g.1)))).trans (nontrivial_input_polar_saving g.1 ha)
    · rw [card_forms_exact]
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (near_nontrivial_output hA hhi minimum hr (rank_add_fixed g.1)))).trans (fixed_input_card g.1 g.2 hb)
theorem complete_form_moment_le_two {d s A B h : ℕ} (hA : 0 < A) (hlo : d ≤ A*s) (hhi : s ≤ B*d)
    (hd : max (threshold A B h) (32*A) ≤ d) [Fintype (Q d s)] :
    (∑ q : Q d s,Nat.card (MulAction.stabilizer (Change d s) q)^h) ≤ 2*Fintype.card (Q d s) := by
  have h := (complete_form_stabilizer_moment (h:=h) hA hlo hhi ((le_max_left ..).trans hd)).2
  have hD : 32*A ≤ d := (le_max_right ..).trans hd
  have hs : 1 ≤ saving d A := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [one_mul]
    exact hD.trans (by have := Nat.mul_le_mul_left d (show 1 ≤ d by omega);nlinarith only [this])
  have hu : 2 ≤ 2^(saving d A) := (Nat.pow_le_pow_right (by decide : 0 < 2) hs)
  have hp := Nat.mul_le_mul_left (Fintype.card (Q d s)) (show 2^(saving d A)+2 ≤ 2*2^(saving d A) by omega)
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (saving d A))
  exact h.trans (hp.trans_eq (by ring))
end OrbitUp.Moment
end

/- CoreRange89 -/
section
namespace Erdos1160.OuterExtensions
open CategoryTheory
abbrev ClassOf (n : ℕ) := Tables.orderClasses n
noncomputable def orderRep {n : ℕ} (c : ClassOf n) : FiniteGrp.{0} := c.property.choose
theorem rep_size {n : ℕ} (c : ClassOf n) : Nat.card (orderRep c) = n := c.property.choose_spec.1
end Erdos1160.OuterExtensions
end

/- CoreMoment29 -/
section
namespace Erdos1160.OuterExtensions
open CategoryTheory SylowActions
open scoped BigOperators
noncomputable instance classFintype (n : ℕ) : Fintype (ClassOf n) := (Tables.orderClasses_finite n).fintype
end Erdos1160.OuterExtensions
end

/- MomentAsymptotics89 -/
section
namespace Erdos1160.Paper89
open Filter
end Erdos1160.Paper89
end

/- NonrootProfiles85 -/
section
namespace Erdos1160.Paper85
open OuterExtensions DescendantTree DescendantTree.Actual
open Erdos1160.DeepJacobi (binaryThird)
open Erdos1160Growth.LowerTriangularUpper
open scoped Classical
def inCentralStrip (m d : ℕ) : Prop :=
  1000*(2*m-3*d) ≤ 2*d ∧ 1000*(3*d-2*m) ≤ 2*d
noncomputable def generatorRank {m : ℕ} (c : ClassOf (2^m)) :=
  Nat.log 2 (frattini (orderRep c)).index
def ProfileClasses (m d s : ℕ) := {c : ClassOf (2^m) //
  (frattini (orderRep c)).index=2^d ∧
  Nat.card (frattini (orderRep c ⧸ binaryThird (orderRep c)))=2^s}
noncomputable instance (m d s : ℕ) : Fintype (ProfileClasses m d s) := by
  unfold ProfileClasses
  exact Fintype.ofFinite _
noncomputable def profileMoment (m d s k : ℕ) : ℕ :=
  ∑ x : ProfileClasses m d s, Nat.card (MulAut (orderRep x.val))^k
end Erdos1160.Paper85
end

/- WeightedRanks -/
section
namespace Erdos1160.DescendantTree
end Erdos1160.DescendantTree
end

/- ThirdChart -/
section
namespace Erdos1160.DeepJacobi
open CentralKernelCount
open scoped commutatorElement
variable {G : Type*} [Group G] {q n s : ℕ}
def coreMark (i : Fin q) : Fin (n+q) := Fin.natAdd n i
def outMark (i : Fin n) : Fin (n+q) := Fin.castAdd q i
end Erdos1160.DeepJacobi
end

/- JacobiCoordinates -/
section
namespace OrbitUp
open Erdos1160.DeepJacobi (W coreMark outMark)
open scoped Matrix
def jacobiPair {d t : ℕ} (M : Matrix (Fin d) (Fin t) K) (x : V d) (w : V t) : K :=
  x ⬝ᵥ M.mulVec w
def JacobiCompatible {d t : ℕ} (M : Matrix (Fin d) (Fin t) K) (F : Q d t) : Prop :=
  ∀ x y z : V d, jacobiPair M x (QuadraticMap.polar F y z) =
    jacobiPair M y (QuadraticMap.polar F x z) - jacobiPair M z (QuadraticMap.polar F x y)
end OrbitUp
end

/- PolarChart -/
section
namespace OrbitUp
open Erdos1160.DeepJacobi (W Array Pair Old low coreMark outMark)
end OrbitUp
end

/- FixedJacobi -/
section
namespace OrbitUp
open Erdos1160.DeepJacobi (W Array compatible coreMark outMark low)
end OrbitUp
end

/- RareJacobiBudget -/
section
namespace OrbitUp
end OrbitUp
end

/- WeightedOrbits19 -/
section
namespace Erdos1160.Paper85
open MulAction
variable (G X : Type*) [Group G] [Fintype G] [Fintype X] [MulAction G X]
variable [Fintype (orbitRel.Quotient G X)]
theorem weighted_orbit_sum (l : ℕ) :
    (∑ o : orbitRel.Quotient G X,Nat.card (stabilizer G o.out)^l)*Fintype.card G =
        ∑ x : X,Nat.card (stabilizer G x)^(l+1) := by
  classical
  let e := selfEquivSigmaOrbits G X
  let F (x : X) := Nat.card (stabilizer G x)^(l+1)
  change _=∑ x : X,F x
  rw [←e.symm.sum_comp F,Fintype.sum_sigma,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro o _
  have st (x : orbit G o.out) : Nat.card (stabilizer G x.val)=Nat.card (stabilizer G o.out) :=
    Nat.card_congr (stabilizerEquivStabilizerOfOrbitRel x.property).toEquiv
  have orbitSize := card_orbit_mul_card_stabilizer_eq_card_group G o.out
  rw [←orbitSize]
  change _=∑ y : orbit G o.out,Nat.card (stabilizer G y.val)^(l+1)
  simp only [st,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,pow_succ]
  rw [←Nat.card_eq_fintype_card (α:=stabilizer G o.out)]
  ac_rfl
end Erdos1160.Paper85
end

/- LabelledRanks -/
section
namespace Erdos1160.DescendantTree
open OrbitUp MulAction
open scoped Classical
end Erdos1160.DescendantTree
end

/- LabelledMargin -/
section
namespace Erdos1160.DescendantTree
end Erdos1160.DescendantTree
end

/- RankSensitivePolar -/
section
namespace OrbitUp
end OrbitUp
end

/- UniformPolarLoss -/
section
namespace OrbitUp
end OrbitUp
end

/- SmallInputMoment -/
section
namespace OrbitUp.Moment
open Erdos1160.Paper85 Finset
open scoped Classical
end OrbitUp.Moment
end

/- SmallJointMoment -/
section
namespace OrbitUp.Moment
end OrbitUp.Moment
end

/- SmallOutput83 -/
section
namespace OrbitUp.Moment
open Erdos1160.Paper85
end OrbitUp.Moment
end

/- JacobiNaturality -/
section
namespace OrbitUp
open scoped Matrix
noncomputable def transformJacobiMatrix {d t : ℕ} (M : Matrix (Fin d) (Fin t) K)
    (a : L d) (b : L t) :=
  (LinearMap.toMatrix' a.symm.toLinearMap)ᵀ * (M * LinearMap.toMatrix' b.symm.toLinearMap)
theorem transformJacobiPair {d t : ℕ} (M : Matrix (Fin d) (Fin t) K) (a : L d) (b : L t)
    (x : V d) (w : V t) :
    jacobiPair (transformJacobiMatrix M a b) x w = jacobiPair M (a.symm x) (b.symm w) := by
  simp only [jacobiPair,transformJacobiMatrix,←Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
  rfl
private theorem changed_polar {d t : ℕ} (a : L d) (b : L t) (F : Q d t) (x y : V d) :
    QuadraticMap.polar ((a,b) • F) x y = b (QuadraticMap.polar F (a.symm x) (a.symm y)) := by
  change b (F (a.symm (x+y))) - b (F (a.symm x)) - b (F (a.symm y)) = _
  simp only [QuadraticMap.polar,map_add,map_sub]
theorem JacobiCompatible.change {d t : ℕ} {M : Matrix (Fin d) (Fin t) K} {F : Q d t}
    (h : JacobiCompatible M F) (a : L d) (b : L t) :
    JacobiCompatible (transformJacobiMatrix M a b) ((a,b) • F) := by
  intro x y z
  simp only [changed_polar,transformJacobiPair,b.symm_apply_apply]
  exact h _ _ _
end OrbitUp
end

/- RootPairing -/
section
namespace OrbitUp
open scoped Matrix
open Erdos1160.DeepJacobi (C₂)
variable {d t : ℕ}
end OrbitUp
end

/- RootDetection -/
section
namespace OrbitUp
open Erdos1160Growth Erdos1160Growth.LowerTriangularUpper
open Erdos1160.DeepJacobi
open scoped commutatorElement
variable {d t : ℕ} (B : V d →+ V d →+ V t)
end OrbitUp
end

/- JacobiRankDimension -/
section
namespace OrbitUp
open Erdos1160Growth Erdos1160Growth.LowerTriangularUpper Erdos1160.DeepJacobi
open scoped Matrix
def jacobiMatrixSpace {d t : ℕ} (F : Q d t) : Submodule K (Matrix (Fin d) (Fin t) K) where
  carrier := {M | JacobiCompatible M F}
  zero_mem' := by intro x y z; simp [jacobiPair]
  add_mem' := by
    intro M N hM hN x y z
    have addP (x : V d) (w : V t) : jacobiPair (M+N) x w=jacobiPair M x w+jacobiPair N x w := by
      simp only [jacobiPair,Matrix.add_mulVec,dotProduct_add]
    rw [addP,addP,addP,hM x y z,hN x y z]
    abel
  smul_mem' := by
    intro a M hM
    rcases (show ∀b:K,b=0 ∨ b=1 by decide) a with rfl|rfl
    · rw [zero_smul]; intro x y z; simp [jacobiPair]
    · rwa [one_smul]
end OrbitUp
end

/- PeakRank -/
section
namespace OrbitUp
open scoped Matrix
variable {d s : ℕ}
noncomputable def peakRank (F : Q d s) : ℕ := by
  classical
  exact Finset.univ.sup (fun M : jacobiMatrixSpace F => M.val.rank)
theorem JacobiCompatible.rank_le_peak {M : Matrix (Fin d) (Fin s) K} {F : Q d s} (h : JacobiCompatible M F) :
    M.rank ≤ peakRank F := by
  classical
  let x : jacobiMatrixSpace F := ⟨M,h⟩
  let f (N : jacobiMatrixSpace F) := N.val.rank
  have bound : f x ≤ Finset.univ.sup f := Finset.le_sup (s:=Finset.univ) (b:=x) (f:=f) (Finset.mem_univ x)
  exact bound
theorem peakRank_mem (F : Q d s) :
    ∃M : Matrix (Fin d) (Fin s) K,JacobiCompatible M F ∧ M.rank=peakRank F := by
  classical
  obtain ⟨M,_,h⟩ := Finset.exists_mem_eq_sup Finset.univ (Finset.univ_nonempty (α:=jacobiMatrixSpace F))
    (fun M : jacobiMatrixSpace F=>M.val.rank)
  exact ⟨M.val,M.property,h.symm⟩
lemma transformJacobiMatrix_rank (M : Matrix (Fin d) (Fin s) K) (a : L d) (b : L s) :
    (transformJacobiMatrix M a b).rank=M.rank := by
  have unit {k : ℕ} (e : L k) : IsUnit (LinearMap.toMatrix' e.toLinearMap).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (LinearMap.isUnit_toMatrix'_iff.mpr ((Module.End.isUnit_iff _).mpr e.bijective))
  have tr := unit a.symm
  rw [←Matrix.det_transpose] at tr
  rw [transformJacobiMatrix,Matrix.rank_mul_eq_right_of_isUnit_det _ _ tr,Matrix.rank_mul_eq_left_of_isUnit_det _ _ (unit b.symm)]
theorem peakRank_smul (g : Change d s) (F : Q d s) : peakRank (g•F)=peakRank F := by
  have step (v : Change d s) (G : Q d s) : peakRank G ≤ peakRank (v•G) := by
    obtain ⟨M,hM,hr⟩ := peakRank_mem G
    rw [←hr,←transformJacobiMatrix_rank M v.1 v.2]
    exact (hM.change v.1 v.2).rank_le_peak
  exact le_antisymm (by simpa using step g⁻¹ (g•F)) (step g F)
end OrbitUp
end

/- Actual84 -/
section
namespace Erdos1160.DescendantTree
open OrbitUp MulAction Erdos1160.Paper85
open scoped Classical
noncomputable abbrev stabilizerSize {d s : ℕ} (q : Q d s) := Nat.card (stabilizer (Change d s) q)
end Erdos1160.DescendantTree
end

/- NonrootOrbitFibers -/
section
namespace Erdos1160.Paper85
open OuterExtensions DescendantTree DescendantTree.Actual CategoryTheory
open Erdos1160.DeepJacobi (binaryThird)
open Erdos1160.CentralLifts.Survival (binaryThird_map_eq)
open Erdos1160Growth Erdos1160Growth.LowerTriangularUpper
open OrbitUp (Q Classes peakRank)
open scoped Classical
private abbrev Bilin (d s : ℕ) := OrbitUp.V d →+ OrbitUp.V d →+ OrbitUp.V s
structure RootModel {m d s : ℕ} (x : ProfileClasses m d s) where
  root : Root d s
  form : Bilin d s
  model : BilinearExtension form ≃* root.group
  toRoot : orderRep x.val →* root.group
  onto : Function.Surjective toRoot
  deep : toRoot.ker ≤ binaryThird (orderRep x.val)
  weight : ∀ k, Nat.card (MulAut (orderRep x.val))^k ≤
    2^(k*d*(m-d)) * stabilizerSize (diagonalQ form)^k
theorem exists_root_model {m d s : ℕ} (x : ProfileClasses m d s) : Nonempty (RootModel x) := by
  classical
  let P := orderRep x.val
  let K := binaryThird P
  let Y := P ⧸ K
  let p := QuotientGroup.mk' K
  have hp := QuotientGroup.mk'_surjective K
  have mP : Nat.card P=2^m := rep_size x.val
  obtain ⟨_,_,_,_,aut,B,rfl,⟨e⟩⟩ := root_form_automorphism_model mP x.property.1 x.property.2
  have cardY : Nat.card Y=2^(d+s) := by
    rw [←Nat.card_congr e.toEquiv,BilinearExtension.card,pow_add,Nat.card_fun,Nat.card_fin,
      Nat.card_fun,Nat.card_fin,Nat.card_zmod]
  have width : Nat.card (squareCore Y)=2^s := by
    rw [←frattini_eq_squareCore cardY]
    exact x.property.2
  have cardV : Nat.card (Y ⧸ squareCore Y)=2^d := by
    have h := (squareCore Y).card_eq_card_quotient_mul_card_subgroup
    rw [cardY,width,pow_add] at h
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) h.symm
  have elem (z : Y ⧸ squareCore Y) : z*z=1 := by
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (squareCore Y) z
    rw [←map_mul]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure ⟨y,rfl⟩)
  obtain ⟨j⟩ := exist_elementary_coords elem cardV
  let f := j.toMonoidHom.comp (QuotientGroup.mk' (squareCore Y))
  have ker : f.ker=squareCore Y := by
    rw [←QuotientGroup.ker_mk' (squareCore Y)]
    ext y
    exact j.map_eq_one_iff
  have bot : binaryThird Y=⊥ :=
    (binaryThird_map_eq p hp).symm.trans ((Subgroup.map_eq_bot_iff _).mpr (QuotientGroup.ker_mk' K).ge)
  let R : Root d s := ⟨FiniteGrp.of Y,cardY,f,j.surjective.comp (QuotientGroup.mk'_surjective (squareCore Y)),ker,bot,width⟩
  exact ⟨⟨R,B,e,p,hp,(QuotientGroup.ker_mk' K).le,aut⟩⟩
noncomputable def rootModel {m d s : ℕ} (x : ProfileClasses m d s) : RootModel x :=
  (exists_root_model x).some
noncomputable def rootOrbit {m d s : ℕ} (x : ProfileClasses m d s) : Classes d s :=
  Quotient.mk'' (diagonalQ (rootModel x).form)
theorem root_orbit_invariants {m d s : ℕ} (x : ProfileClasses m d s) :
    stabilizerSize (rootOrbit x).out=stabilizerSize (diagonalQ (rootModel x).form) ∧
    peakRank (rootOrbit x).out=peakRank (diagonalQ (rootModel x).form) := by
  have h : (Quotient.mk'' (rootOrbit x).out : Classes d s)=Quotient.mk'' (diagonalQ (rootModel x).form) :=
    Quotient.out_eq' (rootOrbit x)
  obtain ⟨g,hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact h)
  exact ⟨(Nat.card_congr (MulAction.stabilizerEquivStabilizer hg.symm).toEquiv).symm,
    by rw [←hg,OrbitUp.peakRank_smul]⟩
theorem orbit_weight {m d s : ℕ} (x : ProfileClasses m d s) (k : ℕ) :
    Nat.card (MulAut (orderRep x.val))^k ≤ 2^(k*d*(m-d)) * stabilizerSize (rootOrbit x).out^k := by
  rw [(root_orbit_invariants x).1]
  exact (rootModel x).weight k
end Erdos1160.Paper85
end



namespace Erdos1160.ClassTwoMoments

/-- The cubic maximum and a quadratic saving absorb every fixed automorphism moment. -/
theorem root_polynomial_budget (d s k : ℤ) (hd : 0 ≤ d) (hs : 0 ≤ s) (hk : 0 ≤ k) :
    27 * (2*k*d*s + 2 + s*(d^2+d)) + 16*(d+s)^2 ≤
      54*(d^2-d+s^2-s) + 4*(d+s)^3 + 12*k*(d+s)^2 +
        200*(k+1)^2*(d+s+1) := by
  have hquad : 0 ≤ 38*d^2 + 38*s^2 - 59*d*s := by
    nlinarith [sq_nonneg (d-s), sq_nonneg d, sq_nonneg s]
  have hconst : 0 ≤ 200*(k+1)^2-36*k^2-54 := by
    nlinarith [sq_nonneg k]
  have hpad := mul_nonneg hconst (show 0 ≤ d+s+1 by omega)
  by_cases hdelta : 0 ≤ d-2*s
  · have hA : 0 ≤ 4*d+s := by omega
    have hB : 0 ≤ 2*d-s := by omega
    have hcubic := mul_nonneg (sq_nonneg (d-2*s)) hA
    have hlinear := mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℤ) ≤ 6 by decide) hk) hB) hdelta
    have hcost := mul_nonneg (mul_nonneg (show (0:ℤ) ≤ 36 by decide) (sq_nonneg k))
      (show 0 ≤ d+s+1 by omega)
    nlinarith only [hquad, hpad, hcubic, hlinear, hcost]
  · have hA : 0 ≤ 4*d+s := by omega
    have hy := mul_nonneg (sq_nonneg (d-2*s+3*k)) hA
    have hcross := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (show (0:ℤ) ≤ 12 by decide) hk) (show 0 ≤ d+s by omega))
      (show d-2*s ≤ 0 by omega)
    have hcost := mul_le_mul_of_nonneg_left (show 4*d+s ≤ 4*(d+s) by omega)
      (show 0 ≤ 9*k^2 by positivity)
    have hremaining := mul_nonneg (show (0:ℤ) ≤ 36 by decide) (sq_nonneg k)
    nlinarith only [hquad, hpad, hy, hcross, hcost, hremaining]

theorem root_nat_budget (d s k a : ℕ) (ha : 2*a = d^2+d) :
    27*(k*d*s+1+s*a)+8*(d+s)^2 ≤
      27*(d*(d-1)+s*(s-1))+2*(d+s)^3+6*k*(d+s)^2+
        100*(k+1)^2*(d+s+1) := by
  have h := root_polynomial_budget (d:ℤ) (s:ℤ) (k:ℤ)
    (by positivity) (by positivity) (by positivity)
  have hd : (d:ℤ)*((d-1:ℕ):ℤ) = (d:ℤ)^2-d := by
    cases d with
    | zero => norm_num
    | succ d => push_cast; ring
  have hs : (s:ℤ)*((s-1:ℕ):ℤ) = (s:ℤ)^2-s := by
    cases s with
    | zero => norm_num
    | succ s => push_cast; ring
  have ha' : (2:ℤ)*a = (d:ℤ)^2+d := by exact_mod_cast ha
  have hsa := congrArg (fun z : ℤ => (s:ℤ)*z) ha'
  have hz : ((27*(k*d*s+1+s*a)+8*(d+s)^2:ℕ):ℤ) ≤
      ((27*(d*(d-1)+s*(s-1))+2*(d+s)^3+6*k*(d+s)^2+
        100*(k+1)^2*(d+s+1):ℕ):ℤ) := by
    push_cast
    rw [hd, hs]
    nlinarith only [h, hsa]
  exact_mod_cast hz

end Erdos1160.ClassTwoMoments



namespace Erdos1160.ClassTwoMoments

open CategoryTheory
open Erdos1160.OuterExtensions Erdos1160.Paper85
open Erdos1160Growth Erdos1160Growth.LowerTriangularUpper
open OrbitUp
open scoped Classical

noncomputable instance formsFintype (d s : ℕ) : Fintype (Q d s) := Fintype.ofFinite _
noncomputable instance changesFintype (d s : ℕ) : Fintype (Change d s) := Fintype.ofFinite _
noncomputable instance orbitsFintype (d s : ℕ) : Fintype (Classes d s) := Fintype.ofFinite _

/-- At depth zero the surjective root model has the same order, hence is an isomorphism. -/
noncomputable def rootModelEquiv {d s : ℕ} (x : ProfileClasses (d+s) d s) :
    orderRep x.val ≃* (rootModel x).root.group :=
  MulEquiv.ofBijective (rootModel x).toRoot
    ((rootModel x).onto.bijective_of_nat_card_le (by rw [rep_size, (rootModel x).root.size]))

/-- Unlike positive-depth descendants, the zero-depth classes inject into quadratic orbits. -/
theorem rootOrbit_injective (d s : ℕ) :
    Function.Injective (rootOrbit : ProfileClasses (d+s) d s → Classes d s) := by
  intro x y h
  let B := (rootModel x).form
  let C := (rootModel y).form
  change (Quotient.mk'' (diagonalQ B) : Classes d s) = Quotient.mk'' (diagonalQ C) at h
  obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.exact h)
  have heq (v : OrbitUp.V d) : pushB g C v v = B v v :=
    congrArg (fun q : Q d s => q v) hg
  let eBC : BilinearExtension B ≃* BilinearExtension C :=
    ((pushIso g C).trans (diagonalIso heq)).symm
  let e : orderRep x.val ≃* orderRep y.val :=
    (rootModelEquiv x).trans ((rootModel x).model.symm.trans
      (eBC.trans ((rootModel y).model.trans (rootModelEquiv y).symm)))
  apply Subtype.ext
  apply Subtype.ext
  rw [← x.val.property.choose_spec.2, ← y.val.property.choose_spec.2]
  exact Quotient.sound ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp)
    (MulEquiv.toGrpIso (X := (orderRep x.val).toGrp) (Y := (orderRep y.val).toGrp) e)⟩

/-- Transfer the actual root-group automorphism moment to the quadratic stabilizer moment. -/
theorem root_profile_moment_le (d s k : ℕ) :
    profileMoment (d+s) d s k ≤ 2^(k*d*s) *
      ∑ o : Classes d s, Nat.card (MulAction.stabilizer (Change d s) o.out)^k := by
  classical
  let f (o : Classes d s) := Nat.card (MulAction.stabilizer (Change d s) o.out)^k
  have per (x : ProfileClasses (d+s) d s) :
      Nat.card (MulAut (orderRep x.val))^k ≤ 2^(k*d*s) * f (rootOrbit x) := by
    simpa only [Nat.add_sub_cancel_left] using orbit_weight x k
  have hinj := rootOrbit_injective d s
  have sum_le : (∑ x : ProfileClasses (d+s) d s, f (rootOrbit x)) ≤ ∑ o : Classes d s, f o := by
    rw [← Finset.sum_image (fun x _ y _ he => hinj he)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; omega)
  exact (Finset.sum_le_sum (fun x _ => per x)).trans
    (by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ sum_le)

theorem root_profile_scaled_le (d s k : ℕ) (hds : d ≤ 3*s) (hsd : s ≤ d)
    (hd : max (Moment.threshold 3 1 (k+1)) (32*3) ≤ d) :
    profileMoment (d+s) d s k * Nat.card (Change d s) ≤
      2^(k*d*s+1) * Nat.card (Q d s) := by
  classical
  have hm := Moment.complete_form_moment_le_two (h := k+1) (by decide : 0 < 3)
    hds (by simpa using hsd) hd
  have hw := weighted_orbit_sum (Change d s) (Q d s) k
  calc
    _ ≤ (2^(k*d*s) * ∑ o : Classes d s,
        Nat.card (MulAction.stabilizer (Change d s) o.out)^k) * Nat.card (Change d s) :=
      Nat.mul_le_mul_right _ (root_profile_moment_le d s k)
    _ = 2^(k*d*s) * ∑ q : Q d s,
        Nat.card (MulAction.stabilizer (Change d s) q)^(k+1) := by
      rw [Nat.mul_assoc, Nat.card_eq_fintype_card (α := Change d s), hw]
    _ ≤ 2^(k*d*s) * (2 * Fintype.card (Q d s)) := Nat.mul_le_mul_left _ hm
    _ = _ := by rw [Nat.pow_succ, Nat.card_eq_fintype_card (α := Q d s)]; ring

/-- A sharp weighted estimate for the actual isomorphism classes at each root dimension. -/
theorem root_profile_power_bound (d s k : ℕ) (hds : d ≤ 3*s) (hsd : s ≤ d)
    (hd : max (Moment.threshold 3 1 (k+1)) (32*3) ≤ d) :
    (profileMoment (d+s) d s k)^27 * 2^(8*(d+s)^2) ≤
      2^(2*(d+s)^3+6*k*(d+s)^2+100*(k+1)^2*(d+s+1)) := by
  let A := d*(d-1)+s*(s-1)
  let B := k*d*s+1+s*slotsN d
  have lower : 2^A ≤ Nat.card (Change d s) := by
    rw [Nat.card_prod, Nat.pow_add]
    exact Nat.mul_le_mul (gl_lower d) (gl_lower s)
  have scaled : profileMoment (d+s) d s k * 2^A ≤ 2^B := by
    have h := root_profile_scaled_le d s k hds hsd hd
    rw [card_forms_exact, ← Nat.pow_add] at h
    exact (Nat.mul_le_mul_left _ lower).trans h
  have budget := root_nat_budget d s k (slotsN d) (twice_slots d)
  apply Nat.le_of_mul_le_mul_right (c := 2^(27*A)) _ (Nat.two_pow_pos _)
  calc
    _ = (profileMoment (d+s) d s k * 2^A)^27 * 2^(8*(d+s)^2) := by
      rw [Nat.mul_pow, ← Nat.pow_mul]; ring_nf
    _ ≤ (2^B)^27 * 2^(8*(d+s)^2) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left scaled _)
    _ = 2^(27*B+8*(d+s)^2) := by rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; ring
    _ ≤ 2^(27*A+(2*(d+s)^3+6*k*(d+s)^2+100*(k+1)^2*(d+s+1))) :=
      Nat.pow_le_pow_right (by decide) (by simpa only [A,B,Nat.add_assoc] using budget)
    _ = _ := by rw [Nat.pow_add]; ring

end Erdos1160.ClassTwoMoments



namespace Erdos1160.ClassTwoMoments

open Erdos1160.OuterExtensions Erdos1160.Paper85
open Erdos1160.DeepJacobi (binaryThird)
open Erdos1160Growth Erdos1160Growth.LowerTriangularUpper
open scoped Classical

def RootCondition (m : ℕ) (c : ClassOf (2^m)) : Prop :=
  inCentralStrip m (generatorRank c) ∧ binaryThird (orderRep c) = ⊥

def RootActors (m k : ℕ) :=
  {u : (c : ClassOf (2^m)) × (Fin k → MulAut (orderRep c)) // RootCondition m u.1}

instance rootActorsFinite (m k : ℕ) : Finite (RootActors m k) := by
  unfold RootActors
  infer_instance

theorem root_profile_exists {m : ℕ} (c : ClassOf (2^m))
    (hK : binaryThird (orderRep c) = ⊥) :
    ∃ d, d ≤ m ∧ (frattini (orderRep c)).index = 2^d ∧
      Nat.card (frattini (orderRep c ⧸ binaryThird (orderRep c))) = 2^(m-d) ∧
      generatorRank c = d := by
  let P := orderRep c
  let K := binaryThird P
  let Y := P ⧸ K
  have hp := IsPGroup.of_card (rep_size c)
  obtain ⟨d, hd⟩ := (hp.to_quotient (frattini P)).exists_card_eq
  change (frattini P).index = 2^d at hd
  obtain ⟨s, hs⟩ := ((hp.to_quotient K).to_subgroup (frattini Y)).exists_card_eq
  obtain ⟨q,v,w,hsq,haut,B,hq,⟨e⟩⟩ := root_form_automorphism_model (rep_size c) hd hs
  have cardY : Nat.card Y = 2^(d+s) := by
    rw [← Nat.card_congr e.toEquiv, BilinearExtension.card, pow_add,
      Nat.card_fun, Nat.card_fin, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have cardK : Nat.card K = 1 := by change Nat.card (binaryThird P) = 1; rw [hK]; simp
  have hc := K.card_eq_card_quotient_mul_card_subgroup
  change Nat.card P = Nat.card Y * Nat.card K at hc
  rw [cardK, mul_one, rep_size c, cardY] at hc
  have hdsm : d+s = m := (Nat.pow_right_injective (by decide : 2 ≤ 2) hc).symm
  refine ⟨d, by omega, hd, ?_, ?_⟩
  · simpa only [show m-d = s by omega] using hs
  · unfold generatorRank
    rw [hd, Nat.log_pow (by decide : 1 < 2)]

/-- The selected population injects into the disjoint union of its exact dimension profiles. -/
theorem root_actors_le_profiles (m k : ℕ) :
    Nat.card (RootActors m k) ≤
      ∑ d : {d : Fin (m+1) // inCentralStrip m d.val},
        profileMoment m d.val.val (m-d.val.val) k := by
  classical
  let D := {d : Fin (m+1) // inCentralStrip m d.val}
  let Family := (d : D) × (x : ProfileClasses m d.val.val (m-d.val.val)) ×
    (Fin k → MulAut (orderRep x.val))
  choose dim hdim using fun a : RootActors m k => root_profile_exists a.val.1 a.property.2
  let dimension (a : RootActors m k) : D :=
    ⟨⟨dim a, by have := (hdim a).1; omega⟩, by
      simpa only [(hdim a).2.2.2] using a.property.1⟩
  let profile (a : RootActors m k) :
      ProfileClasses m (dimension a).val.val (m-(dimension a).val.val) :=
    ⟨a.val.1, (hdim a).2.1, (hdim a).2.2.1⟩
  let code (a : RootActors m k) : Family := ⟨dimension a, profile a, a.val.2⟩
  let decode (z : Family) : (c : ClassOf (2^m)) × (Fin k → MulAut (orderRep c)) :=
    ⟨z.2.1.val, z.2.2⟩
  have hinj : Function.Injective code := by
    intro a b he
    apply Subtype.ext
    exact congrArg decode he
  have h := Nat.card_le_card_of_injective code hinj
  simpa only [Family, Nat.card_sigma, Nat.card_fun, Nat.card_fin, profileMoment] using h

theorem large_root_actor_bound (m k : ℕ)
    (hm : 2 * max (OrbitUp.Moment.threshold 3 1 (k+1)) (32*3) ≤ m) :
    (Nat.card (RootActors m k))^27 * 2^(8*m^2) ≤
      2^(2*m^3+6*k*m^2+(100*(k+1)^2+27)*(m+1)) := by
  classical
  let D := {d : Fin (m+1) // inCentralStrip m d.val}
  let r (d : D) := profileMoment m d.val.val (m-d.val.val) k
  have hcount := root_actors_le_profiles m k
  change Nat.card (RootActors m k) ≤ ∑ d : D, r d at hcount
  by_cases hD : Nonempty D
  · letI := hD
    obtain ⟨dmax, _, hmax⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
    have hcD : Fintype.card D ≤ m+1 := by
      simpa using Fintype.card_le_of_injective (fun d : D => d.val) Subtype.val_injective
    have hsum := Finset.sum_le_card_nsmul Finset.univ r (r dmax) hmax
    rw [Finset.card_univ, nsmul_eq_mul] at hsum
    have hcode : Nat.card (RootActors m k) ≤ 2^m * r dmax :=
      hcount.trans (hsum.trans ((Nat.mul_le_mul_right _ hcD).trans
        (Nat.mul_le_mul_right _ Nat.lt_two_pow_self)))
    let d := dmax.val.val
    have hd : d ≤ m := Nat.le_of_lt_succ dmax.val.isLt
    have hstrip := dmax.property
    change inCentralStrip m d at hstrip
    unfold inCentralStrip at hstrip
    have ratio₁ : d ≤ 3*(m-d) := by omega
    have ratio₂ : m-d ≤ d := by omega
    have hlarge : max (OrbitUp.Moment.threshold 3 1 (k+1)) (32*3) ≤ d := by omega
    have base := root_profile_power_bound d (m-d) k ratio₁ ratio₂ hlarge
    rw [Nat.add_sub_of_le hd] at base
    change (r dmax)^27 * 2^(8*m^2) ≤ _ at base
    calc
      _ ≤ (2^m * r dmax)^27 * 2^(8*m^2) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcode _)
      _ = 2^(27*m) * ((r dmax)^27 * 2^(8*m^2)) := by
        rw [Nat.mul_pow, ← Nat.pow_mul]; ring_nf
      _ ≤ 2^(27*m) * 2^(2*m^3+6*k*m^2+100*(k+1)^2*(m+1)) :=
        Nat.mul_le_mul_left _ base
      _ = 2^(27*m+(2*m^3+6*k*m^2+100*(k+1)^2*(m+1))) := by rw [← Nat.pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)
  · letI : IsEmpty D := not_nonempty_iff.mp hD
    have hz : Nat.card (RootActors m k) = 0 := by simpa using hcount
    simp [hz]

/-- The finite prefix is absorbed into the permitted linear error term. -/
theorem root_actor_moment_bound : ∀ k : ℕ, ∃ C : ℕ, ∀ m : ℕ,
    (Nat.card (RootActors m k))^27 * 2^(8*m^2) ≤ 2^(2*m^3+6*k*m^2+C*(m+1)) := by
  intro k
  let N := 2 * max (OrbitUp.Moment.threshold 3 1 (k+1)) (32*3)
  let f (m : ℕ) := (Nat.card (RootActors m k))^27 * 2^(8*m^2)
  let C := max (100*(k+1)^2+27) (∑ m ∈ Finset.range N, f m)
  refine ⟨C, ?_⟩
  intro m
  by_cases hm : N ≤ m
  · exact (large_root_actor_bound m k hm).trans
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (le_max_left ..)) _))
  · have hsmall : f m ≤ ∑ i ∈ Finset.range N, f i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (f i)) (Finset.mem_range.mpr (by omega))
    have hfC : f m ≤ C := hsmall.trans (le_max_right ..)
    have hC : C ≤ 2*m^3+6*k*m^2+C*(m+1) := by nlinarith
    exact hfC.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) hC))

end Erdos1160.ClassTwoMoments



namespace Erdos1160.ClassTwoMoments.Nine

/-- The cubic maximum and a quadratic saving absorb every fixed automorphism moment. -/
theorem root_polynomial_budget (d s k : ℤ) (hd : 0 ≤ d) (hs : 0 ≤ s) (hk : 0 ≤ k) :
    27 * (2*k*d*s + 2 + s*(d^2+d)) + 18*(d+s)^2 ≤
      54*(d^2-d+s^2-s) + 4*(d+s)^3 + 12*k*(d+s)^2 +
        200*(k+1)^2*(d+s+1) := by
  have hquad : 0 ≤ 36*d^2 + 36*s^2 - 63*d*s := by
    nlinarith [sq_nonneg (d-s), sq_nonneg d, sq_nonneg s]
  have hconst : 0 ≤ 200*(k+1)^2-36*k^2-54 := by
    nlinarith [sq_nonneg k]
  have hpad := mul_nonneg hconst (show 0 ≤ d+s+1 by omega)
  by_cases hdelta : 0 ≤ d-2*s
  · have hA : 0 ≤ 4*d+s := by omega
    have hB : 0 ≤ 2*d-s := by omega
    have hcubic := mul_nonneg (sq_nonneg (d-2*s)) hA
    have hlinear := mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℤ) ≤ 6 by decide) hk) hB) hdelta
    have hcost := mul_nonneg (mul_nonneg (show (0:ℤ) ≤ 36 by decide) (sq_nonneg k))
      (show 0 ≤ d+s+1 by omega)
    nlinarith only [hquad, hpad, hcubic, hlinear, hcost]
  · have hA : 0 ≤ 4*d+s := by omega
    have hy := mul_nonneg (sq_nonneg (d-2*s+3*k)) hA
    have hcross := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (show (0:ℤ) ≤ 12 by decide) hk) (show 0 ≤ d+s by omega))
      (show d-2*s ≤ 0 by omega)
    have hcost := mul_le_mul_of_nonneg_left (show 4*d+s ≤ 4*(d+s) by omega)
      (show 0 ≤ 9*k^2 by positivity)
    have hremaining := mul_nonneg (show (0:ℤ) ≤ 36 by decide) (sq_nonneg k)
    nlinarith only [hquad, hpad, hy, hcross, hcost, hremaining]

theorem root_nat_budget (d s k a : ℕ) (ha : 2*a = d^2+d) :
    27*(k*d*s+1+s*a)+9*(d+s)^2 ≤
      27*(d*(d-1)+s*(s-1))+2*(d+s)^3+6*k*(d+s)^2+
        100*(k+1)^2*(d+s+1) := by
  have h := root_polynomial_budget (d:ℤ) (s:ℤ) (k:ℤ)
    (by positivity) (by positivity) (by positivity)
  have hd : (d:ℤ)*((d-1:ℕ):ℤ) = (d:ℤ)^2-d := by
    cases d with
    | zero => norm_num
    | succ d => push_cast; ring
  have hs : (s:ℤ)*((s-1:ℕ):ℤ) = (s:ℤ)^2-s := by
    cases s with
    | zero => norm_num
    | succ s => push_cast; ring
  have ha' : (2:ℤ)*a = (d:ℤ)^2+d := by exact_mod_cast ha
  have hsa := congrArg (fun z : ℤ => (s:ℤ)*z) ha'
  have hz : ((27*(k*d*s+1+s*a)+9*(d+s)^2:ℕ):ℤ) ≤
      ((27*(d*(d-1)+s*(s-1))+2*(d+s)^3+6*k*(d+s)^2+
        100*(k+1)^2*(d+s+1):ℕ):ℤ) := by
    push_cast
    rw [hd, hs]
    nlinarith only [h, hsa]
  exact_mod_cast hz

end Erdos1160.ClassTwoMoments.Nine



namespace Erdos1160.ClassTwoMoments.Nine
open CategoryTheory
open Erdos1160.OuterExtensions Erdos1160.Paper85
open Erdos1160Growth Erdos1160Growth.LowerTriangularUpper
open OrbitUp
open scoped Classical

/-- A sharp weighted estimate for the actual isomorphism classes at each root dimension. -/
theorem root_profile_power_bound (d s k : ℕ) (hds : d ≤ 3*s) (hsd : s ≤ d)
    (hd : max (Moment.threshold 3 1 (k+1)) (32*3) ≤ d) :
    (profileMoment (d+s) d s k)^27 * 2^(9*(d+s)^2) ≤
      2^(2*(d+s)^3+6*k*(d+s)^2+100*(k+1)^2*(d+s+1)) := by
  let A := d*(d-1)+s*(s-1)
  let B := k*d*s+1+s*slotsN d
  have lower : 2^A ≤ Nat.card (Change d s) := by
    rw [Nat.card_prod, Nat.pow_add]
    exact Nat.mul_le_mul (gl_lower d) (gl_lower s)
  have scaled : profileMoment (d+s) d s k * 2^A ≤ 2^B := by
    have h := root_profile_scaled_le d s k hds hsd hd
    rw [card_forms_exact, ← Nat.pow_add] at h
    exact (Nat.mul_le_mul_left _ lower).trans h
  have budget := root_nat_budget d s k (slotsN d) (twice_slots d)
  apply Nat.le_of_mul_le_mul_right (c := 2^(27*A)) _ (Nat.two_pow_pos _)
  calc
    _ = (profileMoment (d+s) d s k * 2^A)^27 * 2^(9*(d+s)^2) := by
      rw [Nat.mul_pow, ← Nat.pow_mul]; ring_nf
    _ ≤ (2^B)^27 * 2^(9*(d+s)^2) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left scaled _)
    _ = 2^(27*B+9*(d+s)^2) := by rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; ring
    _ ≤ 2^(27*A+(2*(d+s)^3+6*k*(d+s)^2+100*(k+1)^2*(d+s+1))) :=
      Nat.pow_le_pow_right (by decide) (by simpa only [A,B,Nat.add_assoc] using budget)
    _ = _ := by rw [Nat.pow_add]; ring


theorem large_root_actor_bound (m k : ℕ)
    (hm : 2 * max (OrbitUp.Moment.threshold 3 1 (k+1)) (32*3) ≤ m) :
    (Nat.card (RootActors m k))^27 * 2^(9*m^2) ≤
      2^(2*m^3+6*k*m^2+(100*(k+1)^2+27)*(m+1)) := by
  classical
  let D := {d : Fin (m+1) // inCentralStrip m d.val}
  let r (d : D) := profileMoment m d.val.val (m-d.val.val) k
  have hcount := root_actors_le_profiles m k
  change Nat.card (RootActors m k) ≤ ∑ d : D, r d at hcount
  by_cases hD : Nonempty D
  · letI := hD
    obtain ⟨dmax, _, hmax⟩ := Finset.exists_max_image Finset.univ r Finset.univ_nonempty
    have hcD : Fintype.card D ≤ m+1 := by
      simpa using Fintype.card_le_of_injective (fun d : D => d.val) Subtype.val_injective
    have hsum := Finset.sum_le_card_nsmul Finset.univ r (r dmax) hmax
    rw [Finset.card_univ, nsmul_eq_mul] at hsum
    have hcode : Nat.card (RootActors m k) ≤ 2^m * r dmax :=
      hcount.trans (hsum.trans ((Nat.mul_le_mul_right _ hcD).trans
        (Nat.mul_le_mul_right _ Nat.lt_two_pow_self)))
    let d := dmax.val.val
    have hd : d ≤ m := Nat.le_of_lt_succ dmax.val.isLt
    have hstrip := dmax.property
    change inCentralStrip m d at hstrip
    unfold inCentralStrip at hstrip
    have ratio₁ : d ≤ 3*(m-d) := by omega
    have ratio₂ : m-d ≤ d := by omega
    have hlarge : max (OrbitUp.Moment.threshold 3 1 (k+1)) (32*3) ≤ d := by omega
    have base := root_profile_power_bound d (m-d) k ratio₁ ratio₂ hlarge
    rw [Nat.add_sub_of_le hd] at base
    change (r dmax)^27 * 2^(9*m^2) ≤ _ at base
    calc
      _ ≤ (2^m * r dmax)^27 * 2^(9*m^2) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcode _)
      _ = 2^(27*m) * ((r dmax)^27 * 2^(9*m^2)) := by
        rw [Nat.mul_pow, ← Nat.pow_mul]; ring_nf
      _ ≤ 2^(27*m) * 2^(2*m^3+6*k*m^2+100*(k+1)^2*(m+1)) :=
        Nat.mul_le_mul_left _ base
      _ = 2^(27*m+(2*m^3+6*k*m^2+100*(k+1)^2*(m+1))) := by rw [← Nat.pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)
  · letI : IsEmpty D := not_nonempty_iff.mp hD
    have hz : Nat.card (RootActors m k) = 0 := by simpa using hcount
    simp [hz]

/-- The finite prefix is absorbed into the permitted linear error term. -/
theorem root_actor_moment_bound : ∀ k : ℕ, ∃ C : ℕ, ∀ m : ℕ,
    (Nat.card (RootActors m k))^27 * 2^(9*m^2) ≤ 2^(2*m^3+6*k*m^2+C*(m+1)) := by
  intro k
  let N := 2 * max (OrbitUp.Moment.threshold 3 1 (k+1)) (32*3)
  let f (m : ℕ) := (Nat.card (RootActors m k))^27 * 2^(9*m^2)
  let C := max (100*(k+1)^2+27) (∑ m ∈ Finset.range N, f m)
  refine ⟨C, ?_⟩
  intro m
  by_cases hm : N ≤ m
  · exact (large_root_actor_bound m k hm).trans
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (le_max_left ..)) _))
  · have hsmall : f m ≤ ∑ i ∈ Finset.range N, f i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (f i)) (Finset.mem_range.mpr (by omega))
    have hfC : f m ≤ C := hsmall.trans (le_max_right ..)
    have hC : C ≤ 2*m^3+6*k*m^2+C*(m+1) := by nlinarith
    exact hfC.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) hC))


end Erdos1160.ClassTwoMoments.Nine


namespace Erdos1160.ClassTwoMoments.Nine
open CategoryTheory
open scoped commutatorElement

def SelectedLeaf : Prop := ∀ t : ℕ, ∃ C : ℕ, ∀ b : ℕ,
  let X := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2^b}
  let U := (x : X) × (Fin t → MulAut (x.property.choose : FiniteGrp.{0}))
  Nat.card {u : U // 
    let G : FiniteGrp.{0} := u.1.property.choose
    let d := Nat.log 2 (frattini G).index
    let strip := 1000*(2*b-3*d) ≤ 2*d ∧ 1000*(3*d-2*b) ≤ 2*d
    let F := Subgroup.closure (Set.range fun x : G => x*x)
    let K := Subgroup.closure (Set.range (fun x : F => x.val*x.val) ∪
      Set.range (fun z : F × G => ⁅z.1.val,z.2⁆))
    strip ∧ K=⊥}^27 * 2^(9*b^2) ≤ 2^(2*b^3+6*t*b^2+C*(b+1))

theorem selected_leaf : SelectedLeaf := root_actor_moment_bound
end Erdos1160.ClassTwoMoments.Nine

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R1_H2_R2_H2_R1.H2 :=
  Erdos1160.ClassTwoMoments.Nine.selected_leaf
