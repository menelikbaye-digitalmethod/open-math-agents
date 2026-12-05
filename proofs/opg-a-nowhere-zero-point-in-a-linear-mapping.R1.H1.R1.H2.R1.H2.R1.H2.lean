import OMAReductions.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Finset.Sum
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Module

-- Credit: @menelikbaye-digitalmethod

namespace JaegerPivot
open Finset
abbrev F := ZMod 5

def factor (a b h : ℕ) (z t : F) : F :=
  (z*(1+t))^h * (z+t)^(a-h) * (1+t*z)^(b-h) * (1+t)^(12-a-b+h)

def coefficients : ℕ → ℕ → F × F × F × F
  | 1, 4 => (0, 0, 0, 4)
  | 4, 1 => (0, 0, 4, 0)
  | 1, 5 => (4, 0, 0, 1)
  | 5, 1 => (4, 0, 0, 1)
  | 2, 4 => (3, 4, 0, 2)
  | 4, 2 => (3, 4, 0, 2)
  | _, _ => (0,0,0,0)

def target (a b : ℕ) := (a+b)/2
def pattern (a b : ℕ) : Prop :=
  (a=1 ∧ b=4) ∨ (a=4 ∧ b=1) ∨ (a=1 ∧ b=5) ∨
    (a=5 ∧ b=1) ∨ (a=2 ∧ b=4) ∨ (a=4 ∧ b=2)
instance (a b : ℕ) : Decidable (pattern a b) := by unfold pattern; infer_instance

def extract (k : ℕ) (f : F → F → F) (t : F) := ∑ z : F, z^(4-k)*f z t
def score (a b : ℕ) (f : F → F → F) : F :=
  let c := coefficients a b
  c.1*f 0 1 + c.2.1*extract (target a b) f 1 +
    c.2.2.1*extract (target a b) f 2 + c.2.2.2*extract (target a b) f 3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem table : ∀ a b h : Fin 6, pattern a.val b.val → h.val ≤ min a.val b.val →
    score a.val b.val (factor a.val b.val h.val) = 1 := by decide +kernel

theorem factor_score (a b h : ℕ) (pat : pattern a b) (hh : h ≤ min a b) :
    score a b (factor a b h) = 1 := by
  have sizes : a < 6 ∧ b < 6 := by unfold pattern at pat; omega
  exact table ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨h,by omega⟩ pat hh

private theorem orth_table : ∀ k : Fin 4, 2 ≤ k.val → ∀ d : Fin 7, d.val ≤ 2*k.val+1 → d.val ≠ k.val →
    (∑ z : F, z^(4-k.val)*z^d.val) = 0 := by decide +kernel

theorem filter_vanish (a b d : ℕ) (pat : pattern a b) (hd : d ≤ a+b) (ne : d ≠ target a b) :
    (∑ z : F, z^(4-target a b)*z^d) = 0 := by
  have bound : 2 ≤ target a b ∧ target a b < 4 ∧ d < 7 := by
    unfold pattern at pat; unfold target; omega
  exact orth_table ⟨_,bound.2.1⟩ bound.1 ⟨_,bound.2.2⟩ (by change d ≤ 2*target a b+1; unfold pattern at pat; unfold target; omega) ne

end JaegerPivot

namespace JaegerPivot
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def factorIn (m a b h : ℕ) (z t : F) : F :=
  (z*(1+t))^h * (z+t)^(a-h) * (1+t*z)^(b-h) * (1+t)^(m-a-b+h)

def normalize (m : ℕ) (t : F) : F := (1+t)^12/(1+t)^m

/-- The marked coordinates number at most six. All other dimensions only
contribute a scalar, so the same finite-field filters work in every dimension. -/
theorem normalize_factor (m a b h : ℕ) (hm : 7 ≤ m) (hab : a+b ≤ 6) (hh : h ≤ min a b)
    (z t : F) : normalize m t * factorIn m a b h z t = factor a b h z t := by
  let c := 1+t
  have tail : c^12/c^m*c^(m-a-b+h) = c^(12-a-b+h) := by
    by_cases hc : c=0
    · simp [hc,zero_pow (by omega : 12-a-b+h ≠ 0)]
    · rw [div_mul_eq_mul_div,div_eq_iff (pow_ne_zero _ hc),← pow_add,← pow_add]
      congr 1
      omega
  unfold normalize factorIn factor
  change c^12/c^m*(_*c^(m-a-b+h)) = _*c^(12-a-b+h)
  rw [← tail]; ring

end JaegerPivot

namespace JaegerPivotRank
open JaegerPivot
open Finset Matrix

variable {N : Type*} [Fintype N] [DecidableEq N]
def mark {I : Type*} [DecidableEq I] (S : Finset I) (z : F) (i : I) :=
  if i ∈ S then z else 1

def pencil (A : Matrix N N F) (S T : Finset N) (z t : F) : Matrix N N F :=
  Matrix.of fun i j => A i j * (mark S z j + t*mark T z i)

private theorem product_factor (S Q : Finset N) (z t : F) (bound : S.card + Q.card ≤ Fintype.card N) :
    (∏ i, (mark S z i + t * mark Q z i)) =
      factorIn (Fintype.card N) S.card Q.card (S ∩ Q).card z t := by
  classical
  have form (i : N) : mark S z i+t*mark Q z i =
      if i ∈ S then (if i ∈ Q then z*(1+t) else z+t)
      else (if i ∈ Q then 1+t*z else 1+t) := by
    unfold mark
    split_ifs <;> ring
  simp_rw [form]
  rw [Finset.prod_ite,Finset.prod_ite,Finset.prod_ite]
  have e1 : (univ.filter fun i : N => i ∈ S) = S := by ext; simp
  have e2 : (univ.filter fun i : N => i ∉ S) = Sᶜ := by ext; simp
  have inter : Sᶜ ∩ Q = Q \ S := by ext; simp; tauto
  have complement : Sᶜ \ Q = (S ∪ Q)ᶜ := by ext; simp
  have count := card_inter_add_card_union S Q
  have h1 := card_le_card (inter_subset_left (s₁ := S) (s₂ := Q))
  have h2 := card_le_card (inter_subset_right (s₁ := S) (s₂ := Q))
  have other : Fintype.card N-(S ∪ Q).card = Fintype.card N-S.card-Q.card+(S ∩ Q).card := by omega
  rw [e1,e2]
  simp only [Finset.filter_mem_eq_inter,← Finset.sdiff_eq_filter,prod_const,
    inter,complement,card_compl,card_sdiff,other,factorIn,Finset.inter_comm Q S]
  ring

private theorem extract_sum {ι : Type*} [Fintype ι] (k : ℕ) (g : ι → F → F → F) (t : F) :
    extract k (fun z t => ∑ i, g i z t) t = ∑ i, extract k (g i) t := by
  unfold extract
  simp_rw [mul_sum]
  rw [sum_comm]

private theorem score_sum {ι : Type*} [Fintype ι] (a b : ℕ) (g : ι → F → F → F) :
    score a b (fun z t => ∑ i, g i z t) = ∑ i, score a b (g i) := by
  simp only [score,extract_sum,mul_sum,sum_add_distrib]

private theorem score_mul (a b : ℕ) (c : F) (g : F → F → F) :
    score a b (fun z t => c*g z t) = c*score a b g := by
  have extc (t : F) : extract (target a b) (fun z t => c*g z t) t =
      c*extract (target a b) g t := by
    unfold extract
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  simp only [score,extc]
  ring

/-- The finite Fourier filters recover det A from the balanced-weight part of
the doubled determinant and its specialization at the zero weight. -/
theorem pencil_score (A : Matrix N N F) (S T : Finset N) (pat : pattern S.card T.card) (dim : 7 ≤ Fintype.card N) :
    score S.card T.card (fun z t => normalize (Fintype.card N) t * (pencil A S T z t).det) = A.det := by
  classical
  let Q (s : Equiv.Perm N) := T.map s.symm.toEmbedding
  let h (s : Equiv.Perm N) := (S ∩ Q s).card
  let c (s : Equiv.Perm N) := ((Equiv.Perm.sign s : ℤ) : F) * ∏ i, A (s i) i
  have hc (s) : (Q s).card = T.card := Finset.card_map _
  have bound : S.card+T.card ≤ 6 := by unfold pattern at pat; omega
  have expan (z t : F) : normalize (Fintype.card N) t * (pencil A S T z t).det =
      ∑ s : Equiv.Perm N, c s * factor S.card T.card (h s) z t := by
    rw [Matrix.det_apply',mul_sum]
    apply sum_congr rfl
    intro s _
    have meq (i : N) : mark T z (s i) = mark (Q s) z i := by simp [Q,mark]
    simp only [pencil,Matrix.of_apply,prod_mul_distrib,meq,c,mul_assoc]
    rw [product_factor S (Q s) z t (by rw [hc]; omega),hc]
    have small : h s ≤ min S.card T.card := le_min (card_le_card inter_subset_left)
      ((card_le_card inter_subset_right).trans_eq (hc s))
    have nf := normalize_factor (Fintype.card N) S.card T.card (h s) dim bound small z t
    change _ * (_ * (_ * factorIn _ _ _ (h s) z t)) = _ * (_ * factor _ _ (h s) z t)
    rw [← nf]; ring
  simp_rw [expan]
  rw [score_sum,Matrix.det_apply']
  apply sum_congr rfl
  intro s _
  have small : h s ≤ min S.card T.card := le_min (card_le_card inter_subset_left)
    ((card_le_card inter_subset_right).trans_eq (hc s))
  rw [score_mul,factor_score _ _ _ pat small,mul_one]

end JaegerPivotRank

namespace JaegerSplit
open Finset Matrix
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

/-- Expand a determinant row by row. Each summand records which of the marked
rows came from the right-hand system. -/
theorem expand (L B : Matrix I I R) (c : I → R) (T : Finset I) (z : R) :
    (L + Matrix.of fun i j => (c i * (if i ∈ T then z else 1))*B i j).det =
    ∑ K : Finset I, z^(K ∩ T).card * ((∏ i ∈ K, c i) *
      (Matrix.of (K.piecewise (fun i => B i) (fun i => L i))).det) := by
  classical
  let D := (Matrix.detRowAlternating : (I → R) [⋀^I]→ₗ[R] R)
  let u (i : I) := c i * (if i ∈ T then z else 1)
  let U := fun i : I => u i • B i
  let V := fun i : I => L i
  have eqn : L + (Matrix.of fun i j => (c i*(if i ∈ T then z else 1))*B i j) =
      Matrix.of (U+V) := by ext i j; exact add_comm _ _
  have split : (Matrix.of (U+V)).det = ∑ K : Finset I, D (K.piecewise U V) :=
    D.map_add_univ U V
  rw [eqn,split]
  apply sum_congr rfl
  intro K _
  let v := K.piecewise (fun i => B i) (fun i => L i)
  let r (i : I) := if i ∈ K then u i else 1
  have piece : K.piecewise U V = fun i => r i • v i := by
    funext i; by_cases hi : i ∈ K <;> simp [U,V,v,r,Finset.piecewise,hi]
  rw [piece,D.map_smul_univ]
  have weight : (∏ i, r i) = (∏ i ∈ K,c i)*z^(K ∩ T).card := by
    simp only [r,u,prod_ite_mem,univ_inter,prod_mul_distrib,prod_const]
  rw [weight,smul_eq_mul]
  change ((∏ i ∈ K,c i)*z^(K ∩ T).card)*(Matrix.of v).det =
    z^(K ∩ T).card*((∏ i ∈ K,c i)*(Matrix.of v).det)
  ring

end JaegerSplit

namespace JaegerPivotRank
open JaegerPivot
variable {n : ℕ}
open Finset Matrix

def leftRows (A : Matrix (Fin n) (Fin n) F) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F := fromBlocks 1 0 A 0
def rightRows (A : Matrix (Fin n) (Fin n) F) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F := fromBlocks 0 1 0 A
def mask (A : Matrix (Fin n) (Fin n) F) (K : Finset (Fin n ⊕ Fin n)) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F :=
  K.piecewise (rightRows A) (leftRows A)

private def rowCoeff (t : F) : (Fin n ⊕ Fin n) → F := Sum.elim (fun _ => -1) (fun _ => t)
private def amplitude (K : Finset (Fin n ⊕ Fin n)) (t : F) : F := ∏ i ∈ K, rowCoeff t i

private theorem block_pencil (A : Matrix (Fin n) (Fin n) F) (S T : Finset (Fin n)) (z t : F) :
    (pencil A S T z t).det =
    (leftRows A + (Matrix.of fun i j => rowCoeff t i * mark (S.disjSum T) z i *
      rightRows A i j)).det := by
  have mat : leftRows A + (Matrix.of fun i j => rowCoeff t i * mark (S.disjSum T) z i *
      rightRows A i j) = fromBlocks 1 (-diagonal (mark S z)) A
        (diagonal (fun i => t*mark T z i) * A) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [leftRows,rightRows,rowCoeff]
      | inr j => by_cases eqn : i = j <;> simp [leftRows,rightRows,rowCoeff,mark,diagonal_apply,eqn] <;> split <;> rfl
    | inr i =>
      cases j <;> simp [leftRows,rightRows,rowCoeff,mark,diagonal_mul,mul_assoc]
  rw [mat,det_fromBlocks_one₁₁]
  congr 1
  ext i j
  simp [pencil,Matrix.mul_neg,diagonal_mul,mul_diagonal]
  ring

theorem mask_expansion (A : Matrix (Fin n) (Fin n) F) (S T : Finset (Fin n)) (z t : F) :
    (pencil A S T z t).det = ∑ K : Finset (Fin n ⊕ Fin n), z^(K ∩ S.disjSum T).card *
      (amplitude K t * (mask A K).det) := by
  rw [block_pencil]
  exact JaegerSplit.expand (leftRows A) (rightRows A) (rowCoeff t) (S.disjSum T) z

private theorem extract_zero_of_masks (A : Matrix (Fin n) (Fin n) F) (S T : Finset (Fin n))
    (pat : pattern S.card T.card)
    (bad : ∀ K : Finset (Fin n ⊕ Fin n), (K ∩ S.disjSum T).card = target S.card T.card → (mask A K).det=0)
    (t : F) : extract (target S.card T.card) (fun z t => (pencil A S T z t).det) t = 0 := by
  classical
  unfold extract
  simp_rw [mask_expansion,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro K _
  by_cases eqn : (K ∩ S.disjSum T).card = target S.card T.card
  · simp [bad K eqn]
  · simp_rw [← mul_assoc,← Finset.sum_mul]
    have bound := (card_le_card (inter_subset_right (s₁ := K) (s₂ := S.disjSum T))).trans_eq
      (card_disjSum S T)
    simp only [filter_vanish _ _ _ pat bound eqn,zero_mul]

theorem exists_balanced_mask (A : Matrix (Fin n) (Fin n) F) (S T : Finset (Fin n)) (pat : pattern S.card T.card)
    (dim : 7 ≤ n) (unit : IsUnit A.det) (singular : (pencil A S T 0 1).det=0) :
    ∃ K : Finset (Fin n ⊕ Fin n), (K ∩ S.disjSum T).card = target S.card T.card ∧ (mask A K).det ≠ 0 := by
  classical
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  by_contra! bad
  have extc (t : F) : extract (target S.card T.card)
      (fun z t => normalize n t * (pencil A S T z t).det) t = 0 := by
    calc
      _ = normalize n t * extract (target S.card T.card) (fun z t => (pencil A S T z t).det) t := by
        unfold extract; rw [mul_sum]; apply sum_congr rfl
        intro z _; ring
      _ = 0 := by rw [extract_zero_of_masks A S T pat bad,mul_zero]
  have h := pencil_score A S T pat (by simpa using dim)
  simp only [score,Fintype.card_fin,singular,extc,mul_zero,add_zero] at h
  exact unit.ne_zero h.symm

end JaegerPivotRank

namespace JaegerCounting
open Finset







end JaegerCounting

open Module
open scoped BigOperators

namespace JaegerMoment

variable {F V W : Type*} [Field F] [Fintype F]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup W] [Module F W] [FiniteDimensional F W]


section Coordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def dotDual (F : Type*) [Field F] (ι : Type*)
    [Fintype ι] [DecidableEq ι] : (ι → F) ≃ₗ[F] Module.Dual F (ι → F) :=
  (Pi.basisFun F ι).toDualEquiv

private theorem dotDual_apply (x y : ι → F) : dotDual F ι x y = dotProduct x y := by
  let b := Pi.basisFun F ι
  let f : Module.Dual F (ι → F) :=
    { toFun := fun z => dotProduct x z
      map_add' := fun v w => by simp [dotProduct, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        exact mul_left_comm (x i) r (v i) }
  have h : b.toDual x = f := by
    apply b.ext
    intro i
    rw [Basis.toDual_apply_left]
    simp only [b, Pi.basisFun_apply, Pi.basisFun_repr]
    change x i = dotProduct x (Pi.single i (1 : F))
    rw [dotProduct_single_one]
  change b.toDualEquiv x y = _
  rw [Basis.toDualEquiv_apply, h]
  rfl

private def projection (C : Submodule F (ι → F)) (s : Finset ι) : C →ₗ[F] (s → F) where
  toFun x i := x.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def extendZero (s : Finset ι) (x : s → F) (i : ι) : F :=
  if hi : i ∈ s then x ⟨i, hi⟩ else 0

private theorem dotProduct_extendZero (s : Finset ι) (x : s → F) (y : ι → F) :
    dotProduct (extendZero s x) y = dotProduct x (fun i : s => y i) := by
  classical
  unfold dotProduct
  calc
    _ = ∑ i ∈ s, extendZero s x i * y i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      simp [extendZero, hi]
    _ = ∑ i : s, extendZero s x i * y i := (Finset.sum_coe_sort _ _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp [extendZero, i.property]

private theorem extendZero_restrict (s : Finset ι) (y : ι → F)
    (h : ∀ i ∉ s, y i = 0) : extendZero s (fun i : s => y i) = y := by
  funext i
  by_cases hi : i ∈ s
  · simp [extendZero, hi]
  · simp [extendZero, hi, h i hi]


private noncomputable def supportedDualEquiv (C : Submodule F (ι → F)) (s : Finset ι) :
    ↥(projection C s).dualMap.ker ≃
      {y : ι → F // (∀ i ∉ s, y i = 0) ∧ ∀ x : C, dotProduct y x.val = 0} where
  toFun z := ⟨extendZero s ((dotDual F s).symm z.val), by
    refine ⟨fun i hi => by simp [extendZero, hi], ?_⟩
    intro x
    rw [dotProduct_extendZero, ← dotDual_apply, LinearEquiv.apply_symm_apply]
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp z.property) x⟩
  invFun y := ⟨dotDual F s (fun i : s => y.val i), LinearMap.mem_ker.mpr (by
    ext x
    change dotDual F s (fun i : s => y.val i) (fun i : s => x.val i) = 0
    rw [dotDual_apply, ← dotProduct_extendZero, extendZero_restrict s _ y.property.1]
    exact y.property.2 x)⟩
  left_inv z := by
    apply Subtype.ext
    apply (dotDual F s).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    funext i
    simp [extendZero, i.property]
  right_inv y := by
    apply Subtype.ext
    change extendZero s ((dotDual F s).symm (dotDual F s (fun i : s => y.val i))) = y.val
    rw [LinearEquiv.symm_apply_apply, extendZero_restrict s _ y.property.1]



end Coordinates

end JaegerMoment




open scoped BigOperators
open Finset

namespace JaegerMoment

variable {I J X Y : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype X] [Fintype Y]






end JaegerMoment


namespace JaegerMoment

open Finset Module
open scoped BigOperators


variable {F I J : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]


def supportPositions {K : Type*} [Fintype K] (v : K → F) : Finset K :=
  univ.filter fun i => v i ≠ 0





end JaegerMoment


namespace JaegerMoment

open Finset Module
open scoped BigOperators

variable {F I J : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def blockWeights (v : I ⊕ J → F) : ℕ × ℕ :=
  ((supportPositions (v ∘ Sum.inl)).card, (supportPositions (v ∘ Sum.inr)).card)

def weightTable {X : Type*} [Fintype X] (words : X → I ⊕ J → F) (w : ℕ × ℕ) : ℕ :=
  (univ.filter fun x => blockWeights (words x) = w).card





end JaegerMoment


namespace JaegerMoment

open Finset Module Matrix
open scoped BigOperators

variable {F I J : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def graphWord (A : Matrix J I F) (x : I → F) : I ⊕ J → F :=
  Sum.elim x (A.mulVec x)

def dualWord (A : Matrix J I F) (y : J → F) : I ⊕ J → F :=
  Sum.elim (-(vecMul y A)) y







end JaegerMoment


namespace JaegerMoment

open Finset
open scoped BigOperators

variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]




variable {J : Type*} [Fintype J] [DecidableEq J]


end JaegerMoment



namespace JaegerMoment

open Finset Matrix
open scoped BigOperators

variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]






end JaegerMoment




namespace JaegerMoment

open Finset Matrix
open scoped BigOperators

variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]



end JaegerMoment




namespace JaegerMoment

open Finset Matrix
open scoped BigOperators

variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]




end JaegerMoment




namespace JaegerMoment

open Finset Matrix
open scoped BigOperators

variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]





end JaegerMoment



namespace JaegerMoment

open Finset

variable {F I : Type*} [Field F] [Fintype F] [Fintype I] [DecidableEq I] [DecidableEq F]


end JaegerMoment

namespace JaegerPrimal
open Finset Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- A parameter on an affine line avoids all moving coordinate zeros
when there are fewer moving coordinates than field elements. -/
theorem avoid_line_zeros {I : Type*} [Fintype I] (x v : I → F)
    (fixed : ∀ i, v i = 0 → x i ≠ 0)
    (few : (univ.filter (fun i => v i ≠ 0)).card < Fintype.card F) :
    ∃ t : F, ∀ i, x i + t * v i ≠ 0 := by
  classical
  let moving := univ.filter (fun i => v i ≠ 0)
  let bad := moving.image (fun i => -x i / v i)
  have hlt : bad.card < (univ : Finset F).card := by
    rw [card_univ]
    exact card_image_le.trans_lt few
  obtain ⟨t,_,h⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨t, fun i => ?_⟩
  by_cases vi : v i = 0
  · simpa [vi] using fixed i vi
  · intro zero
    apply h
    apply mem_image.mpr
    refine ⟨i,by simpa [moving] using vi,?_⟩
    apply (div_eq_iff vi).mpr
    exact (neg_eq_of_add_eq_zero_right zero)

private def insertZero {n : ℕ} (i : Fin (n+1)) :
    (Fin n → F) →ₗ[F] (Fin (n+1) → F) where
  toFun x := i.insertNth 0 x
  map_add' x y := by funext k; induction k using i.succAboveCases <;> simp
  map_smul' a x := by funext k; induction k using i.succAboveCases <;> simp

private def projectAway {n : ℕ} (r : Fin (n+1)) (w : Fin (n+1) → F) :
    (Fin (n+1) → F) →ₗ[F] (Fin n → F) where
  toFun y k := y (r.succAbove k) - (w (r.succAbove k) / w r) * y r
  map_add' x y := by funext k; simp [mul_add]; ring
  map_smul' a x := by funext k; simp; ring

/-- For a nonzero direction, if the combined support of the direction and
its image has size less than the field, a solution one dimension lower lifts. -/
theorem transfer_sparse_direction {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) F)
    (hA : IsUnit A.det) (v : Fin (n+1) → F) (hv : v ≠ 0)
    (few : (univ.filter (fun k => v k ≠ 0)).card +
      (univ.filter (fun k => A.mulVec v k ≠ 0)).card < Fintype.card F)
    (smaller : ∀ M : Matrix (Fin n) (Fin n) F, IsUnit M.det →
      ∃ x y : Fin n → F, (∀ l, x l ≠ 0) ∧ (∀ l, y l ≠ 0) ∧ M.mulVec x=y) :
    ∃ x y : Fin (n+1) → F, (∀ l, x l ≠ 0) ∧ (∀ l, y l ≠ 0) ∧ A.mulVec x=y := by
  classical
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr (A.isUnit_iff_isUnit_det.mpr hA)
  let w := A.mulVec v
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨r,hr⟩ : ∃ r, w r ≠ 0 := by
    by_contra! h
    apply hv
    apply inj
    simpa using (show w = 0 from funext h)
  let E := insertZero (F:=F) i
  let L := (projectAway r w).comp (A.mulVecLin.comp E)
  let M := L.toMatrix'
  have mval (x : Fin n → F) (k : Fin n) :
      M.mulVec x k = A.mulVec (E x) (r.succAbove k) -
        (w (r.succAbove k)/w r)*A.mulVec (E x) r := congrFun (L.toMatrix'_mulVec x) k
  have injM : Function.Injective M.mulVec := by
    change Function.Injective M.mulVecLin
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    let y := A.mulVec (E x)
    let t := y r / w r
    have hy : y = t • w := by
      funext l
      refine r.succAboveCases ?_ (fun k => ?_) l
      · change y r = y r / w r * w r
        field_simp
      · have hk := congrFun hx k
        change M.mulVec x k = 0 at hk
        rw [mval] at hk
        change y (r.succAbove k) - (w (r.succAbove k)/w r) * y r = 0 at hk
        change y (r.succAbove k) = (y r / w r) * w (r.succAbove k)
        rw [sub_eq_zero.mp hk]
        ring
    have hxv : E x = t • v := inj (by rw [Matrix.mulVec_smul]; exact hy)
    have hti := congrFun hxv i
    change i.insertNth (α := fun _ => F) 0 x i = t * v i at hti
    rw [Fin.insertNth_apply_same] at hti
    have ht := (mul_eq_zero.mp hti.symm).resolve_right hi
    funext k
    have hk := congrFun hxv (i.succAbove k)
    simpa [E,insertZero,ht] using hk
  obtain ⟨x,y,hx,hy,hxy⟩ := smaller M
    (M.isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp injM))
  let u := E x
  let z := A.mulVec u
  let X := Sum.elim u z
  let V := Sum.elim v w
  have fixed : ∀ k, V k = 0 → X k ≠ 0 := by
    intro k
    cases k with
    | inl k =>
      change v k = 0 → E x k ≠ 0
      refine i.succAboveCases (fun h => (hi h).elim) (fun j _ => ?_) k
      simpa [E,insertZero] using hx j
    | inr k =>
      change w k = 0 → z k ≠ 0
      refine r.succAboveCases (fun h => (hr h).elim) (fun j hj => ?_) k
      have eqn := (mval x j).symm.trans (congrFun hxy j)
      simpa [z,u,hj] using (show A.mulVec (E x) (r.succAbove j) -
        (w (r.succAbove j)/w r)*A.mulVec (E x) r ≠ 0 from eqn ▸ hy j)
  have few' : (univ.filter (fun k => V k ≠ 0)).card < Fintype.card F := by
    have split : univ.filter (fun k => V k ≠ 0) =
        (univ.filter (fun k => v k ≠ 0)).disjSum (univ.filter (fun k => w k ≠ 0)) := by
      ext k
      cases k <;> simp [V]
    rw [split,Finset.card_disjSum]
    exact few
  obtain ⟨t,ht⟩ := avoid_line_zeros X V fixed few'
  exact ⟨u + t • v,z + t • w,fun k => ht (.inl k),fun k => ht (.inr k),
    by rw [Matrix.mulVec_add,Matrix.mulVec_smul]⟩

end JaegerPrimal

namespace JaegerForms
open Module Matrix
variable {F I J V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Any independent family of linear forms is part of a coordinate system. -/
theorem complete_forms (f : I → Module.Dual F V) (hf : LinearIndependent F f) :
    ∃ E : V ≃ₗ[F] (Fin (finrank F V) → F),
      ∀ i, ∃ k, ∀ x, E x k = f i x := by
  classical
  let h := hf.linearIndepOn_id
  let s := h.extend (Set.subset_univ (Set.range f))
  let b : Basis s F (Module.Dual F V) := Basis.extend h
  let := Fintype.ofFinite s
  have hc : Fintype.card s = finrank F V := by
    rw [← finrank_eq_card_basis b,Subspace.dual_finrank_eq]
  let e := Fintype.equivFinOfCardEq hc
  let b' := b.reindex e
  let E := (Module.evalEquiv F V).trans (b'.constr (M' := F) F).symm
  refine ⟨E,fun i => ?_⟩
  let j : s := ⟨f i,h.subset_extend _ (Set.mem_range_self i)⟩
  refine ⟨e j,fun x => ?_⟩
  change (b'.constr F).symm (Module.evalEquiv F V x) (e j) = _
  rw [Basis.constr_symm_apply]
  change (b.reindex e (e j)) x = _
  rw [Basis.reindex_apply,Equiv.symm_apply_apply]
  exact congrArg (fun l : Module.Dual F V => l x) (Basis.extend_apply_self h j)

/-- The square-matrix nowhere-zero theorem in dimension dim V implies the
corresponding result for two independent families of forms on V. -/
theorem avoid_two_families (f : I → Module.Dual F V) (g : J → Module.Dual F V)
    (hf : LinearIndependent F f) (hg : LinearIndependent F g)
    (hn : ∀ A : Matrix (Fin (finrank F V)) (Fin (finrank F V)) F, IsUnit A.det →
      ∃ x y, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y) :
    ∃ u : V, (∀ i, f i u ≠ 0) ∧ ∀ j, g j u ≠ 0 := by
  classical
  obtain ⟨E,he⟩ := complete_forms f hf
  obtain ⟨G,hg'⟩ := complete_forms g hg
  let L := E.symm.trans G
  let A := L.toLinearMap.toMatrix'
  have act (v) : A.mulVec v = L v := L.toLinearMap.toMatrix'_mulVec v
  have inj : Function.Injective A.mulVec := fun x y eqn =>
    L.injective (by simpa only [act] using eqn)
  obtain ⟨x,y,hx,hy,hxy⟩ := hn A (A.isUnit_iff_isUnit_det.mp
    (Matrix.mulVec_injective_iff_isUnit.mp inj))
  refine ⟨E.symm x,fun i => ?_,fun j => ?_⟩
  · obtain ⟨k,hk⟩ := he i
    rw [← hk,E.apply_symm_apply]
    exact hx k
  · obtain ⟨k,hk⟩ := hg' j
    rw [← hk]
    change L x k ≠ 0
    rw [← act,hxy]
    exact hy k

/-- Restricting to two hyperplanes preserves prescribed coordinates when
each equation has its own correcting vector in the coordinate kernel. -/
theorem restrict_two_surjective {W : Type*} [AddCommGroup W] [Module F W]
    (Z : V →ₗ[F] W) (hZ : Function.Surjective Z) (L K : Module.Dual F V)
    (p v : V) (hp : Z p = 0) (hv : Z v = 0)
    (hlp : L p ≠ 0) (hlv : L v = 0) (hkv : K v ≠ 0) :
    Function.Surjective (Z.comp (LinearMap.ker L ⊓ LinearMap.ker K).subtype) := by
  intro a
  obtain ⟨u,hu⟩ := hZ a
  let z := u - (L u / L p) • p
  have hz : L z = 0 := by simp [z,div_mul_cancel₀ _ hlp]
  have hza : Z z = a := by simp [z,hu,hp]
  let t := z - (K z / K v) • v
  have hlt : L t = 0 := by simp [t,hz,hlv]
  have hkt : K t = 0 := by simp [t,div_mul_cancel₀ _ hkv]
  exact ⟨⟨t,hlt,hkt⟩,by change Z t = a; simp [t,hza,hv]⟩

/-- Coordinate forms of a surjective linear map are independent. -/
theorem independent_coordinates [Fintype I] (Z : V →ₗ[F] (I → F))
    (hZ : Function.Surjective Z) :
    LinearIndependent F (fun i => (LinearMap.proj i).comp Z) := by
  classical
  let b := Pi.basisFun F I
  have h := b.dualBasis.linearIndependent.map' Z.dualMap
    (LinearMap.ker_eq_bot.mpr (LinearMap.dualMap_injective_of_surjective hZ))
  have eqn : (fun i : I => (LinearMap.proj i).comp Z) = (Z.dualMap ∘ b.dualBasis) := by
    funext i
    ext x
    change Z x i = b.dualBasis i (Z x)
    rw [Basis.dualBasis_apply]
    exact (Pi.basisFun_repr F I (Z x) i).symm
  rw [eqn]
  exact h

end JaegerForms

namespace JaegerMoving
open Finset Matrix

theorem exists_good_pair {I J : Type*} [Fintype I] [Fintype J]
    (P Q : I → J → Prop)
    (hp : ∀ i k j, P i j → P k j → i=k) (hq : ∀ i j l, Q i j → Q i l → j=l)
    (wide : Fintype.card I + Fintype.card J < Fintype.card I * Fintype.card J) :
    ∃ i j, ¬ P i j ∧ ¬ Q i j := by
  classical
  let s := (univ : Finset (I × J)).filter (fun p => P p.1 p.2)
  let t := (univ : Finset (I × J)).filter (fun p => Q p.1 p.2)
  have hs : s.card ≤ Fintype.card J := by
    rw [← card_univ]
    apply card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _)
    intro a ha b hb eqn
    exact Prod.ext (hp _ _ _ (mem_filter.mp ha).2 (eqn ▸ (mem_filter.mp hb).2)) eqn
  have ht : t.card ≤ Fintype.card I := by
    rw [← card_univ]
    apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
    intro a ha b hb eqn
    exact Prod.ext eqn (hq _ _ _ (mem_filter.mp ha).2 (eqn ▸ (mem_filter.mp hb).2))
  have lt : (s ∪ t).card < (univ : Finset (I × J)).card := by
    rw [card_univ,Fintype.card_prod]
    exact (card_union_le s t).trans_lt ((Nat.add_le_add hs ht).trans_lt (by omega))
  obtain ⟨⟨i,j⟩,_,h⟩ := exists_mem_notMem_of_card_lt_card lt
  exact ⟨i,j,by simpa [s,t,not_or] using h⟩

variable {F N : Type*} [Field F] [DecidableEq F] [Fintype N] [DecidableEq N]
abbrev Moving (v : N → F) := {k : N // v k ≠ 0}

noncomputable def difference (A : Matrix N N F) (v : N → F)
    (i : Moving v) (j : Moving (A.mulVec v)) : Module.Dual F (N → F) :=
  (v i)⁻¹ • LinearMap.proj i.val - (A.mulVec v j)⁻¹ • ((LinearMap.proj j.val).comp A.mulVecLin)

theorem difference_apply (A : Matrix N N F) (v : N → F)
    (i : Moving v) (j : Moving (A.mulVec v)) (x : N → F) :
    difference A v i j x = x i / v i - A.mulVec x j / A.mulVec v j := by
  simp [difference,div_eq_inv_mul]

/-- Select a pair whose normalized difference can be corrected by varying
moving coordinates in either the input basis or the output basis. -/
theorem select_pair (A B : Matrix N N F) (hAB : A*B=1) (v : N → F)
    (wide : Fintype.card (Moving v) + Fintype.card (Moving (A.mulVec v)) <
      Fintype.card (Moving v) * Fintype.card (Moving (A.mulVec v))) :
    ∃ (i : Moving v) (j : Moving (A.mulVec v)),
      (∃ k : Moving v, difference A v i j (Pi.single k.val 1) ≠ 0) ∧
      ∃ l : Moving (A.mulVec v), difference A v i j (B.mulVec (Pi.single l.val 1)) ≠ 0 := by
  classical
  let P (i : Moving v) (j : Moving (A.mulVec v)) :=
    ∀ k : Moving v, difference A v i j (Pi.single k.val 1) = 0
  let Q (i : Moving v) (j : Moving (A.mulVec v)) :=
    ∀ l : Moving (A.mulVec v), difference A v i j (B.mulVec (Pi.single l.val 1)) = 0
  have hp i k j (hi : P i j) (hk : P k j) : i = k := by
    by_contra h
    have hne : k.val ≠ i.val := fun e => h (Subtype.ext e.symm)
    have a := hi i
    have b := hk i
    rw [difference_apply,Pi.single_eq_same] at a
    rw [difference_apply,Pi.single_eq_of_ne hne] at b
    simp only [zero_div,zero_sub,neg_eq_zero] at b
    rw [b,sub_zero] at a
    exact (one_div_ne_zero i.property) a
  have hq i j l (hj : Q i j) (hl : Q i l) : j = l := by
    by_contra h
    have hne : l.val ≠ j.val := fun e => h (Subtype.ext e.symm)
    have a := hj j
    have b := hl j
    rw [difference_apply,Matrix.mulVec_mulVec,hAB,Matrix.one_mulVec,Pi.single_eq_same] at a
    rw [difference_apply,Matrix.mulVec_mulVec,hAB,Matrix.one_mulVec,Pi.single_eq_of_ne hne] at b
    simp only [zero_div,sub_zero] at b
    rw [b,zero_sub,neg_eq_zero] at a
    exact (one_div_ne_zero j.property) a
  obtain ⟨i,j,hi,hj⟩ := exists_good_pair P Q hp hq wide
  exact ⟨i,j,by simpa [P] using hi,by simpa [Q] using hj⟩

end JaegerMoving

namespace JaegerMoving
open Finset Matrix Module
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem avoid_line_with_repeat {I : Type*} [Fintype I] (x v : I → F)
    (fixed : ∀ i, v i = 0 → x i ≠ 0)
    (few : (univ.filter (fun i => v i ≠ 0)).card ≤ Fintype.card F)
    (i j : I) (hne : i ≠ j) (hi : v i ≠ 0) (hj : v j ≠ 0)
    (same : x i / v i = x j / v j) : ∃ t : F, ∀ k, x k + t*v k ≠ 0 := by
  classical
  let s := univ.filter (fun k => v k ≠ 0)
  let f := fun k => -(x k / v k)
  have lt : (s.image f).card < s.card := by
    apply lt_of_le_of_ne card_image_le
    intro eqn
    apply hne
    exact (card_image_iff.mp eqn) (by simpa [s] using hi) (by simpa [s] using hj)
      (congrArg Neg.neg same)
  obtain ⟨t,_,ht⟩ := exists_mem_notMem_of_card_lt_card
    (show (s.image f).card < (univ : Finset F).card by simpa using lt.trans_le few)
  refine ⟨t,fun k => ?_⟩
  by_cases hk : v k = 0
  · simpa [hk] using fixed k hk
  · intro hz
    apply ht
    apply mem_image.mpr
    refine ⟨k,by simpa [s] using hk,?_⟩
    change -(x k / v k) = t
    rw [← neg_div]
    exact (div_eq_iff hk).mpr (neg_eq_of_add_eq_zero_right hz)

private abbrev Fixed {N : Type*} (v : N → F) := {k : N // v k = 0}

private def keepFixed {N : Type*} (v : N → F) : (N → F) →ₗ[F] (Fixed v → F) :=
  LinearMap.pi (fun i : Fixed v => LinearMap.proj i.val)

private theorem keepFixed_surjective {N : Type*} (v : N → F) :
    Function.Surjective (keepFixed v) := by
  intro y
  refine ⟨fun k => if h : v k = 0 then y ⟨k,h⟩ else 0,?_⟩
  funext k
  exact dif_pos k.property

private theorem keepFixed_zero {N : Type*} (v : N → F) : keepFixed v v = 0 :=
  funext fun k => k.property

private theorem keepFixed_single {N : Type*} [DecidableEq N] (v : N → F) (i : Moving v) :
    keepFixed v (Pi.single i.val 1) = 0 := by
  funext k
  apply Pi.single_eq_of_ne
  intro h
  exact i.property (h ▸ k.property)

/-- When the two supports together have at most q elements and their product
is larger than their sum, the affine line can be chosen with a repeated
forbidden parameter. A least-dimensional counterexample has no such direction. -/
theorem transfer_collision {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) (hAB : A*B=1)
    (v : Fin n → F)
    (few : Fintype.card (Moving v) + Fintype.card (Moving (A.mulVec v)) ≤ Fintype.card F)
    (wide : Fintype.card (Moving v) + Fintype.card (Moving (A.mulVec v)) <
      Fintype.card (Moving v) * Fintype.card (Moving (A.mulVec v)))
    (smaller : ∀ m < n, ∀ M : Matrix (Fin m) (Fin m) F, IsUnit M.det →
      ∃ x y, (∀ k, x k ≠ 0) ∧ (∀ k, y k ≠ 0) ∧ M.mulVec x = y) :
    ∃ x y, (∀ k, x k ≠ 0) ∧ (∀ k, y k ≠ 0) ∧ A.mulVec x = y := by
  classical
  let w := A.mulVec v
  obtain ⟨i,j,⟨k,hk⟩,⟨l,hl⟩⟩ := select_pair A B hAB v wide
  let L := difference A v i j
  let K : Module.Dual F (Fin n → F) := LinearMap.proj i.val
  let H := LinearMap.ker L ⊓ LinearMap.ker K
  have hLv : L v = 0 := by simp [L,difference_apply,div_self i.property,div_self j.property]
  have hKv : K v ≠ 0 := i.property
  have proper : H ≠ ⊤ := by
    intro eqn
    have hv : v ∈ H := eqn ▸ Submodule.mem_top
    exact hKv hv.2
  have dim : finrank F H < n := by simpa using Submodule.finrank_lt proper
  let X := (keepFixed v).comp H.subtype
  let Z := ((keepFixed w).comp A.mulVecLin).comp H.subtype
  have sx : Function.Surjective X := JaegerForms.restrict_two_surjective
    (keepFixed v) (keepFixed_surjective _) L K _ v (keepFixed_single v k)
    (keepFixed_zero v) hk hLv hKv
  have right (y : Fin n → F) : A.mulVec (B.mulVec y) = y := by
    rw [Matrix.mulVec_mulVec,hAB,Matrix.one_mulVec]
  have sa : Function.Surjective A.mulVecLin := fun y => ⟨B.mulVec y,right y⟩
  have sz : Function.Surjective Z := JaegerForms.restrict_two_surjective
    ((keepFixed w).comp A.mulVecLin) ((keepFixed_surjective w).comp sa) L K _ v
    (by change keepFixed w (A.mulVec (B.mulVec (Pi.single l.val 1))) = 0
        rw [right]; exact keepFixed_single w l)
    (keepFixed_zero w) hl hLv hKv
  obtain ⟨u,hu,hz⟩ := JaegerForms.avoid_two_families _ _
    (JaegerForms.independent_coordinates X sx) (JaegerForms.independent_coordinates Z sz)
    (smaller _ dim)
  let a := u.val
  let b := A.mulVec a
  let x := Sum.elim a b
  let d := Sum.elim v w
  have xfixed : ∀ t, d t = 0 → x t ≠ 0 := by
    intro t
    cases t with
    | inl t => exact fun h => hu ⟨t,h⟩
    | inr t => exact fun h => hz ⟨t,h⟩
  have ds : univ.filter (fun t => d t ≠ 0) =
      (univ.filter (fun t => v t ≠ 0)).disjSum (univ.filter (fun t => w t ≠ 0)) := by
    ext t
    cases t <;> simp [d]
  have size : (univ.filter (fun t => d t ≠ 0)).card ≤ Fintype.card F := by
    rw [ds,card_disjSum]
    simpa [Moving,Fintype.card_subtype,w] using few
  have match' : a i / v i = b j / w j := by
    have eqn : L a = 0 := u.property.1
    exact sub_eq_zero.mp ((difference_apply A v i j a).symm.trans eqn)
  obtain ⟨t,ht⟩ := avoid_line_with_repeat x d xfixed size (.inl i.val) (.inr j.val)
    (by simp) i.property j.property match'
  exact ⟨a + t • v,b + t • w,fun k => ht (.inl k),fun k => ht (.inr k),
    by rw [Matrix.mulVec_add,Matrix.mulVec_smul]⟩

end JaegerMoving

namespace JaegerMatrix
open JaegerCounting JaegerMoment Finset Matrix
instance : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev F := ZMod 5
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) F
abbrev W {n} (A : Mat n) := weightTable (graphWord A)
abbrev V {n} (A : Mat n) := weightTable (dualWord A)
abbrev Witness {n} (A : Mat n) :=
  ∃ x y, (∀ k, x k ≠ 0) ∧ (∀ k, y k ≠ 0) ∧ A.mulVec x = y
abbrev Good (n : ℕ) := ∀ A : Mat n, IsUnit A.det → Witness A






end JaegerMatrix

namespace JaegerRectangle
open Submodule Module
variable {F I U V : Type*} [Field F] [AddCommGroup U] [Module F U]
  [AddCommGroup V] [Module F V] [FiniteDimensional F U]

def slice (L D K : Module.Dual F U) : Submodule F (LinearMap.ker L) :=
  LinearMap.ker (D.comp (LinearMap.ker L).subtype) ⊓
    LinearMap.ker (K.comp (LinearMap.ker L).subtype)

def includeSlice (L D K : Module.Dual F U) : slice L D K →ₗ[F] U :=
  (LinearMap.ker L).subtype.comp (slice L D K).subtype

theorem avoid_surjective {I J : Type*} [Fintype I] [Fintype J]
    (X : U →ₗ[F] (I → F)) (Y : U →ₗ[F] (J → F))
    (sx : Function.Surjective X) (sy : Function.Surjective Y)
    (small : ∀ A : Matrix (Fin (finrank F U)) (Fin (finrank F U)) F, IsUnit A.det →
      ∃ x y, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y) :
    ∃ u : U, (∀ i, X u i ≠ 0) ∧ ∀ j, Y u j ≠ 0 :=
  JaegerForms.avoid_two_families _ _ (JaegerForms.independent_coordinates X sx)
    (JaegerForms.independent_coordinates Y sy) small

/-- Two independent restrictions on the moving coordinates can be imposed
while keeping the map to the fixed coordinates surjective. -/
theorem preserve (Z : U →ₗ[F] V) (sur : Function.Surjective Z) (L D K : Module.Dual F U)
    (vectors : I → U) (zero : ∀ i, Z (vectors i) = 0) (v : U) (zv : Z v = 0)
    (lv : L v = 0) (dv : D v = 0) (kv : K v ≠ 0)
    (first : (fun i => L (vectors i)) ≠ 0)
    (second : (fun i => D (vectors i)) ∉ span F {fun i => L (vectors i)}) :
    Function.Surjective (Z.comp (includeSlice L D K)) := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, L (vectors i) ≠ 0 := by
    by_contra! h
    exact first (funext h)
  let p := vectors i
  have hp : L p ≠ 0 := hi
  let a := D p / L p
  obtain ⟨j,hj⟩ : ∃ j, D (vectors j) ≠ a * L (vectors j) := by
    by_contra! h
    exact second (mem_span_singleton.mpr ⟨a,(funext h).symm⟩)
  let q := vectors j - (L (vectors j)/L p) • p
  have lq : L q = 0 := by simp [q,div_mul_cancel₀ _ hp]
  have dq : D q ≠ 0 := by
    intro h
    apply hj
    have eqn : D (vectors j) = (L (vectors j)/L p)*D p := sub_eq_zero.mp (by simpa [q] using h)
    rw [eqn]
    dsimp [a]
    ring
  have zq : Z q = 0 := by simp [q,p,zero]
  let E := LinearMap.ker L
  let Z' := Z.comp E.subtype
  have sur' : Function.Surjective Z' := by
    intro b
    obtain ⟨x,hx⟩ := sur b
    let y := x - (L x/L p) • p
    exact ⟨⟨y,by change L y = 0; simp [y,div_mul_cancel₀ _ hp]⟩,
      by change Z y = b; simp [y,p,zero,hx]⟩
  exact JaegerForms.restrict_two_surjective Z' sur' (D.comp E.subtype) (K.comp E.subtype)
    (⟨q,lq⟩ : E) (⟨v,lv⟩ : E) zq zv dq dv kv

/-- When two distinct pairs of moving forms have equal forbidden parameters,
their image has at least two fewer elements. -/
theorem two_repetitions {T S : Type*} [Fintype T] [DecidableEq T] [DecidableEq S]
    (f : T → S) (a b c d : T) (hab : a ≠ b) (hcd : c ≠ d)
    (different : ¬ ((a=c ∧ b=d) ∨ (a=d ∧ b=c))) (one : f a = f b) (two : f c = f d) :
    (Finset.univ.image f).card + 2 ≤ Fintype.card T := by
  classical
  have step (i j : T) (hij : i ≠ j) (hi : i ≠ c) (hi' : i ≠ d) (h : f i = f j) :
      (Finset.univ.image f).card + 2 ≤ Fintype.card T := by
    let s := (Finset.univ : Finset T).erase i
    have co : c ∈ s := Finset.mem_erase.mpr ⟨hi.symm,Finset.mem_univ _⟩
    have do' : d ∈ s := Finset.mem_erase.mpr ⟨hi'.symm,Finset.mem_univ _⟩
    have miss : (s.image f).card < s.card := by
      apply lt_of_le_of_ne Finset.card_image_le
      intro e
      exact hcd ((Finset.card_image_iff.mp e) co do' two)
    have same : (Finset.univ.image f) = s.image f := by
      ext y
      constructor
      · rintro hy
        obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hy
        by_cases hk : k = i
        · subst k
          exact Finset.mem_image.mpr ⟨j,by simp [s,hij.symm],h.symm⟩
        · exact Finset.mem_image.mpr ⟨k,by simp [s,hk],rfl⟩
      · exact fun hy => Finset.image_mono f (Finset.subset_univ _) hy
    have count := Finset.card_erase_add_one (s:=Finset.univ) (Finset.mem_univ i)
    change s.card + 1 = Finset.univ.card at count
    rw [Finset.card_univ] at count
    rw [same]
    omega
  by_cases h : a ≠ c ∧ a ≠ d
  · exact step a b hab h.1 h.2 one
  · apply step b a hab.symm _ _ one.symm <;> grind

end JaegerRectangle

namespace JaegerEdges
open Submodule
variable {F U V T : Type*} [Field F] [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]

def edge (f : T → U) (e : T × T) := f e.1 - f e.2
def rich (F : Type*) [Field F] {U T : Type*} [AddCommGroup U] [Module F U] (f : T → U) :=
  ∀ u : U, ∃ e, edge f e ∉ span F {u}

theorem line_eq {u v : U} (hu : u ≠ 0) (hm : u ∈ span F {v}) : span F {u} = span F {v} := by
  obtain ⟨c,hc⟩ := mem_span_singleton.mp hm
  have hn : c ≠ 0 := by rintro rfl; simp_all
  apply le_antisymm (by rw [span_singleton_le_iff_mem]; exact hm)
  rw [span_singleton_le_iff_mem]
  exact mem_span_singleton.mpr ⟨c⁻¹,by rw [← hc,smul_smul,inv_mul_cancel₀ hn,one_smul]⟩

theorem rich_of_triangle (f : T → U) (a b : T × T)
    (ha : edge f a ≠ 0) (hb : edge f b ∉ span F {edge f a}) : rich F f := by
  intro u
  by_cases h : edge f a ∈ span F {u}
  · refine ⟨b,?_⟩
    rwa [← line_eq ha h]
  · exact ⟨a,h⟩

private theorem all_edges (f : T → U) (g : T → V) (D : Submodule F U)
    (varies : ∃ e, edge g e ≠ 0)
    (cross : ∀ e, edge g e ≠ 0 → edge f e ∈ D) (e : T × T) : edge f e ∈ D := by
  obtain ⟨a,b⟩ := e
  by_cases h : g a = g b
  · obtain ⟨⟨c,d⟩,hne⟩ := varies
    obtain ⟨k,hk⟩ : ∃ k, g a ≠ g k := by
      by_contra! same
      exact hne (sub_eq_zero.mpr ((same c).symm.trans (same d)))
    have one := cross (a,k) (sub_ne_zero.mpr hk)
    have two := cross (b,k) (sub_ne_zero.mpr (h ▸ hk))
    have hd := D.sub_mem one two
    simpa [edge,sub_sub_sub_cancel_right] using hd
  · exact cross (a,b) (sub_ne_zero.mpr h)

private theorem varies (f : T → U) (h : rich F f) : ∃ e, edge f e ≠ 0 := by
  obtain ⟨e,he⟩ := h 0
  exact ⟨e,fun hz => he (by rw [hz]; exact zero_mem _)⟩

private theorem cross_outside (f : T → U) (g : T → V) (hf : rich F f) (hg : rich F g)
    (u : U) : ∃ e, edge g e ≠ 0 ∧ edge f e ∉ span F {u} := by
  by_contra! h
  obtain ⟨e,he⟩ := hf u
  exact he (all_edges f g _ (varies g hg) h e)

/-- Two configurations each spanning at least two affine directions have
two edges whose differences are independent in both configurations. -/
theorem independent_edges (f : T → U) (g : T → V) (hf : rich F f) (hg : rich F g) :
    ∃ a b : T × T, edge f a ≠ 0 ∧ edge g a ≠ 0 ∧
      edge f b ∉ span F {edge f a} ∧ edge g b ∉ span F {edge g a} := by
  obtain ⟨a,ga,fa'⟩ := cross_outside f g hf hg 0
  have fa : edge f a ≠ 0 := fun h => fa' (by rw [h]; exact zero_mem _)
  obtain ⟨b,gb,fb⟩ := cross_outside f g hf hg (edge f a)
  by_cases good : edge g b ∈ span F {edge g a}
  · obtain ⟨c,fc,gc⟩ := cross_outside g f hg hf (edge g a)
    by_cases ca : edge f c ∈ span F {edge f a}
    · refine ⟨b,c,fun h => fb (by rw [h]; exact zero_mem _),gb,?_,?_⟩
      · intro cb
        apply fb
        rw [← line_eq fc ca,line_eq fc cb]
        exact mem_span_singleton_self _
      · rwa [line_eq gb good]
    · exact ⟨a,c,fa,ga,ca,gc⟩
  · exact ⟨a,b,fa,ga,fb,good⟩

end JaegerEdges

namespace JaegerRectangle
open JaegerEdges JaegerMoving Submodule Matrix Module
variable {F N : Type*} [Field F] [Fintype N] [DecidableEq N]

private theorem rich_coordinates {P T : Type*} [Fintype P] [DecidableEq P]
    (f : T → P → F) (label : P → T) (c : P → F) (nz : ∀ i, c i ≠ 0)
    (atLabel : ∀ i k, f (label i) k = if i = k then c i else 0)
    (three : 2 < Fintype.card P) : rich F f := by
  obtain ⟨i,j,k,hij,hik,hjk⟩ := Fintype.two_lt_card_iff.mp three
  apply rich_of_triangle f (label i,label j) (label i,label k)
  · intro h
    have eqn := congrFun h i
    simpa [edge,atLabel,hij.symm,nz] using eqn
  · intro h
    obtain ⟨a,ha⟩ := mem_span_singleton.mp h
    have h := congrFun ha k
    simpa [edge,atLabel,hik,hjk,nz] using h

abbrev Label (A : Matrix N N F) (v : N → F) := Moving v ⊕ Moving (A.mulVec v)
noncomputable def normal (A : Matrix N N F) (v : N → F) : Label A v → Module.Dual F (N → F)
  | .inl i => (v i)⁻¹ • LinearMap.proj i.val
  | .inr j => (A.mulVec v j)⁻¹ • (LinearMap.proj j.val).comp A.mulVecLin

theorem normal_at_v (A : Matrix N N F) (v : N → F) (e : Label A v) : normal A v e v = 1 := by
  cases e with
  | inl i => exact inv_mul_cancel₀ i.property
  | inr j => exact inv_mul_cancel₀ j.property

noncomputable def inputView (A : Matrix N N F) (v : N → F) (e : Label A v) (k : Moving v) : F :=
  normal A v e (Pi.single k.val 1)
noncomputable def outputView (A B : Matrix N N F) (v : N → F)
    (e : Label A v) (l : Moving (A.mulVec v)) : F :=
  normal A v e (B.mulVec (Pi.single l.val 1))

theorem rich_input [DecidableEq F] (A : Matrix N N F) (v : N → F) (three : 2 < Fintype.card (Moving v)) :
    rich F (inputView A v) := by
  classical
  apply rich_coordinates (inputView A v) Sum.inl (fun i : Moving v => (v i)⁻¹)
    (fun i => inv_ne_zero i.property) _ three
  intro i k
  change (v i)⁻¹ * (Pi.single k.val (1 : F) : N → F) i.val = _
  by_cases h : i = k
  · subst k
    simp
  · have ne : i.val ≠ k.val := fun e => h (Subtype.ext e)
    simp [h,Pi.single_eq_of_ne ne]

theorem rich_output [DecidableEq F] (A B : Matrix N N F) (hAB : A*B=1) (v : N → F)
    (three : 2 < Fintype.card (Moving (A.mulVec v))) : rich F (outputView A B v) := by
  classical
  apply rich_coordinates (outputView A B v) Sum.inr (fun j : Moving (A.mulVec v) => (A.mulVec v j)⁻¹)
    (fun j => inv_ne_zero j.property) _ three
  intro i k
  change (A.mulVec v i)⁻¹ * A.mulVec (B.mulVec (Pi.single k.val 1)) i.val = _
  rw [Matrix.mulVec_mulVec,hAB,Matrix.one_mulVec]
  by_cases h : i = k
  · subst k
    simp
  · have ne : i.val ≠ k.val := fun e => h (Subtype.ext e)
    simp [h,Pi.single_eq_of_ne ne]

end JaegerRectangle

namespace JaegerRectangle
open JaegerEdges JaegerMoving Submodule Matrix Module Finset
variable {F N : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype N] [DecidableEq N]

private def staticProj (v : N → F) : (N → F) →ₗ[F] ({i : N // v i = 0} → F) :=
  LinearMap.pi fun i => LinearMap.proj i.val
private theorem static_sur (v : N → F) : Function.Surjective (staticProj v) := by
  intro y
  exact ⟨fun k => if h : v k = 0 then y ⟨k,h⟩ else 0,funext fun k => dif_pos k.property⟩
private theorem static_v (v : N → F) : staticProj v v = 0 := funext fun k => k.property
private theorem static_single (v : N → F) (k : Moving v) : staticProj v (Pi.single k.val 1) = 0 := by
  funext l
  change (Pi.single k.val 1 : N → F) l.val = 0
  apply Pi.single_eq_of_ne
  intro eqn
  exact k.property (eqn ▸ l.property)

private theorem shift_nonzero {x v t : F} (hv : v ≠ 0) (ht : -(v⁻¹*x) ≠ t) :
    x + t*v ≠ 0 := by
  intro hz
  apply ht
  rw [← div_eq_inv_mul,← neg_div]
  exact (div_eq_iff hv).mpr (neg_eq_of_add_eq_zero_right hz)

private theorem lift_line {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (v x : Fin n → F)
    (a b : Label A v × Label A v)
    (few : Fintype.card (Moving v) + Fintype.card (Moving (A.mulVec v)) ≤ Fintype.card F + 1)
    (fa : edge (inputView A v) a ≠ 0)
    (fb : edge (inputView A v) b ∉ span F {edge (inputView A v) a})
    (aEq : normal A v a.1 x = normal A v a.2 x)
    (bEq : normal A v b.1 x = normal A v b.2 x)
    (fixX : ∀ k : {k // v k = 0}, x k.val ≠ 0)
    (fixY : ∀ k : {k // A.mulVec v k = 0}, A.mulVec x k.val ≠ 0) :
    ∃ x y, (∀ k, x k ≠ 0) ∧ (∀ k, y k ≠ 0) ∧ A.mulVec x = y := by
  classical
  let w := A.mulVec v
  let f := inputView A v
  let y := A.mulVec x
  let bad (e : Label A v) := -(normal A v e x)
  have badA : bad a.1 = bad a.2 := congrArg Neg.neg aEq
  have badB : bad b.1 = bad b.2 := congrArg Neg.neg bEq
  have distinctA : a.1 ≠ a.2 := by intro eqn; apply fa; simp [edge,eqn]
  have distinctB : b.1 ≠ b.2 := by intro eqn; apply fb; simp [edge,eqn]
  have different : ¬ ((a.1=b.1 ∧ a.2=b.2) ∨ (a.1=b.2 ∧ a.2=b.1)) := by
    rintro (⟨e₁,e₂⟩|⟨e₁,e₂⟩)
    · apply fb
      simpa [edge,e₁,e₂] using (mem_span_singleton_self (edge f a) :
        edge f a ∈ span F {edge f a})
    · apply fb
      have hn := (span F {edge f a}).neg_mem (mem_span_singleton_self _)
      simpa [edge,e₁,e₂] using hn
  have bound := two_repetitions bad a.1 a.2 b.1 b.2 distinctA distinctB different badA badB
  have card : Fintype.card (Label A v) = Fintype.card (Moving v) + Fintype.card (Moving w) :=
    Fintype.card_sum
  have limited : (univ.image bad).card + 2 ≤ Fintype.card F + 1 := bound.trans (by rw [card]; exact few)
  obtain ⟨t,_,ht⟩ := exists_mem_notMem_of_card_lt_card
    (show (univ.image bad).card < (univ : Finset F).card by rw [card_univ]; omega)
  have miss (e : Label A v) : bad e ≠ t := fun he => ht (mem_image.mpr ⟨e,mem_univ _,he⟩)
  refine ⟨x + t • v,y + t • w,?_,?_,by rw [Matrix.mulVec_add,Matrix.mulVec_smul]⟩
  · intro k
    by_cases h : v k = 0
    · have nonzero : x k ≠ 0 := fixX ⟨k,h⟩
      simpa [h] using nonzero
    · exact shift_nonzero h (miss (.inl ⟨k,h⟩))
  · intro k
    by_cases h : w k = 0
    · have nonzero : y k ≠ 0 := fixY ⟨k,h⟩
      simpa [h] using nonzero
    · exact shift_nonzero h (miss (.inr ⟨k,h⟩))

set_option maxHeartbeats 1200000 in
/-- Two coincidences of forbidden line parameters remove a direction whose
two supports both have at least three entries and total at most q+1. -/
theorem transfer_rectangle {n : ℕ} (A B : Matrix (Fin n) (Fin n) F) (hAB : A*B=1)
    (v : Fin n → F) (hi : 2 < Fintype.card (Moving v)) (ho : 2 < Fintype.card (Moving (A.mulVec v)))
    (few : Fintype.card (Moving v) + Fintype.card (Moving (A.mulVec v)) ≤ Fintype.card F + 1)
    (smaller : ∀ m < n, ∀ M : Matrix (Fin m) (Fin m) F, IsUnit M.det →
      ∃ x y, (∀ k, x k ≠ 0) ∧ (∀ k, y k ≠ 0) ∧ M.mulVec x = y) :
    ∃ x y, (∀ k, x k ≠ 0) ∧ (∀ k, y k ≠ 0) ∧ A.mulVec x = y := by
  classical
  let w := A.mulVec v
  let f := inputView A v
  let g := outputView A B v
  obtain ⟨a,b,fa,ga,fb,gb⟩ := independent_edges f g (rich_input A v hi) (rich_output A B hAB v ho)
  let L := normal A v a.1 - normal A v a.2
  let D := normal A v b.1 - normal A v b.2
  have lv : L v = 0 := by simp [L,normal_at_v]
  have dv : D v = 0 := by simp [D,normal_at_v]
  obtain ⟨i,_,_,_,_,_⟩ := Fintype.two_lt_card_iff.mp hi
  let K : Module.Dual F (Fin n → F) := LinearMap.proj i.val
  have kv : K v ≠ 0 := i.property
  let inc := includeSlice L D K
  let X := (staticProj v).comp inc
  let Y := ((staticProj w).comp A.mulVecLin).comp inc
  have sx : Function.Surjective X := preserve (staticProj v) (static_sur v) L D K
    (fun k : Moving v => Pi.single k.val 1) (static_single v) v (static_v v) lv dv kv fa fb
  have right (y : Fin n → F) : A.mulVec (B.mulVec y) = y := by
    rw [Matrix.mulVec_mulVec,hAB,Matrix.one_mulVec]
  have sa : Function.Surjective A.mulVecLin := fun y => ⟨B.mulVec y,right y⟩
  have sy : Function.Surjective Y := preserve ((staticProj w).comp A.mulVecLin)
    ((static_sur w).comp sa) L D K (fun l : Moving w => B.mulVec (Pi.single l.val 1))
    (fun l => by change staticProj w (A.mulVec (B.mulVec _)) = 0; rw [right]; exact static_single w l)
    v (static_v w) lv dv kv ga gb
  have proper : LinearMap.ker L ≠ ⊤ := by
    intro h
    apply fa
    funext k
    change L (Pi.single k.val 1) = 0
    exact (show Pi.single k.val 1 ∈ LinearMap.ker L by rw [h]; exact Submodule.mem_top)
  have dim : finrank F (slice L D K) < n := by
    have h := (Submodule.finrank_le (slice L D K)).trans_lt (Submodule.finrank_lt proper)
    simpa using h
  obtain ⟨u,hx,hy⟩ := avoid_surjective (F:=F) (U:=slice L D K)
    (I:={k // v k = 0}) (J:={k // w k = 0}) X Y sx sy (smaller _ dim)
  let x := inc u
  exact lift_line A v x a b few fa fb
    (sub_eq_zero.mp (show L x = 0 from u.val.property))
    (sub_eq_zero.mp (show D x = 0 from u.property.1)) hx hy

end JaegerRectangle

namespace JaegerMatrix
open JaegerCounting JaegerMoment Finset Matrix


end JaegerMatrix

namespace JaegerPivotRank
open JaegerPivot
variable {n : ℕ}
open Finset Matrix Module JaegerMoment

def values (A : Matrix (Fin n) (Fin n) F) (x : (Fin n) → F) : (Fin n ⊕ Fin n) → F := Sum.elim x (A.mulVec x)
def nzSet {I : Type*} [Fintype I] (x : I → F) : Finset I := univ.filter fun i => x i ≠ 0

private theorem pencil_kills (A : Matrix (Fin n) (Fin n) F) (v : (Fin n) → F) :
    let S := nzSet v; let T := nzSet (A.mulVec v)
    (pencil A S T 0 1).mulVec v = 0 := by
  classical
  funext i
  change (∑ j, (A i j * (mark (nzSet v) 0 j + 1*mark (nzSet (A.mulVec v)) 0 i))*v j)=0
  have identity (j : (Fin n)) : A i j * (mark (nzSet v) 0 j + 1*mark (nzSet (A.mulVec v)) 0 i)*v j =
      mark (nzSet (A.mulVec v)) 0 i * (A i j * v j) := by
    by_cases hz : v j = 0 <;> simp [hz,mark,nzSet] <;> ring
  simp_rw [identity]
  rw [← mul_sum]
  change mark (nzSet (A.mulVec v)) 0 i * (A.mulVec v i) = 0
  by_cases hi : A.mulVec v i = 0 <;> simp [hi,mark,nzSet]

theorem pencil_singular (A : Matrix (Fin n) (Fin n) F) (v : (Fin n) → F) (hv : v ≠ 0) :
    (pencil A (nzSet v) (nzSet (A.mulVec v)) 0 1).det = 0 := by
  let M := pencil A (nzSet v) (nzSet (A.mulVec v)) 0 1
  by_contra h
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr h
  have hz : M.mulVec v = 0 := pencil_kills A v
  apply hv
  calc
    _ = (M⁻¹*M).mulVec v := by rw [M.nonsing_inv_mul hu,one_mulVec]
    _ = 0 := by rw [← mulVec_mulVec,hz,mulVec_zero]

def projection (A : Matrix (Fin n) (Fin n) F) (K : Finset (Fin n ⊕ Fin n)) : ((Fin n) → F) →ₗ[F] (K → F) where
  toFun x k := values A x k.val
  map_add' x y := by funext k; obtain ⟨i,hi⟩ := k; cases i <;> simp [values,Matrix.mulVec_add]
  map_smul' c x := by funext k; obtain ⟨i,hi⟩ := k; cases i <;> simp [values,Matrix.mulVec_smul]

theorem mask_val (A : Matrix (Fin n) (Fin n) F) (K : Finset (Fin n ⊕ Fin n)) (u : (Fin n ⊕ Fin n) → F) (j : (Fin n ⊕ Fin n)) :
    (mask A K).mulVec u j =
    if j ∈ K then values A (u ∘ Sum.inr) j else values A (u ∘ Sum.inl) j := by
  classical
  by_cases hj : j ∈ K
  · rw [if_pos hj]
    change dotProduct (if j ∈ K then (rightRows A) j else (leftRows A) j) u = _
    rw [if_pos hj]
    change (rightRows A).mulVec u j = _
    rw [rightRows,fromBlocks_mulVec]; simp [values]
  · rw [if_neg hj]
    change dotProduct (if j ∈ K then (rightRows A) j else (leftRows A) j) u = _
    rw [if_neg hj]
    change (leftRows A).mulVec u j = _
    rw [leftRows,fromBlocks_mulVec]; simp [values]

theorem projection_bijective (A : Matrix (Fin n) (Fin n) F) (K : Finset (Fin n ⊕ Fin n)) (h : (mask A K).det ≠ 0) :
    Function.Bijective (projection A K) ∧ Function.Bijective (projection A Kᶜ) := by
  classical
  let M := mask A K
  have unit : IsUnit M.det := isUnit_iff_ne_zero.mpr h
  have inj : Function.Injective M.mulVec := by
    intro x y eqn
    have hh := congrArg M⁻¹.mulVec eqn
    rwa [mulVec_mulVec,mulVec_mulVec,M.nonsing_inv_mul unit,one_mulVec,one_mulVec] at hh
  have onto : Function.Surjective M.mulVec := fun y => ⟨M⁻¹.mulVec y,by
    rw [mulVec_mulVec,M.mul_nonsing_inv unit,one_mulVec]⟩
  have rightEq (x : (Fin n) → F) (i : (Fin n ⊕ Fin n)) : M.mulVec (Sum.elim 0 x) i =
      if i ∈ K then values A x i else 0 := by
    rw [mask_val]
    simp [values]
  have leftEq (x : (Fin n) → F) (i : (Fin n ⊕ Fin n)) : M.mulVec (Sum.elim x 0) i =
      if i ∈ K then 0 else values A x i := by
    rw [mask_val]
    simp [values]
  constructor
  · constructor
    · intro x y eqn
      have e : M.mulVec (Sum.elim 0 x) = M.mulVec (Sum.elim 0 y) := by
        funext i; rw [rightEq,rightEq]; split_ifs with hi
        · exact congrFun eqn ⟨i,hi⟩
        · rfl
      exact funext fun i => congrFun (inj e) (.inr i)
    · intro y
      obtain ⟨w,hw⟩ := onto (fun i => if hi : i ∈ K then y ⟨i,hi⟩ else 0)
      refine ⟨w ∘ Sum.inr,funext fun i => ?_⟩
      have eqn := congrFun hw i.val
      simpa [M,mask_val,i.property,projection] using eqn
  · constructor
    · intro x y eqn
      have e : M.mulVec (Sum.elim x 0) = M.mulVec (Sum.elim y 0) := by
        funext i; rw [leftEq,leftEq]; split_ifs with hi
        · rfl
        · exact congrFun eqn ⟨i,mem_compl.mpr hi⟩
      exact funext fun i => congrFun (inj e) (.inl i)
    · intro y
      obtain ⟨w,hw⟩ := onto (fun i => if hi : i ∈ Kᶜ then y ⟨i,hi⟩ else 0)
      refine ⟨w ∘ Sum.inl,funext fun i => ?_⟩
      have eqn := congrFun hw i.val
      simpa [M,mask_val,i.property,mem_compl.mp i.property,projection] using eqn

end JaegerPivotRank

namespace JaegerPivotRank
open JaegerPivot
variable {n : ℕ}
open Finset Matrix Module JaegerMoving

private theorem marked {A : Matrix (Fin n) (Fin n) F} (v : (Fin n) → F) (i : (Fin n ⊕ Fin n)) :
    i ∈ (nzSet v).disjSum (nzSet (A.mulVec v)) ↔ values A v i ≠ 0 := by
  cases i <;> simp [values,nzSet]

private theorem moving_reindex {A : Matrix (Fin n) (Fin n) F} (v : (Fin n) → F) (K : Finset (Fin n ⊕ Fin n)) (e : (Fin n) ≃ K) :
    Fintype.card (Moving (fun i => values A v (e i).val)) =
      (K ∩ (nzSet v).disjSum (nzSet (A.mulVec v))).card := by
  classical
  let red := (nzSet v).disjSum (nzSet (A.mulVec v))
  let eqv : Moving (fun i => values A v (e i).val) ≃ (K ∩ red : Finset (Fin n ⊕ Fin n)) := {
    toFun := fun i => ⟨(e i.val).val,mem_inter.mpr ⟨(e i.val).property,(marked v _).mpr i.property⟩⟩
    invFun := fun j => ⟨e.symm ⟨j.val,(mem_inter.mp j.property).1⟩,by
      simpa using (marked v _).mp (mem_inter.mp j.property).2⟩
    left_inv := fun i => Subtype.ext (e.symm_apply_apply _)
    right_inv := fun j => Subtype.ext (by simp) }
  exact (Fintype.card_congr eqv).trans (Fintype.card_coe _)

private theorem split_card {I : Type*} [Fintype I] [DecidableEq I] (K R : Finset I) :
    (K ∩ R).card + (Kᶜ ∩ R).card = R.card := by
  have sub : Kᶜ ∩ R = R \ K := by ext; simp; tauto
  rw [sub,inter_comm,card_inter_add_card_sdiff]

set_option maxHeartbeats 1200000 in
theorem pivot_transfer (A : Matrix (Fin n) (Fin n) F) (ha : IsUnit A.det) (v : (Fin n) → F)
    (pat : pattern (nzSet v).card (nzSet (A.mulVec v)).card)
    (dim : 7 ≤ n) (smaller : ∀ m < n, JaegerMatrix.Good m) : JaegerMatrix.Witness A := by
  classical
  let S := nzSet v
  let T := nzSet (A.mulVec v)
  have hv : v ≠ 0 := by
    intro heq
    have hz : (nzSet v).card = 0 := by simp [nzSet,heq]
    unfold pattern at pat
    omega
  obtain ⟨K,hbal,hdet⟩ := exists_balanced_mask A S T pat dim ha (pencil_singular A v hv)
  obtain ⟨bijK,bijC⟩ := projection_bijective A K hdet
  let RX := LinearEquiv.ofBijective (projection A K) bijK
  let RY := LinearEquiv.ofBijective (projection A Kᶜ) bijC
  let e : (Fin n) ≃ K := Fintype.equivOfCardEq (by
    simpa only [finrank_fintype_fun_eq_card] using RX.finrank_eq)
  let f : (Fin n) ≃ (Kᶜ : Finset (Fin n ⊕ Fin n)) := Fintype.equivOfCardEq (by
    simpa only [finrank_fintype_fun_eq_card] using RY.finrank_eq)
  let X := RX.trans (LinearEquiv.funCongrLeft F F e)
  let Y := RY.trans (LinearEquiv.funCongrLeft F F f)
  let L := X.symm.trans Y
  let B := L.toLinearMap.toMatrix'
  have bval (x : (Fin n) → F) : B.mulVec x = L x := L.toLinearMap.toMatrix'_mulVec x
  have bu : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp
    (Matrix.mulVec_injective_iff_isUnit.mp (fun x y h => L.injective (by simpa only [bval] using h)))
  have link (x : (Fin n) → F) : B.mulVec (X x) = Y x := by rw [bval]; simp [L]
  have xm : Fintype.card (Moving (X v)) = target S.card T.card :=
    (moving_reindex v K e).trans hbal
  have ym : Fintype.card (Moving (B.mulVec (X v))) = (Kᶜ ∩ S.disjSum T).card := by
    rw [link]; exact moving_reindex v Kᶜ f
  have parts : (K ∩ S.disjSum T).card + (Kᶜ ∩ S.disjSum T).card = S.card + T.card := by
    exact (split_card K (S.disjSum T)).trans (card_disjSum S T)
  have endpoints : (Fintype.card (Moving (X v))=2 ∧
      Fintype.card (Moving (B.mulVec (X v)))=3) ∨
      (Fintype.card (Moving (X v))=3 ∧ Fintype.card (Moving (B.mulVec (X v)))=3) := by
    change pattern S.card T.card at pat
    unfold pattern at pat
    unfold target at xm hbal
    omega
  have win : JaegerMatrix.Witness B := by
    rcases endpoints with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · apply JaegerMoving.transfer_collision B B⁻¹ (B.mul_nonsing_inv bu) (X v)
      · simp [h1,h2,ZMod.card,F]
      · simp [h1,h2]
      · exact smaller
    · apply JaegerRectangle.transfer_rectangle B B⁻¹ (B.mul_nonsing_inv bu) (X v)
          (by omega) (by omega) _ smaller
      simp [h1,h2,ZMod.card,F]
  obtain ⟨x,y,hx,hy,hxy⟩ := win
  let u := X.symm x
  have xu : X u = x := X.apply_symm_apply x
  have yu : Y u = y := by rw [← link,xu,hxy]
  have allnz (j : (Fin n ⊕ Fin n)) : values A u j ≠ 0 := by
    by_cases hj : j ∈ K
    · obtain ⟨i,hi⟩ := e.surjective ⟨j,hj⟩
      have eqn := congrFun xu i
      change values A u (e i).val = x i at eqn
      rw [hi] at eqn
      exact fun hz => hx i (eqn.symm.trans hz)
    · obtain ⟨i,hi⟩ := f.surjective ⟨j,mem_compl.mpr hj⟩
      have eqn := congrFun yu i
      change values A u (f i).val = y i at eqn
      rw [hi] at eqn
      exact fun hz => hy i (eqn.symm.trans hz)
  exact ⟨u,_,fun i => allnz (.inl i),fun i => allnz (.inr i),rfl⟩

end JaegerPivotRank

namespace JaegerPivotRank
open Finset Matrix JaegerMoving JaegerMatrix

private theorem pos_weight {I : Type*} [Fintype I] (v : I → F) (hv : v ≠ 0) : 0 < (nzSet v).card := by
  classical
  apply card_pos.mpr
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

/-- A least-dimensional counterexample over F5 cannot contain any nonzero
graph vector of total Hamming weight at most six. -/
theorem six_direction {n : ℕ} (dim : 7 ≤ n) (A : Mat n) (ha : IsUnit A.det)
    (v : Fin n → F) (hv : v ≠ 0) (few : (nzSet v).card + (nzSet (A.mulVec v)).card ≤ 6)
    (smaller : ∀ m < n, Good m) : Witness A := by
  let a := (nzSet v).card
  let b := (nzSet (A.mulVec v)).card
  have apos : 0 < a := pos_weight v hv
  have img : A.mulVec v ≠ 0 := fun h => hv (Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det A).mpr ha) (by simpa using h))
  have bpos : 0 < b := pos_weight _ img
  change a+b ≤ 6 at few
  by_cases low : a+b < 5
  · cases n with
    | zero => omega
    | succ m =>
      apply JaegerPrimal.transfer_sparse_direction A ha v hv _ (smaller m (by omega))
      change (nzSet v).card+(nzSet (A.mulVec v)).card < Fintype.card (ZMod 5)
      simpa only [ZMod.card] using low
  have wa : Fintype.card (Moving v) = a := by simp [Moving,a,nzSet,Fintype.card_subtype]
  have wb : Fintype.card (Moving (A.mulVec v)) = b := by simp [Moving,b,nzSet,Fintype.card_subtype]
  by_cases p : JaegerPivot.pattern a b
  · exact pivot_transfer A ha v p dim smaller
  unfold JaegerPivot.pattern at p
  have cases : (a=2 ∧ b=3) ∨ (a=3 ∧ b=2) ∨ (a=3 ∧ b=3) := by omega
  rcases cases with h|h|h
  · apply JaegerMoving.transfer_collision A A⁻¹ (A.mul_nonsing_inv ha) v _ _ smaller <;>
      simp [wa,wb,h.1,h.2,ZMod.card,JaegerMatrix.F]
  · apply JaegerMoving.transfer_collision A A⁻¹ (A.mul_nonsing_inv ha) v _ _ smaller <;>
      simp [wa,wb,h.1,h.2,ZMod.card,JaegerMatrix.F]
  · apply JaegerRectangle.transfer_rectangle A A⁻¹ (A.mul_nonsing_inv ha) v _ _ _ smaller <;>
      simp [wa,wb,h.1,h.2,ZMod.card,JaegerMatrix.F]

end JaegerPivotRank

theorem OMA.solution : OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro n hn smaller A ha v hv few
  exact JaegerPivotRank.six_direction (by omega) A ha v hv few smaller
