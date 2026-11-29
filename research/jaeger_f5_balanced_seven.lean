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
import Mathlib.Tactic.FinCases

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
abbrev Table := ℕ × ℕ → ℕ
def grid (n : ℕ) := (range (n+1)) ×ˢ (range (n+1))

inductive Rule where
  | marg (dual flip : Bool) (k : ℕ)
  | zero (dual : Bool) (i j : ℕ)
  | moment (reverse : Bool) (s t : ℕ)
  deriving DecidableEq, Repr

def extCount (n k w : ℕ) : ℕ := if w ≤ k then (n-w).choose (k-w) else 0
def coef (n : ℕ) (r : Rule) (b : Bool) (w : ℕ × ℕ) : ℤ :=
  match r with
  | .marg d flip k => if b = d ∧ (if flip then w.2 else w.1) = k then 1 else 0
  | .zero d i j => if b = d ∧ w = (i,j) then 1 else 0
  | .moment d s t =>
    if b = d then ↑((n-w.1).choose s * (n-w.2).choose t)
    else -(↑(5^(n-(s+t)) * (extCount n s w.1 * extCount n t w.2)) : ℤ)
def rhs (n : ℕ) : Rule → ℤ
  | .marg _ _ k => ↑(n.choose k * 4^k)
  | _ => 0

def eval (n : ℕ) (f : Bool → ℕ × ℕ → ℤ) (W V : Table) : ℤ :=
  (∑ p ∈ grid n, f false p * ↑(W p)) + ∑ p ∈ grid n, f true p * ↑(V p)
def Valid (n : ℕ) (W V : Table) (r : Rule) := eval n (coef n r) W V = rhs n r
abbrev Certificate := List (ℤ × Rule)
def combined (n : ℕ) : Certificate → Bool → ℕ × ℕ → ℤ
  | [],_,_ => 0
  | (a,r)::rs,b,p => a * coef n r b p + combined n rs b p
def total (n : ℕ) : Certificate → ℤ
  | [] => 0
  | (a,r)::rs => a * rhs n r + total n rs

theorem sum_valid {n : ℕ} (W V : Table) (c : Certificate)
    (h : ∀ z ∈ c, Valid n W V z.2) : eval n (combined n c) W V = total n c := by
  induction c with
  | nil => simp [eval,combined,total]
  | cons z c ih =>
    obtain ⟨a,r⟩ := z
    have hr := h (a,r) (List.mem_cons_self ..)
    have hi := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    change eval n (coef n r) W V = rhs n r at hr
    simp only [eval] at hi hr ⊢
    simp only [combined,total,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
    linear_combination a*hr + hi

def check (n : ℕ) (c : Certificate) : Bool :=
  decide (total n c < 0) && decide (∀ p ∈ grid n,
    0 ≤ combined n c false p ∧ 0 ≤ combined n c true p)

theorem impossible {n : ℕ} (W V : Table) (c : Certificate) (hc : check n c = true)
    (h : ∀ z ∈ c, Valid n W V z.2) : False := by
  obtain ⟨bad,pos⟩ := Bool.and_eq_true_iff.mp hc
  have neg : total n c < 0 := of_decide_eq_true bad
  have positive (p) (hp : p ∈ grid n) :
      0 ≤ combined n c false p ∧ 0 ≤ combined n c true p := by
    exact (of_decide_eq_true pos) p hp
  have hn : 0 ≤ eval n (combined n c) W V := by
    exact add_nonneg
      (sum_nonneg fun p hp => mul_nonneg (positive p hp).1 (Int.natCast_nonneg _))
      (sum_nonneg fun p hp => mul_nonneg (positive p hp).2 (Int.natCast_nonneg _))
  rw [sum_valid W V c h] at hn
  exact (not_lt_of_ge hn) neg

end JaegerCounting

open Module
open scoped BigOperators

namespace JaegerMoment

variable {F V W : Type*} [Field F] [Fintype F]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup W] [Module F W] [FiniteDimensional F W]

/-- For projection onto a fixed set of coordinates, the kernel of the dual map
counts the dual vectors supported on those coordinates. -/
theorem card_ker_eq_pow_mul_card_dual_ker (f : V →ₗ[F] W)
    [Fintype f.ker] [Fintype f.dualMap.ker] (hd : finrank F W ≤ finrank F V) :
    Fintype.card f.ker = Fintype.card F ^ (finrank F V - finrank F W) *
      Fintype.card f.dualMap.ker := by
  have hr := f.finrank_range_add_finrank_ker
  have hd' := Subspace.finrank_add_finrank_dualAnnihilator_eq f.range
  rw [← f.ker_dualMap_eq_dualAnnihilator_range] at hd'
  have hdim : finrank F f.ker = finrank F V - finrank F W + finrank F f.dualMap.ker := by
    omega
  rw [Module.card_eq_pow_finrank (K := F) (V := f.ker),
    Module.card_eq_pow_finrank (K := F) (V := f.dualMap.ker), hdim, pow_add]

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

private def vanishingKernelEquiv (C : Submodule F (ι → F)) (s : Finset ι) :
    ↥(projection C s).ker ≃ {x : C // ∀ i ∈ s, x.val i = 0} where
  toFun x := ⟨x.val, fun i hi => congrFun (LinearMap.mem_ker.mp x.property) ⟨i, hi⟩⟩
  invFun x := ⟨x.val, LinearMap.mem_ker.mpr (funext fun i => x.property i.val i.property)⟩
  left_inv x := Subtype.ext rfl
  right_inv x := Subtype.ext rfl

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

/-- The counting identity for a fixed coordinate set in a linear code. -/
theorem card_vanishing_eq_pow_mul_card_supported_dual
    (C : Submodule F (ι → F)) (s : Finset ι) (hs : s.card ≤ finrank F C) :
    Nat.card {x : C // ∀ i ∈ s, x.val i = 0} =
      Fintype.card F ^ (finrank F C - s.card) *
      Nat.card {y : ι → F // (∀ i ∉ s, y i = 0) ∧ ∀ x : C, dotProduct y x.val = 0} := by
  classical
  let f := projection C s
  letI : Fintype f.ker := Fintype.ofFinite _
  letI : Fintype (Module.Dual F (s → F)) := Fintype.ofEquiv (s → F) (dotDual F s)
  letI : Fintype f.dualMap.ker := Fintype.ofFinite _
  have hs' : finrank F (s → F) = s.card := by simp [finrank_fintype_fun_eq_card]
  rw [← Nat.card_congr (vanishingKernelEquiv C s), ← Nat.card_congr (supportedDualEquiv C s),
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← hs']
  exact card_ker_eq_pow_mul_card_dual_ker f (hs' ▸ hs)

/-- Clearing the field-size factor gives a projection identity valid at every order. -/
theorem card_vanishing_scaled (C : Submodule F (ι → F)) (s : Finset ι) :
    Fintype.card F ^ s.card * Nat.card {x : C // ∀ i ∈ s, x.val i = 0} =
    Fintype.card F ^ finrank F C *
      Nat.card {y : ι → F // (∀ i ∉ s, y i = 0) ∧ ∀ x : C, dotProduct y x.val = 0} := by
  classical
  let f := projection C s
  letI : Fintype f.ker := Fintype.ofFinite _
  letI : Fintype (Module.Dual F (s → F)) := Fintype.ofEquiv (s → F) (dotDual F s)
  letI : Fintype f.dualMap.ker := Fintype.ofFinite _
  have rank := f.finrank_range_add_finrank_ker
  have dual := Subspace.finrank_add_finrank_dualAnnihilator_eq f.range
  rw [← f.ker_dualMap_eq_dualAnnihilator_range] at dual
  have size : finrank F (s → F) = s.card := by simp [finrank_fintype_fun_eq_card]
  rw [← Nat.card_congr (vanishingKernelEquiv C s), ← Nat.card_congr (supportedDualEquiv C s),
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := F) (V := f.ker),
    Module.card_eq_pow_finrank (K := F) (V := f.dualMap.ker), ← pow_add, ← pow_add]
  congr 1
  omega

end Coordinates

end JaegerMoment




open scoped BigOperators
open Finset

namespace JaegerMoment

variable {I J X Y : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype X] [Fintype Y]

def extensions (n k w : ℕ) : ℕ :=
  if w ≤ k then (n - w).choose (k - w) else 0

private theorem countInside (u : Finset I) (k : ℕ) :
    (∑ s ∈ (univ : Finset I).powersetCard k, if s ⊆ u then 1 else 0) =
      u.card.choose k := by
  classical
  rw [← card_filter, ← card_powersetCard]
  congr 1
  ext s
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
  exact and_comm

private theorem countOutside (u : Finset I) (k : ℕ) :
    (∑ s ∈ (univ : Finset I).powersetCard k, if u ⊆ s then 1 else 0) =
      extensions (Fintype.card I) k u.card := by
  classical
  rw [← card_filter, extensions]
  split_ifs with h
  · simpa using card_filter_powersetCard_subset u univ k (subset_univ _) h
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨hs, hus⟩ := mem_filter.mp hs
    exact h ((card_le_card hus).trans_eq (mem_powersetCard.mp hs).2)

private theorem interchange (S : Finset (Finset I)) (T : Finset (Finset J)) {Z : Type*} [Fintype Z] (f : Finset I → Z → ℕ)
      (g : Finset J → Z → ℕ) :
      (∑ z : Z, (∑ s ∈ S, f s z) * ∑ t ∈ T, g t z) =
        ∑ s ∈ S, ∑ t ∈ T, ∑ z : Z, f s z * g t z := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_comm]

/-- Summing fixed-coordinate projection identities gives the two-block binomial moments.
The factor is constant for the selected block sizes. -/
theorem mixed_moment_of_projections
    (u : X → Finset I) (v : X → Finset J) (u' : Y → Finset I) (v' : Y → Finset J)
    (a b factor : ℕ)
    (projection : ∀ s ∈ (univ : Finset I).powersetCard a,
      ∀ t ∈ (univ : Finset J).powersetCard b,
      (∑ x : X, (if s ⊆ u x then 1 else 0) * (if t ⊆ v x then 1 else 0)) =
        factor * ∑ y : Y, (if u' y ⊆ s then 1 else 0) * (if v' y ⊆ t then 1 else 0)) :
    (∑ x : X, (u x).card.choose a * (v x).card.choose b) =
      factor * ∑ y : Y, extensions (Fintype.card I) a (u' y).card *
        extensions (Fintype.card J) b (v' y).card := by
  classical
  let S := (univ : Finset I).powersetCard a
  let T := (univ : Finset J).powersetCard b
  simp_rw [← countInside, ← countOutside]
  rw [interchange S T (fun s x => if s ⊆ u x then 1 else 0) (fun t x => if t ⊆ v x then 1 else 0), interchange S T (fun s y => if u' y ⊆ s then 1 else 0) (fun t y => if v' y ⊆ t then 1 else 0), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun t ht => projection s hs t ht)

end JaegerMoment


namespace JaegerMoment

open Finset Module
open scoped BigOperators

private theorem sum_pair_indicators {X : Type*} [Fintype X]
    (P Q : X → Prop) [DecidablePred P] [DecidablePred Q] :
    (∑ x : X, (if P x then 1 else 0) * (if Q x then 1 else 0)) =
      Nat.card {x : X // P x ∧ Q x} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq]

variable {F I J : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def zeroPositions {K : Type*} [Fintype K] (v : K → F) : Finset K :=
  univ.filter fun i => v i = 0

def supportPositions {K : Type*} [Fintype K] (v : K → F) : Finset K :=
  univ.filter fun i => v i ≠ 0

abbrev OrthogonalWords (C : Submodule F (I ⊕ J → F)) :=
  {y : I ⊕ J → F // ∀ x : C, dotProduct y x.val = 0}

private theorem vanish_iff (v : I ⊕ J → F) (s : Finset I) (t : Finset J) :
    (s ⊆ zeroPositions (v ∘ Sum.inl) ∧ t ⊆ zeroPositions (v ∘ Sum.inr)) ↔
      ∀ i ∈ s.disjSum t, v i = 0 := by
  simp only [zeroPositions, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ,
    true_and, Function.comp_apply]
  constructor
  · rintro ⟨h, k⟩ (i | j) hi
    · exact h (by simpa using hi)
    · exact k (by simpa using hi)
  · intro h
    exact ⟨fun i hi => h (.inl i) (by simpa using hi),
      fun j hj => h (.inr j) (by simpa using hj)⟩

private theorem supported_iff (v : I ⊕ J → F) (s : Finset I) (t : Finset J) :
    (supportPositions (v ∘ Sum.inl) ⊆ s ∧ supportPositions (v ∘ Sum.inr) ⊆ t) ↔
      ∀ i ∉ s.disjSum t, v i = 0 := by
  simp only [supportPositions, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ,
    true_and, Function.comp_apply]
  constructor
  · rintro ⟨h, k⟩ (i | j) hi
    · by_contra hn
      exact hi (Finset.inl_mem_disjSum.mpr (h hn))
    · by_contra hn
      exact hi (Finset.inr_mem_disjSum.mpr (k hn))
  · intro h
    constructor
    · intro i hi
      by_contra hn
      exact hi (h (.inl i) (by simpa using hn))
    · intro j hj
      by_contra hn
      exact hj (h (.inr j) (by simpa using hn))

/-- Two-block binomial moments for a code and its orthogonal code, over any finite field. -/
theorem code_two_block_moments (C : Submodule F (I ⊕ J → F))
    [Fintype C] [Fintype (OrthogonalWords C)] (a b : ℕ) (hab : a + b ≤ finrank F C) :
    (∑ x : C, (zeroPositions (x.val ∘ Sum.inl)).card.choose a *
      (zeroPositions (x.val ∘ Sum.inr)).card.choose b) =
      Fintype.card F ^ (finrank F C - (a + b)) * ∑ y : OrthogonalWords C,
        extensions (Fintype.card I) a (supportPositions (y.val ∘ Sum.inl)).card *
        extensions (Fintype.card J) b (supportPositions (y.val ∘ Sum.inr)).card := by
  classical
  apply mixed_moment_of_projections
  intro s hs t ht
  have hsize : (s.disjSum t).card = a + b := by
    rw [Finset.card_disjSum, (Finset.mem_powersetCard.mp hs).2, (Finset.mem_powersetCard.mp ht).2]
  rw [sum_pair_indicators, sum_pair_indicators]
  have h := card_vanishing_eq_pow_mul_card_supported_dual C (s.disjSum t) (hsize ▸ hab)
  rw [hsize] at h
  refine Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight fun x : C => vanish_iff x.val s t)) ?_
  rw [h]
  congr 1
  apply Nat.card_congr
  exact {
    toFun := fun y => ⟨⟨y.val, y.property.2⟩, (supported_iff _ s t).mpr y.property.1⟩
    invFun := fun y => ⟨y.val.val, (supported_iff _ s t).mp y.property, y.val.property⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }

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

def weightPairs (I J : Type*) [Fintype I] [Fintype J] : Finset (ℕ × ℕ) :=
  (range (Fintype.card I + 1)) ×ˢ (range (Fintype.card J + 1))

private theorem sum_by_weight {X : Type*} [Fintype X] (words : X → I ⊕ J → F)
    (f : ℕ × ℕ → ℕ) :
    (∑ w ∈ weightPairs I J, weightTable words w * f w) =
    ∑ x : X, f (blockWeights (words x)) := by
  have hm : ∀ x ∈ (univ : Finset X), blockWeights (words x) ∈ weightPairs I J := by
    intro x _
    simp only [weightPairs, blockWeights, mem_product, mem_range, Nat.lt_succ_iff]
    exact ⟨Finset.card_le_univ _, Finset.card_le_univ _⟩
  simpa [weightTable] using Finset.sum_fiberwise_of_maps_to' hm f

private theorem zero_count {K : Type*} [Fintype K] (v : K → F) :
    (zeroPositions v).card = Fintype.card K - (supportPositions v).card := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset K)) (fun i => v i = 0)
  simp only [card_univ] at h
  exact Nat.eq_sub_of_add_eq h

/-- The equations for the split weight enumerators in the certificate, indexed by actual
support sizes. The conditional in `extensions` handles the case of a negative lower index. -/
theorem table_moment_equation (C : Submodule F (I ⊕ J → F))
    [Fintype C] [Fintype (OrthogonalWords C)] (a b : ℕ) (hab : a + b ≤ finrank F C) :
    (∑ w ∈ weightPairs I J, weightTable (fun x : C => x.val) w *
      ((Fintype.card I - w.1).choose a * (Fintype.card J - w.2).choose b)) =
    Fintype.card F ^ (finrank F C - (a + b)) *
      ∑ w ∈ weightPairs I J, weightTable (fun y : OrthogonalWords C => y.val) w *
        (extensions (Fintype.card I) a w.1 * extensions (Fintype.card J) b w.2) := by
  rw [sum_by_weight _ (fun w => (Fintype.card I - w.1).choose a *
    (Fintype.card J - w.2).choose b),
    sum_by_weight _ (fun w => extensions (Fintype.card I) a w.1 *
      extensions (Fintype.card J) b w.2)]
  simpa only [blockWeights, zero_count] using code_two_block_moments C a b hab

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

private def graphMap (A : Matrix J I F) : (I → F) →ₗ[F] (I ⊕ J → F) where
  toFun := graphWord A
  map_add' x y := by funext k; cases k <;> simp [graphWord, Matrix.mulVec_add]
  map_smul' c x := by funext k; cases k <;> simp [graphWord, Matrix.mulVec_smul]

private noncomputable def graphEquiv (A : Matrix J I F) :
    (I → F) ≃ₗ[F] (graphMap A).range :=
  LinearEquiv.ofInjective (graphMap A) fun _ _ h => funext fun i => congrFun h (.inl i)

private theorem dual_graph_orthogonal (A : Matrix J I F) (y : J → F) (x : I → F) :
    dotProduct (dualWord A y) (graphWord A x) = 0 := by
  simp [dualWord, graphWord, Matrix.dotProduct_mulVec]

private noncomputable def dualEquiv (A : Matrix J I F) :
    (J → F) ≃ OrthogonalWords (graphMap A).range where
  toFun y := ⟨dualWord A y, fun x => by
    obtain ⟨v, hv⟩ := x.property
    rw [← hv]
    exact dual_graph_orthogonal A y v⟩
  invFun y := y.val ∘ Sum.inr
  left_inv _ := rfl
  right_inv y := by
    apply Subtype.ext
    funext k
    cases k with
    | inr j => rfl
    | inl i =>
      have h := y.property (graphEquiv A (Pi.single i 1))
      change dotProduct y.val (graphWord A (Pi.single i 1)) = 0 at h
      conv at h => lhs; arg 1; rw [← Sum.elim_comp_inl_inr y.val]
      rw [graphWord, sumElim_dotProduct_sumElim, Matrix.dotProduct_mulVec,
        dotProduct_single_one, dotProduct_single_one] at h
      exact (eq_neg_of_add_eq_zero_left h).symm

private theorem weightTable_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (x : X → I ⊕ J → F) (y : Y → I ⊕ J → F) (h : ∀ i, x i = y (e i))
    (w : ℕ × ℕ) : weightTable x w = weightTable y w := by
  unfold weightTable
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (e.subtypeEquiv fun i => by rw [h i])

/-- The certificate's moment equations for an actual matrix, with its primal and dual
weight tables indexed by input and output vectors respectively. -/
theorem matrix_table_moments (A : Matrix J I F) (a b : ℕ) (hab : a + b ≤ Fintype.card I) :
    (∑ w ∈ weightPairs I J, weightTable (graphWord A) w *
      ((Fintype.card I - w.1).choose a * (Fintype.card J - w.2).choose b)) =
    Fintype.card F ^ (Fintype.card I - (a + b)) *
      ∑ w ∈ weightPairs I J, weightTable (dualWord A) w *
        (extensions (Fintype.card I) a w.1 * extensions (Fintype.card J) b w.2) := by
  classical
  let C := (graphMap A).range
  letI : Fintype C := Fintype.ofEquiv (I → F) (graphEquiv A).toEquiv
  letI : Fintype (OrthogonalWords C) := Fintype.ofEquiv (J → F) (dualEquiv A)
  have hd : finrank F C = Fintype.card I := by
    rw [← (graphEquiv A).finrank_eq, finrank_fintype_fun_eq_card]
  have h := table_moment_equation C a b (hd ▸ hab)
  rw [hd] at h
  have hp := weightTable_equiv (graphEquiv A).toEquiv (graphWord A)
    (fun x : C => x.val) (fun _ => rfl)
  have hq := weightTable_equiv (dualEquiv A) (dualWord A)
    (fun y : OrthogonalWords C => y.val) (fun _ => rfl)
  simpa only [← hp, ← hq] using h

end JaegerMoment


namespace JaegerMoment

open Finset
open scoped BigOperators

variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]

private theorem mem_supportPositions (v : I → F) (i : I) :
    i ∈ supportPositions v ↔ v i ≠ 0 := by simp [supportPositions]

private def fixedSupportEquiv (s : Finset I) :
    {v : I → F // supportPositions v = s} ≃ (s → {a : F // a ≠ 0}) where
  toFun v i := ⟨v.val i, (mem_supportPositions _ _).mp (by rw [v.property]; exact i.property)⟩
  invFun f := ⟨fun i => if h : i ∈ s then (f ⟨i,h⟩).val else 0, by
    ext i
    rw [mem_supportPositions]
    by_cases h : i ∈ s <;> simp [h, (f _).property]⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ s
    · simp [hi]
    · have hz : v.val i = 0 := by
        by_contra hn
        exact hi (v.property ▸ (mem_supportPositions _ _).mpr hn)
      simp [hi, hz]
  right_inv f := by
    funext i
    apply Subtype.ext
    simp [i.property]

/-- The number of input vectors of a given weight, including zero and the out-of-range cases. -/
theorem card_words_of_weight (k : ℕ) :
    (univ.filter (fun v : I → F => (supportPositions v).card = k)).card =
      (Fintype.card I).choose k * (Fintype.card F - 1)^k := by
  classical
  have hf := Finset.sum_card_fiberwise_eq_card_filter (univ : Finset (I → F))
    ((univ : Finset I).powersetCard k) supportPositions
  simp only [mem_powersetCard, subset_univ, true_and] at hf
  rw [← hf]
  calc
    _ = ∑ _s ∈ (univ : Finset I).powersetCard k, (Fintype.card F - 1)^k := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [← Fintype.card_subtype, Fintype.card_congr (fixedSupportEquiv (F := F) s),
        Fintype.card_fun, Fintype.card_coe, (mem_powersetCard.mp hs).2]
      congr 1
      simpa using Fintype.card_subtype_compl (fun a : F => a = 0)
    _ = _ := by simp [card_powersetCard]

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- A block projection that is a bijection gives the binomial marginal of the table. -/
theorem table_marginal {X K : Type*} [Fintype X] [Fintype K] [DecidableEq K]
    (words : X → I ⊕ J → F) (coord : ℕ × ℕ → ℕ) (e : X ≃ (K → F))
    (h : ∀ x, coord (blockWeights (words x)) = (supportPositions (e x)).card) (k : ℕ) :
    (∑ w ∈ weightPairs I J, weightTable words w * (if coord w = k then 1 else 0)) =
    (Fintype.card K).choose k * (Fintype.card F - 1)^k := by
  rw [sum_by_weight words (fun w => if coord w = k then 1 else 0)]
  simp_rw [h]
  rw [e.sum_comp (fun v => if (supportPositions v).card = k then 1 else 0), ← Finset.card_filter]
  exact card_words_of_weight k

end JaegerMoment



namespace JaegerMoment

open Finset Matrix
open scoped BigOperators

variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]

private theorem support_neg (v : I → F) : supportPositions (-v) = supportPositions v := by
  ext i
  simp [supportPositions]

def marginal {X : Type*} [Fintype X] (words : X → I ⊕ I → F) (c : ℕ × ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ w ∈ weightPairs I I, weightTable words w * (if c w = k then 1 else 0)

theorem four_matrix_marginals (A : Matrix I I F) (ha : IsUnit A.det) (k : ℕ) :
    let m := (Fintype.card I).choose k * (Fintype.card F - 1)^k
    marginal (graphWord A) Prod.fst k = m ∧ marginal (graphWord A) Prod.snd k = m ∧
    marginal (dualWord A) Prod.fst k = m ∧ marginal (dualWord A) Prod.snd k = m := by
  classical
  have hu := A.isUnit_iff_isUnit_det.mpr ha
  let e := Equiv.ofBijective A.mulVec
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr hu, Matrix.mulVec_surjective_iff_isUnit.mpr hu⟩
  let d := Equiv.ofBijective A.vecMul
    ⟨Matrix.vecMul_injective_iff_isUnit.mpr hu, Matrix.vecMul_surjective_iff_isUnit.mpr hu⟩
  exact ⟨table_marginal _ _ (Equiv.refl (I → F)) (fun _ => rfl) k,
    table_marginal _ _ e (fun _ => rfl) k,
    table_marginal _ _ d (fun y => congrArg Finset.card (support_neg (A.vecMul y))) k,
    table_marginal _ _ (Equiv.refl (I → F)) (fun _ => rfl) k⟩

private theorem full_support (v : I → F) :
    (supportPositions v).card = Fintype.card I ↔ ∀ i, v i ≠ 0 := by
  rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
  simp [supportPositions]

/-- The extreme cell of the primal table counts exactly the witnesses in the conjecture. -/
theorem full_cell_positive_iff (A : Matrix I I F) :
    0 < weightTable (graphWord A) (Fintype.card I, Fintype.card I) ↔
      ∃ x y : I → F, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y := by
  simp only [weightTable, Finset.card_pos, Finset.Nonempty, Finset.mem_filter,
    Finset.mem_univ, true_and, blockWeights, Prod.mk.injEq, full_support]
  constructor
  · rintro ⟨x, hx, hy⟩
    exact ⟨x, A.mulVec x, hx, hy, rfl⟩
  · rintro ⟨x, _, hx, hy, rfl⟩
    exact ⟨x, hx, hy⟩

end JaegerMoment




namespace JaegerMoment

open Finset Matrix
open scoped BigOperators

variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]

private theorem dual_weights (A : Matrix I I F) (x : I → F) :
    blockWeights (dualWord A x) = (blockWeights (graphWord A.transpose x)).swap := by
  change ((supportPositions (-(x ᵥ* A))).card,(supportPositions x).card) =
    ((supportPositions (A.transpose *ᵥ x)).card,(supportPositions x).card)
  rw [Matrix.mulVec_transpose,support_neg]

/-- The moment equations with the two codes interchanged. -/
theorem dual_matrix_table_moments (A : Matrix I I F) (a b : ℕ) (hab : a+b ≤ Fintype.card I) :
    (∑ w ∈ weightPairs I I, weightTable (dualWord A) w *
      ((Fintype.card I - w.1).choose a * (Fintype.card I - w.2).choose b)) =
    Fintype.card F ^ (Fintype.card I - (a+b)) *
      ∑ w ∈ weightPairs I I, weightTable (graphWord A) w *
        (extensions (Fintype.card I) a w.1 * extensions (Fintype.card I) b w.2) := by
  classical
  have h := matrix_table_moments A.transpose b a (by omega)
  simp only [sum_by_weight] at h ⊢
  simp only [dual_weights,transpose_transpose,Prod.fst_swap,Prod.snd_swap] at h ⊢
  simpa only [Nat.add_comm b a,Nat.mul_comm] using h

end JaegerMoment




namespace JaegerMoment

open Finset Matrix
open scoped BigOperators

variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]

private theorem support_singleton (i : I) (c : F) (hc : c ≠ 0) :
    supportPositions (Pi.single i c : I → F) = {i} := by
  ext j
  by_cases h : j = i <;> simp [supportPositions, Pi.single_apply,h,hc]

private theorem support_column (A : Matrix I I F) (i : I) (c : F) (hc : c ≠ 0) :
    supportPositions (A.mulVec (Pi.single i c)) = supportPositions (A.col i) := by
  rw [Matrix.mulVec_single]
  ext j
  rw [mem_supportPositions,mem_supportPositions]
  change A j i * c ≠ 0 ↔ A j i ≠ 0
  simp [hc]

/-- The weight-one row counts the columns of each weight, with one input
for each possible nonzero scalar on the chosen coordinate. -/
theorem weight_one_columns (A : Matrix I I F) (j : ℕ) :
    weightTable (graphWord A) (1,j) =
      (univ.filter fun i => (supportPositions (A.col i)).card = j).card * (Fintype.card F-1) := by
  classical
  let X := {i : I // (supportPositions (A.col i)).card = j} × {c : F // c ≠ 0}
  let Y := {v : I → F // blockWeights (graphWord A v) = (1,j)}
  let f : X → Y := fun u => ⟨Pi.single u.1.val u.2.val, by
    change ((supportPositions (Pi.single u.1.val u.2.val)).card,
      (supportPositions (A.mulVec (Pi.single u.1.val u.2.val))).card) = _
    rw [support_singleton _ _ u.2.property,card_singleton,support_column _ _ _ u.2.property,u.1.property]⟩
  have hinj : Function.Injective f := by
    rintro ⟨⟨i,hi⟩,⟨c,hc⟩⟩ ⟨⟨k,hk⟩,⟨d,hd⟩⟩ he
    have hh : (Pi.single i c : I → F) = Pi.single k d := congrArg Subtype.val he
    have hpos := congrArg supportPositions hh
    rw [support_singleton _ _ hc,support_singleton _ _ hd,Finset.singleton_inj] at hpos
    subst k
    have hcd := congrFun hh i
    simp at hcd
    subst d
    rfl
  have hsurj : Function.Surjective f := by
    rintro ⟨v,hv⟩
    change ((supportPositions v).card,(supportPositions (A.mulVec v)).card) = (1,j) at hv
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hv
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h₁
    have hn : v i ≠ 0 := (mem_supportPositions _ _).mp (hi ▸ mem_singleton_self i)
    have he : v = Pi.single i (v i) := by
      funext k
      by_cases hk : k = i
      · subst k; simp
      · have hz : v k = 0 := by
          by_contra hh
          have hmem := (mem_supportPositions _ _).mpr hh
          rw [hi,mem_singleton] at hmem
          exact hk hmem
        simp [Pi.single_apply,hk,hz]
    have hj : (supportPositions (A.col i)).card = j := by
      rw [he,support_column _ _ _ hn] at h₂
      exact h₂
    exact ⟨(⟨i,hj⟩,⟨v i,hn⟩),Subtype.ext he.symm⟩
  have sizes := Fintype.card_congr (Equiv.ofBijective f ⟨hinj,hsurj⟩)
  change Fintype.card X = Fintype.card Y at sizes
  unfold weightTable
  rw [← Fintype.card_subtype,← Fintype.card_subtype]
  change Fintype.card Y = _
  rw [← sizes]
  simp only [X,Fintype.card_prod]
  congr 1
  simpa using Fintype.card_subtype_compl (fun c : F => c = 0)

end JaegerMoment




namespace JaegerMoment

open Finset Matrix
open scoped BigOperators

variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]

/-- Normalizing the first nonzero coordinate leaves the output support unchanged. -/
private theorem normalize_two_columns (A : Matrix I I F) (i k : I) (c d : F) (hc : c ≠ 0) :
    supportPositions (A.mulVec (Pi.single i c + Pi.single k d)) =
      supportPositions (A.col i + (d/c) • A.col k) := by
  rw [Matrix.mulVec_add,Matrix.mulVec_single,Matrix.mulVec_single]
  ext r
  rw [mem_supportPositions,mem_supportPositions]
  change (A r i*c + A r k*d ≠ 0) ↔ (A r i + (d/c)*A r k ≠ 0)
  rw [show A r i*c + A r k*d = (A r i+(d/c)*A r k)*c by field_simp]
  simp [hc]

private abbrev nonzeroValue := {x : F // x ≠ 0}

private def normalizePair :
    (nonzeroValue (F:=F) × nonzeroValue (F:=F)) ≃
      (nonzeroValue (F:=F) × nonzeroValue (F:=F)) where
  toFun p := (p.1,⟨p.2.val/p.1.val,div_ne_zero p.2.property p.1.property⟩)
  invFun p := (p.1,⟨p.2.val*p.1.val,mul_ne_zero p.2.property p.1.property⟩)
  left_inv p := by ext <;> simp [p.1.property]
  right_inv p := by ext <;> simp [p.1.property]

/-- For each fixed pair of input coordinates, every nonzero cancellation ratio
is represented by exactly q-1 pairs of nonzero coefficients. -/
theorem column_pair_ratio_count (A : Matrix I I F) (i k : I) (j : ℕ) :
    (univ.filter fun p : {c : F // c ≠ 0} × {c : F // c ≠ 0} =>
      (supportPositions (A.mulVec (Pi.single i p.1.val + Pi.single k p.2.val))).card = j).card =
    (Fintype.card F-1) * (univ.filter fun d : {c : F // c ≠ 0} =>
      (supportPositions (A.col i + d.val • A.col k)).card = j).card := by
  classical
  let e := normalizePair (F:=F)
  let P (p : nonzeroValue (F:=F) × nonzeroValue (F:=F)) :=
    (supportPositions (A.mulVec (Pi.single i p.1.val + Pi.single k p.2.val))).card = j
  let Q (d : nonzeroValue (F:=F)) := (supportPositions (A.col i + d.val • A.col k)).card = j
  have eqv : {p // P p} ≃ {p : nonzeroValue (F:=F) × nonzeroValue (F:=F) // Q p.2} :=
    e.subtypeEquiv fun p => by
      dsimp [P,Q,e,normalizePair]
      rw [normalize_two_columns _ _ _ _ _ p.1.property]
  let separate : {p : nonzeroValue (F:=F) × nonzeroValue (F:=F) // Q p.2} ≃
        nonzeroValue (F:=F) × {d // Q d} :=
    { toFun := fun p => (p.val.1,⟨p.val.2,p.property⟩)
      invFun := fun p => ⟨(p.1,p.2.val),p.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hq : Fintype.card (nonzeroValue (F:=F)) = Fintype.card F-1 := by
    simpa [nonzeroValue] using Fintype.card_subtype_compl (fun c : F => c = 0)
  rw [← Fintype.card_subtype,← Fintype.card_subtype]
  change Fintype.card {p // P p} = _ * Fintype.card {d // Q d}
  rw [Fintype.card_congr (eqv.trans separate),Fintype.card_prod,hq]

end JaegerMoment



namespace JaegerMoment

open Finset

variable {F I : Type*} [Field F] [Fintype F] [Fintype I] [DecidableEq I] [DecidableEq F]

/-- Inside the union of two column supports, a coordinate vanishes at exactly
the ratio prescribed by its two entries. -/
theorem column_cancellations (u v : I → F) (c : F) :
    (supportPositions (u + c • v)).card +
      (univ.filter fun i => v i ≠ 0 ∧ -u i / v i = c).card =
      (supportPositions u ∪ supportPositions v).card := by
  classical
  let S := supportPositions (u + c • v)
  let T := univ.filter fun i => v i ≠ 0 ∧ -u i / v i = c
  have cancel (i : I) (hv : v i ≠ 0) : (-u i / v i = c) ↔ u i + c*v i = 0 := by
    rw [div_eq_iff hv]
    constructor <;> intro h <;> linear_combination -h
  have hS (i : I) : i ∈ S ↔ u i + c*v i ≠ 0 := by simp [S,supportPositions]
  have hT (i : I) : i ∈ T ↔ v i ≠ 0 ∧ u i+c*v i = 0 := by
    simp only [T,mem_filter,mem_univ,true_and]
    by_cases hv : v i = 0
    · simp [hv]
    · simp [hv,cancel i hv]
  have hdis : Disjoint S T := Finset.disjoint_left.mpr fun i hi ht =>
    (hS i).mp hi ((hT i).mp ht).2
  have hu : S ∪ T = supportPositions u ∪ supportPositions v := by
    ext i
    rw [mem_union,mem_union,hS,hT,mem_supportPositions,mem_supportPositions]
    by_cases hv : v i = 0
    · simp [hv]
    · by_cases hs : u i + c*v i = 0 <;> simp [hv,hs]
  rw [← hu,Finset.card_union_of_disjoint hdis]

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

private theorem weighted_indicator (P : Prop) [Decidable P] (x : ℕ) :
    ((if P then 1 else 0) : ℤ) * (x : ℤ) = ↑(x * (if P then 1 else 0 : ℕ)) := by
  by_cases h : P <;> simp [h]

theorem marg_valid {n} (A : Mat n) (ha : IsUnit A.det) (d f : Bool) (k : ℕ) :
    Valid n (W A) (V A) (.marg d f k) := by
  have h := four_matrix_marginals A ha k
  simp only [Fintype.card_fin,ZMod.card] at h
  obtain ⟨h0,h1,h2,h3⟩ := h
  simp [marginal,weightPairs,mul_ite] at h0 h1 h2 h3
  cases d <;> cases f <;>
    simp [Valid,eval,coef,rhs,grid] <;>
    first | exact_mod_cast h0 | exact_mod_cast h1 | exact_mod_cast h2 | exact_mod_cast h3

private theorem moment_nat {n s t} (W V : Table)
    (h : (∑ p ∈ grid n, W p * ((n-p.1).choose s * (n-p.2).choose t)) =
      5^(n-(s+t)) * ∑ p ∈ grid n, V p * (extCount n s p.1 * extCount n t p.2)) :
    (∑ p ∈ grid n, (↑((n-p.1).choose s * (n-p.2).choose t) : ℤ) * ↑(W p)) +
    (∑ p ∈ grid n, -(↑(5^(n-(s+t))*(extCount n s p.1 * extCount n t p.2)) : ℤ) * ↑(V p)) = 0 := by
  rw [Finset.mul_sum] at h
  have hc := congrArg (fun a : ℕ => (a : ℤ)) h
  push_cast at hc ⊢
  simp only [neg_mul,Finset.sum_neg_distrib]
  rw [← sub_eq_add_neg,sub_eq_zero]
  convert hc using 1 <;> apply Finset.sum_congr rfl <;> intro p _ <;> ring

theorem moment_valid {n} (A : Mat n) (d : Bool) (s t : ℕ) (hst : s+t ≤ n) :
    Valid n (W A) (V A) (.moment d s t) := by
  have hst' : s+t ≤ Fintype.card (Fin n) := by simpa using hst
  cases d with
  | false =>
    have h := matrix_table_moments A s t hst'
    simp only [Fintype.card_fin,ZMod.card] at h
    have got := moment_nat (n:=n) (s:=s) (t:=t) (W A) (V A)
      (by simpa only [grid,weightPairs,Fintype.card_fin,extCount,extensions] using h)
    simpa only [Valid,eval,coef,rhs,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] using got
  | true =>
    have h := dual_matrix_table_moments A s t hst'
    simp only [Fintype.card_fin,ZMod.card] at h
    have got := moment_nat (n:=n) (s:=s) (t:=t) (V A) (W A)
      (by simpa only [grid,weightPairs,Fintype.card_fin,extCount,extensions] using h)
    rw [add_comm] at got
    simpa only [Valid,eval,coef,rhs,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] using got

theorem zero_valid {n} (A : Mat n) (d : Bool) (i j : ℕ)
    (h : (if d then V A else W A) (i,j) = 0) :
    Valid n (W A) (V A) (.zero d i j) := by
  have hz (T : Table) (ht : T (i,j) = 0) :
      ∑ p ∈ grid n, ((if p = (i,j) then 1 else 0 : ℤ) * ↑(T p)) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    by_cases hp : p = (i,j) <;> simp [hp,ht]
  cases d <;> simpa [Valid,eval,coef,rhs] using hz _ h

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

theorem rectangle {n} (A : Mat n) (ha : IsUnit A.det) (no : ¬ Witness A)
    (smaller : ∀ m < n, Good m) : Valid n (W A) (V A) (.zero false 3 3) := by
  apply zero_valid
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hm
  have eqn := (Finset.mem_filter.mp hm).2
  change ((supportPositions x).card,(supportPositions (A.mulVec x)).card) = (3,3) at eqn
  obtain ⟨hx,hy⟩ := Prod.mk.inj eqn
  have cx : Fintype.card (JaegerMoving.Moving x) = 3 := by
    simpa [JaegerMoving.Moving,Fintype.card_subtype,supportPositions] using hx
  have cy : Fintype.card (JaegerMoving.Moving (A.mulVec x)) = 3 := by
    simpa [JaegerMoving.Moving,Fintype.card_subtype,supportPositions] using hy
  apply no
  exact JaegerRectangle.transfer_rectangle A A⁻¹ (Matrix.mul_nonsing_inv A ha) x
    (by omega) (by omega) (by simp [cx,cy,ZMod.card]) smaller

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

namespace JaegerMinor
open Finset JaegerMatrix
variable {I : Type*} [Fintype I]

def cross (a b c d : F) := a*d-b*c

theorem expand_pair (a b c d : I → F) :
    (∑ i : I, ∑ j : I, (a i*b j-a j*b i)*(c i*d j-d i*c j)) =
      2*((∑ i, a i*c i)*(∑ j, b j*d j)-(∑ i, a i*d i)*(∑ j, b j*c j)) := by
  let f (i j : I) := a i*c i*(b j*d j) - a i*d i*(b j*c j)
  have term (i j : I) :
      (a i*b j-a j*b i)*(c i*d j-d i*c j) = f i j + f j i := by unfold f; ring
  simp_rw [term,sum_add_distrib]
  rw [sum_comm (f := fun i j => f j i)]
  simp only [f,sum_sub_distrib,← mul_sum,← sum_mul]
  ring

/-- The two-row Cauchy–Binet identity yields a common pair of nonsingular minors. -/
theorem common_pair (a b c d : I → F)
    (nz : (∑ i, a i*c i)*(∑ j, b j*d j)-(∑ i, a i*d i)*(∑ j, b j*c j) ≠ 0) :
    ∃ i j : I, i ≠ j ∧ (a i*b j-a j*b i) ≠ 0 ∧ (c i*d j-d i*c j) ≠ 0 := by
  classical
  by_contra! none
  have vanish (i j : I) : (a i*b j-a j*b i)*(c i*d j-d i*c j) = 0 := by
    by_cases h : i=j
    · subst j; simp
    by_cases h' : a i*b j-a j*b i = 0
    · simp [h']
    simp [none i j h h']
  have eq := expand_pair a b c d
  simp only [vanish,sum_const_zero] at eq
  exact (mul_ne_zero (by decide : (2 : F) ≠ 0) nz) eq.symm

private theorem pair_sum (p : Fin 6 → F) (total : ∑ i, p i = 1) :
    ∃ i j : Fin 6, i ≠ j ∧ p i + p j ≠ 1 := by
  by_contra! all
  have constant (i : Fin 6) : p i = p 0 := by
    by_cases h : i=0
    · rw [h]
    let k : Fin 6 := if i=1 then 2 else 1
    have ki : k ≠ i := by dsimp [k]; split <;> omega
    have k0 : k ≠ 0 := by dsimp [k]; split <;> decide
    exact add_left_cancel ((all k i ki).trans (all k 0 k0).symm)
  have ones := all 0 1 (by decide)
  rw [constant 1] at ones
  simp_rw [constant] at total
  simp [Finset.sum_const,Finset.card_univ] at total
  revert ones
  generalize he : p 0 = x at total ⊢
  revert total
  exact (by decide +kernel : ∀ y : F, 6 * y = 1 → ¬ y+y=1) x

/-- If a column has six nonzero entries, two of their rows can be exchanged
against two other input coordinates, preserving both bases. In the new bases
the same graph vector has weights three and four. -/
theorem column_six_minors {n : ℕ} (A B : Mat n) (ab : A*B=1) (ba : B*A=1)
    (i : Fin n) (T : Fin 6 ↪ Fin n) (support : ∀ j, A j i ≠ 0 → j ∈ Set.range T) :
    ∃ u v : Fin 6, u ≠ v ∧ ∃ k l : {k : Fin n // k ≠ i}, k ≠ l ∧
      (A (T u) k.val*A (T v) l.val-A (T u) l.val*A (T v) k.val) ≠ 0 ∧
      (B k.val (T u)*B l.val (T v)-B k.val (T v)*B l.val (T u)) ≠ 0 := by
  classical
  let p (j : Fin n) := A j i*B i j
  have diag : ∑ j, p j = 1 := by
    have e := congrArg (fun M : Mat n => M i i) ba
    simpa [p,Matrix.mul_apply,mul_comm] using e
  have sumT : ∑ j : Fin 6, p (T j) = 1 := by
    rw [← diag,← Finset.sum_map]
    apply sum_subset (subset_univ _)
    intro j _ hj
    have outside : j ∉ Set.range T := by
      rintro ⟨k,rfl⟩
      exact hj (mem_map.mpr ⟨k,mem_univ _,rfl⟩)
    have z : A j i = 0 := by by_contra h; exact outside (support _ h)
    simp [p,z]
  obtain ⟨u,v,diff,hp⟩ := pair_sum (fun j => p (T j)) sumT
  have off : T u ≠ T v := T.injective.ne diff
  let entry (j k : Fin n) := ∑ a : {a : Fin n // a ≠ i}, A j a.val*B a.val k
  have restrict_sum (j k : Fin n) : entry j k = (1 : Mat n) j k - A j i*B i k := by
    have z := congrArg (fun M : Mat n => M j k) ab
    change (∑ a, A j a*B a k) = _ at z
    have split := Finset.sum_erase_add (univ : Finset (Fin n)) (fun a => A j a*B a k) (mem_univ i)
    have fe : entry j k = ∑ a ∈ univ.erase i, A j a*B a k := by
      change (∑ a : {a : Fin n // a ≠ i}, _) = _
      symm
      exact Finset.sum_subtype (univ.erase i) (p := fun a : Fin n => a ≠ i)
        (by simp) (fun a => A j a*B a k)
    rw [← fe,z] at split
    exact eq_sub_of_add_eq split
  have det : entry (T u) (T u)*entry (T v) (T v)-entry (T u) (T v)*entry (T v) (T u) ≠ 0 := by
    simp only [restrict_sum,Matrix.one_apply_eq,Matrix.one_apply_ne off,Matrix.one_apply_ne off.symm]
    intro h
    apply hp
    dsimp [p]
    linear_combination -h
  exact ⟨u,v,diff,common_pair (fun k : {k : Fin n // k ≠ i} => A (T u) k.val)
    (fun k => A (T v) k.val) (fun k => B k.val (T u)) (fun k => B k.val (T v)) det⟩

end JaegerMinor

namespace JaegerExchange
open Matrix Finset JaegerMatrix JaegerPivotRank
variable {n : ℕ} {K : Type*} [Fintype K] [DecidableEq K]

noncomputable def view (A : Mat n) (s t : K ↪ Fin n) : (Fin n → F) →ₗ[F] (Fin n → F) := by
  classical
  let e := Equiv.ofInjective s s.injective
  exact LinearMap.pi (fun j => if h : j ∈ Set.range s then
    (LinearMap.proj (t (e.symm ⟨j,h⟩))).comp A.mulVecLin else LinearMap.proj j)

theorem view_at (A : Mat n) (s t : K ↪ Fin n) (x : Fin n → F) (i : K) :
    view A s t x (s i) = A.mulVec x (t i) := by
  classical
  simp [view]

theorem view_away (A : Mat n) (s t : K ↪ Fin n) (x : Fin n → F) (j : Fin n)
    (h : j ∉ Set.range s) : view A s t x j = x j := by
  classical
  have hn : ¬ ∃ i, s i = j := h
  simp [view,hn]

theorem view_bijective (A : Mat n) (s t : K ↪ Fin n) (det : IsUnit (A.submatrix t s).det) :
    Function.Bijective (view A s t) := by
  classical
  suffices inj : Function.Injective (view A s t) from ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  have outside (j : Fin n) (hj : j ∉ Set.range s) : x j = 0 := by
    rw [← view_away A s t x j hj,hx]; rfl
  have inner : (A.submatrix t s).mulVec (fun j => x (s j)) = 0 := by
    funext i
    have vanish : A.mulVec x (t i) = 0 := by rw [← view_at A s t x i,hx]; rfl
    change _ = (0 : F)
    rw [← vanish]
    change (∑ j : K, A (t i) (s j)*x (s j)) = ∑ j : Fin n, A (t i) j*x j
    rw [← Finset.sum_map (univ : Finset K) s (fun j : Fin n => A (t i) j*x j)]
    apply sum_subset (subset_univ _)
    intro j _ hj
    have h : j ∉ Set.range s := by rintro ⟨k,rfl⟩; exact hj (mem_map.mpr ⟨k,mem_univ _,rfl⟩)
    rw [outside _ h,mul_zero]
  have zero := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr det) (inner.trans (Matrix.mulVec_zero _).symm)
  funext j
  by_cases h : j ∈ Set.range s
  · obtain ⟨k,rfl⟩ := h
    exact congrFun zero k
  · exact outside _ h

omit [DecidableEq K] in
private theorem add_weight (s : K ↪ Fin n) (x y : Fin n → F)
    (zero : ∀ i, x (s i) = 0) (nz : ∀ i, y (s i) ≠ 0)
    (fixed : ∀ j, j ∉ Set.range s → y j=x j) :
    (nzSet y).card = (nzSet x).card + Fintype.card K := by
  classical
  let S := univ.map s
  have mem (j : Fin n) : j ∈ S ↔ j ∈ Set.range s := by simp [S,Set.mem_range]
  have eqn : nzSet y = nzSet x ∪ S := by
    ext j
    by_cases hj : j ∈ Set.range s
    · obtain ⟨k,rfl⟩ := hj
      simp [nzSet,zero,nz,mem]
    · simp [nzSet,mem,hj,fixed _ hj]
  have dis : Disjoint (nzSet x) S := by
    rw [Finset.disjoint_left]
    intro j hx hs
    obtain ⟨k,rfl⟩ := (mem j).mp hs
    exact (mem_filter.mp hx).2 (zero k)
  rw [eqn,card_union_of_disjoint dis]
  simp [S]

/-- Exchange the chosen input and output coordinates while retaining complementary bases.
All exchanged input entries vanish on the specified direction and all exchanged output
entries are nonzero, so the two support sizes change by exactly the number exchanged. -/
theorem exchange (A : Mat n) (ha : IsUnit A.det) (v : Fin n → F) (s t : K ↪ Fin n)
    (left : IsUnit (A.submatrix t s).det) (right : IsUnit (A⁻¹.submatrix s t).det)
    (zero : ∀ i, v (s i)=0) (nz : ∀ i, A.mulVec v (t i) ≠ 0) :
    ∃ B : Mat n, IsUnit B.det ∧ ∃ u : Fin n → F,
      (nzSet u).card = (nzSet v).card + Fintype.card K ∧
      (nzSet (A.mulVec v)).card = (nzSet (B.mulVec u)).card + Fintype.card K ∧
      (Witness B → Witness A) := by
  classical
  let X := LinearEquiv.ofBijective (view A s t) (view_bijective A s t left)
  let Y := LinearEquiv.ofBijective (view A⁻¹ t s) (view_bijective A⁻¹ t s right)
  have ai := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr ha)
  let E := LinearEquiv.ofBijective A.mulVecLin ⟨ai,Finite.injective_iff_surjective.mp ai⟩
  let L := (X.symm.trans E).trans Y
  let B := L.toLinearMap.toMatrix'
  have bv (x : Fin n → F) : B.mulVec x = L x := L.toLinearMap.toMatrix'_mulVec x
  have unit : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp
    (Matrix.mulVec_injective_iff_isUnit.mp (fun _ _ h => L.injective (by simpa only [bv] using h)))
  have link (x : Fin n → F) : B.mulVec (X x) = Y (A.mulVec x) := by
    rw [bv]; simp [L,E]; rfl
  have back (x : Fin n → F) : A⁻¹.mulVec (A.mulVec x) = x := by
    rw [mulVec_mulVec,A.nonsing_inv_mul ha,one_mulVec]
  refine ⟨B,unit,X v,add_weight s v (X v) zero (fun i => by
    change view A s t v (s i) ≠ 0; rw [view_at]; exact nz i) (view_away A s t v),?_,?_⟩
  · rw [link]
    refine add_weight t (Y (A.mulVec v)) (A.mulVec v) ?_ nz ?_
    · intro i
      change view A⁻¹ t s (A.mulVec v) (t i) = 0
      rw [view_at,back,zero]
    · exact fun j hj => (view_away A⁻¹ t s (A.mulVec v) j hj).symm
  · rintro ⟨p,q,hp,hq,hpq⟩
    let x := X.symm p
    have ex : X x = p := X.apply_symm_apply p
    have ey : Y (A.mulVec x) = q := by rw [← link,ex,hpq]
    refine ⟨x,A.mulVec x,?_,?_,rfl⟩
    · intro j
      by_cases hj : j ∈ Set.range s
      · obtain ⟨i,rfl⟩ := hj
        have h := congrFun ey (t i)
        change view A⁻¹ t s (A.mulVec x) (t i) = _ at h
        rw [view_at,back] at h
        exact h ▸ hq (t i)
      · have h := congrFun ex j
        change view A s t x j = _ at h
        rw [view_away _ _ _ _ _ hj] at h
        exact h ▸ hp j
    · intro j
      by_cases hj : j ∈ Set.range t
      · obtain ⟨i,rfl⟩ := hj
        have h := congrFun ex (s i)
        change view A s t x (s i) = _ at h
        rw [view_at] at h
        exact h ▸ hp (s i)
      · have h := congrFun ey j
        change view A⁻¹ t s (A.mulVec x) j = _ at h
        rw [view_away _ _ _ _ _ hj] at h
        exact h ▸ hq j

end JaegerExchange

namespace JaegerMinor
open Finset JaegerMatrix

/-- Normalized moving blocks with two input and five output coordinates always
admit either a one-row or two-row principal exchange against the fixed inputs. -/
theorem five_minor (a b c d : Fin 5 → F)
    (row : ∀ i, a i+b i=1) (cs : ∑ i, c i=1) (ds : ∑ i, d i=1) :
    let p := fun j k => a j*c k+b j*d k
    (∃ j, 1-p j j ≠ 0) ∨
    (∃ j k, j ≠ k ∧ (1-p j j)*(1-p k k)-p j k*p k j ≠ 0) := by
  classical
  dsimp only
  by_contra! bad
  obtain ⟨sing,pairs⟩ := bad
  have one (j : Fin 5) : a j*c j+b j*d j = 1 := (sub_eq_zero.mp (sing j)).symm
  let ac := ∑ j, a j*c j
  let bc := ∑ j, b j*c j
  let ad := ∑ j, a j*d j
  let bd := ∑ j, b j*d j
  have sumc : ac+bc=1 := by
    dsimp [ac,bc]
    rw [← sum_add_distrib]
    simp_rw [← add_mul,row,one_mul]
    exact cs
  have sumd : ad+bd=1 := by
    dsimp [ad,bd]
    rw [← sum_add_distrib]
    simp_rw [← add_mul,row,one_mul]
    exact ds
  have tr : ac+bd=0 := by
    dsimp [ac,bd]
    rw [← sum_add_distrib]
    simp_rw [one]
    decide +kernel
  have det : ac*bd-ad*bc = -1 := by
    linear_combination (ac-1)*sumd-ad*sumc+tr
  have each (j k : Fin 5) :
      (a j*b k-a k*b j)*(c j*d k-d j*c k) = if j=k then 0 else 1 := by
    by_cases eq : j=k
    · subst k; simp
    rw [if_neg eq]
    have h := pairs j k eq
    linear_combination h + (one j) + (one k)
  have cb := expand_pair a b c d
  change _ = 2*(ac*bd-ad*bc) at cb
  simp_rw [each] at cb
  rw [det] at cb
  exact (by decide +kernel : (∑ j : Fin 5, ∑ k : Fin 5, (if j=k then 0 else 1 : F)) ≠ 2*(-1)) cb

end JaegerMinor

namespace JaegerMinor
open Finset JaegerMatrix Matrix
variable {n : ℕ}

theorem sum_over_embedding {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) (f : J → F) (away : ∀ j, j ∉ Set.range s → f j=0) :
    (∑ i, f (s i)) = ∑ j, f j := by
  classical
  rw [← Finset.sum_map]
  apply sum_subset (subset_univ _)
  intro j _ hj
  exact away j (by rintro ⟨k,rfl⟩; exact hj (mem_map.mpr ⟨k,mem_univ _,rfl⟩))

private theorem separate {i k : Fin n} (ne : i ≠ k) (f : Fin n → F) :
    (∑ j : {j : Fin n // j ≠ i ∧ j ≠ k}, f j.val)+ (f i + f k) = ∑ j, f j := by
  classical
  let S : Finset (Fin n) := {i,k}
  have u := Finset.sum_sdiff (f:=f) (subset_univ S)
  have out : (∑ j ∈ univ \ S, f j) = ∑ j : {j : Fin n // j ≠ i ∧ j ≠ k}, f j.val :=
    Finset.sum_subtype _ (p:=fun j : Fin n => j ≠ i ∧ j ≠ k) (by simp [S,not_or]) _
  rwa [out,show ∑ j ∈ S,f j = f i+f k from Finset.sum_pair ne] at u

/-- The one- or two-coordinate exchange for a direction of split weight (2,5). -/
theorem two_five_minors (A B : Mat n) (ab : A*B=1) (v w : Fin n → F)
    (av : A.mulVec v = w) (bw : B.mulVec w = v)
    (i k : Fin n) (ne : i≠k) (vi : v i ≠ 0) (vk : v k ≠ 0)
    (vout : ∀ j, j ≠ i → j ≠ k → v j = 0)
    (T : Fin 5 ↪ Fin n) (wt : ∀ j, w (T j) ≠ 0) (wout : ∀ j, j ∉ Set.range T → w j=0) :
    let O := {j : Fin n // j ≠ i ∧ j ≠ k}
    (∃ j : Fin 5, ∃ x : O, A (T j) x.val ≠ 0 ∧ B x.val (T j) ≠ 0) ∨
    (∃ j l : Fin 5, j ≠ l ∧ ∃ x y : O, x ≠ y ∧
      A (T j) x.val*A (T l) y.val-A (T j) y.val*A (T l) x.val ≠ 0 ∧
      B x.val (T j)*B y.val (T l)-B x.val (T l)*B y.val (T j) ≠ 0) := by
  classical
  let a (j : Fin 5) := A (T j) i * v i / w (T j)
  let b (j : Fin 5) := A (T j) k * v k / w (T j)
  let c (j : Fin 5) := B i (T j) * w (T j) / v i
  let d (j : Fin 5) := B k (T j) * w (T j) / v k
  have row (j : Fin 5) : a j+b j=1 := by
    dsimp [a,b]
    rw [← add_div,div_eq_iff (wt j),one_mul]
    have h := separate ne (fun z => A (T j) z*v z)
    have zero (z : {z : Fin n // z ≠ i ∧ z ≠ k}) : v z.val=0 := vout _ z.property.1 z.property.2
    simp only [zero,mul_zero,sum_const_zero,zero_add] at h
    exact h.trans (congrFun av (T j))
  have col (x : Fin n) (vx : v x ≠ 0) : (∑ j, B x (T j)*w (T j)/v x)=1 := by
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul,← div_eq_mul_inv,div_eq_iff vx,one_mul]
    have e := sum_over_embedding T (fun j => B x j*w j)
      (fun j hj => by rw [wout j hj,mul_zero])
    exact e.trans (congrFun bw x)
  let C (j l : Fin 5) := ∑ z : {z : Fin n // z ≠ i ∧ z ≠ k}, A (T j) z.val*B z.val (T l)
  have ent (j l : Fin 5) : C j l + (A (T j) i*B i (T l)+A (T j) k*B k (T l)) =
      (1 : Mat n) (T j) (T l) :=
    (separate ne _).trans (congrArg (fun M : Mat n => M (T j) (T l)) ab)
  have scale (j l : Fin 5) : a j*c l+b j*d l =
      (A (T j) i*B i (T l)+A (T j) k*B k (T l))*w (T l)/w (T j) := by
    dsimp [a,b,c,d]
    field_simp [vi,vk,wt] <;> ring
  have diag (j : Fin 5) : 1-(a j*c j+b j*d j)=C j j := by
    rw [scale,mul_div_cancel_right₀ _ (wt j)]
    have e := ent j j
    rw [Matrix.one_apply_eq] at e
    linear_combination -e
  obtain single|double := five_minor a b c d row (col i vi) (col k vk)
  · obtain ⟨j,h⟩ := single
    rw [diag] at h
    obtain ⟨z,_,hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact Or.inl ⟨j,z,(mul_ne_zero_iff.mp hz).1,(mul_ne_zero_iff.mp hz).2⟩
  · obtain ⟨j,l,jl,h⟩ := double
    have off (r s : Fin 5) (rs : r ≠ s) : a r*c s+b r*d s = -(C r s)*w (T s)/w (T r) := by
      rw [scale]
      have e := ent r s
      rw [Matrix.one_apply_ne (T.injective.ne rs)] at e
      rw [show A (T r) i*B i (T s)+A (T r) k*B k (T s) = -(C r s) by linear_combination e]
    dsimp only at h
    rw [diag,diag,off j l jl,off l j jl.symm] at h
    have cancel : -(C j l)*w (T l)/w (T j)*(-(C l j)*w (T j)/w (T l)) = C j l*C l j := by
      field_simp [wt] <;> ring
    rw [cancel] at h
    exact Or.inr ⟨j,l,jl,common_pair (fun z : {z : Fin n // z ≠ i ∧ z ≠ k} => A (T j) z.val)
      (fun z => A (T l) z.val) (fun z => B z.val (T j)) (fun z => B z.val (T l)) h⟩

end JaegerMinor

namespace JaegerBalance
open JaegerMatrix JaegerMinor JaegerExchange JaegerPivotRank Finset Matrix
variable {n : ℕ}

def Balanced (A : Mat n) : Prop := ∃ B : Mat n, IsUnit B.det ∧ ∃ u : Fin n → F,
    (nzSet u).card=3 ∧ (nzSet (B.mulVec u)).card=4 ∧ (Witness B → Witness A)

private theorem lift {A B : Mat n} (h : Witness B → Witness A) (got : Balanced B) : Balanced A := by
  obtain ⟨D,unit,u,three,four,back⟩ := got
  exact ⟨D,unit,u,three,four,h ∘ back⟩

private theorem inverse_win (A : Mat n) (ha : IsUnit A.det) : Witness A⁻¹ → Witness A := by
  rintro ⟨x,y,hx,hy,eqn⟩
  refine ⟨y,x,hy,hx,?_⟩
  rw [← eqn,mulVec_mulVec,A.mul_nonsing_inv ha,one_mulVec]

private theorem balanced_small (A : Mat n) (ha : IsUnit A.det) (v : Fin n → F)
    (sizes : ((nzSet v).card=3 ∧ (nzSet (A.mulVec v)).card=4) ∨
      ((nzSet v).card=4 ∧ (nzSet (A.mulVec v)).card=3)) : Balanced A := by
  rcases sizes with h|h
  · exact ⟨A,ha,v,h.1,h.2,id⟩
  · refine ⟨A⁻¹,?_,A.mulVec v,h.2,?_,inverse_win A ha⟩
    · exact Matrix.isUnit_det_of_left_inverse (A.mul_nonsing_inv ha)
    · rw [mulVec_mulVec,A.nonsing_inv_mul ha,one_mulVec]; exact h.1

private def one (k : Fin n) : Fin 1 ↪ Fin n := ⟨fun _ => k,fun _ _ _ => Subsingleton.elim ..⟩
private def two (k l : Fin n) (ne : k ≠ l) : Fin 2 ↪ Fin n :=
  ⟨![k,l],fun a b h => by fin_cases a <;> fin_cases b <;> simp_all [Ne.symm]⟩

private theorem use_two (A : Mat n) (ha : IsUnit A.det) (v : Fin n → F)
    (k l u w : Fin n) (kl : k≠l) (uw : u≠w)
    (vk : v k=0) (vl : v l=0) (yu : A.mulVec v u ≠0) (yw : A.mulVec v w ≠0)
    (left : A u k*A w l-A u l*A w k≠0)
    (right : A⁻¹ k u*A⁻¹ l w-A⁻¹ k w*A⁻¹ l u≠0)
    (sz : (nzSet v).card+(nzSet (A.mulVec v)).card=7) (small : 1 ≤ (nzSet v).card ∧ (nzSet v).card ≤ 2) :
    Balanced A := by
  let s := two k l kl
  let t := two u w uw
  have L : IsUnit (A.submatrix t s).det := isUnit_iff_ne_zero.mpr (by
    rw [Matrix.det_fin_two]; exact left)
  have R : IsUnit (A⁻¹.submatrix s t).det := isUnit_iff_ne_zero.mpr (by
    rw [Matrix.det_fin_two]; exact right)
  obtain ⟨B,hB,x,hw,hz,back⟩ := exchange A ha v s t L R
    (by intro j; fin_cases j <;> first | exact vk | exact vl)
    (by intro j; fin_cases j <;> first | exact yu | exact yw)
  apply lift back (balanced_small B hB x _)
  simp only [Fintype.card_fin] at hw hz
  omega

private theorem indices (v : Fin n → F) {k : ℕ} (size : (nzSet v).card=k) :
    ∃ t : Fin k ↪ Fin n, (∀ j, v (t j) ≠ 0) ∧ (∀ j, v j ≠ 0 → j ∈ Set.range t) := by
  let e : Fin k ≃ nzSet v := Fintype.equivOfCardEq (by simp [size])
  refine ⟨e.toEmbedding.trans (Function.Embedding.subtype _),fun j => (mem_filter.mp (e j).property).2,?_⟩
  intro j hj
  obtain ⟨b,hb⟩ := e.surjective ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  exact ⟨b,congrArg Subtype.val hb⟩

private theorem one_six (A : Mat n) (ha : IsUnit A.det) (v : Fin n → F)
    (h1 : (nzSet v).card=1) (h6 : (nzSet (A.mulVec v)).card=6) : Balanced A := by
  obtain ⟨i,hi⟩ := card_eq_one.mp h1
  have vi : v i ≠ 0 := (mem_filter.mp (show i ∈ nzSet v by simp [hi])).2
  have none (j : Fin n) (ne : j ≠ i) : v j = 0 := by
    by_contra h
    have hj : j ∈ nzSet v := mem_filter.mpr ⟨mem_univ _,h⟩
    simpa [hi,ne] using hj
  have ev : v = Pi.single i (v i) := by
    funext j; by_cases h : j=i <;> simp [h,none]
  obtain ⟨T,nz,cover⟩ := indices (A.mulVec v) h6
  have source (j : Fin n) (h : A j i ≠ 0) : j ∈ Set.range T := by
    apply cover
    conv_lhs => rw [ev,Matrix.mulVec_single]
    exact mul_ne_zero h vi
  obtain ⟨u,w,uw,k,l,kl,left,right⟩ := column_six_minors A A⁻¹ (A.mul_nonsing_inv ha) (A.nonsing_inv_mul ha) i T source
  exact use_two A ha v k.val l.val (T u) (T w) (fun e => kl (Subtype.ext e)) (T.injective.ne uw)
    (none _ k.property) (none _ l.property) (nz _) (nz _) left right (by omega) (by omega)

private theorem two_five (A : Mat n) (ha : IsUnit A.det) (v : Fin n → F)
    (h2 : (nzSet v).card=2) (h5 : (nzSet (A.mulVec v)).card=5) : Balanced A := by
  obtain ⟨i,k,ik,ss⟩ := card_eq_two.mp h2
  have vi : v i ≠ 0 := (mem_filter.mp (show i ∈ nzSet v by simp [ss])).2
  have vk : v k ≠ 0 := (mem_filter.mp (show k ∈ nzSet v by simp [ss])).2
  have outside (j : Fin n) (ji : j≠i) (jk : j≠k) : v j=0 := by
    by_contra h
    have hj : j ∈ nzSet v := mem_filter.mpr ⟨mem_univ _,h⟩
    simpa [ss,ji,jk] using hj
  obtain ⟨T,nz,cover⟩ := indices (A.mulVec v) h5
  have bw : A⁻¹.mulVec (A.mulVec v) = v := by rw [mulVec_mulVec,A.nonsing_inv_mul ha,one_mulVec]
  obtain small|big := two_five_minors A A⁻¹ (A.mul_nonsing_inv ha) v (A.mulVec v) rfl bw i k ik
    vi vk outside T nz (fun j hj => by by_contra h; exact hj (cover j h))
  · obtain ⟨j,x,hx,hy⟩ := small
    let s := one x.val
    let t := one (T j)
    have L : IsUnit (A.submatrix t s).det := isUnit_iff_ne_zero.mpr (by rw [det_unique]; exact hx)
    have R : IsUnit (A⁻¹.submatrix s t).det := isUnit_iff_ne_zero.mpr (by rw [det_unique]; exact hy)
    obtain ⟨B,unit,u,hw,hz,back⟩ := exchange A ha v s t L R
      (fun _ => outside x.val x.property.1 x.property.2) (fun _ => nz j)
    apply lift back (balanced_small B unit u _)
    simp only [Fintype.card_fin] at hw hz
    omega
  · obtain ⟨j,l,jl,x,y,xy,left,right⟩ := big
    exact use_two A ha v x.val y.val (T j) (T l) (fun h => xy (Subtype.ext h)) (T.injective.ne jl)
      (outside _ x.property.1 x.property.2) (outside _ y.property.1 y.property.2)
      (nz _) (nz _) left right (by omega) (by omega)

private theorem oriented (A : Mat n) (ha : IsUnit A.det) (v : Fin n → F)
    (low : 0 < (nzSet v).card ∧ (nzSet v).card ≤ 3)
    (sum : (nzSet v).card + (nzSet (A.mulVec v)).card=7) : Balanced A := by
  rcases (by omega : (nzSet v).card=1 ∨ (nzSet v).card=2 ∨ (nzSet v).card=3) with h|h|h
  · exact one_six A ha v h (by omega)
  · exact two_five A ha v h (by omega)
  · exact balanced_small A ha v (Or.inl ⟨h,by omega⟩)

/-- In any dimension, a putative counterexample with a weight-seven graph
vector can be represented by a matrix with a three-input, four-output direction. -/
theorem balance_seven (A : Mat n) (ha : IsUnit A.det) (v : Fin n → F)
    (sum : (nzSet v).card+(nzSet (A.mulVec v)).card=7) : Balanced A := by
  have pos {x : Fin n → F} (h : (nzSet x).card=0) : x=0 := by
    funext k; by_contra nz
    have m : k ∈ nzSet x := mem_filter.mpr ⟨mem_univ _,nz⟩
    exact (Nat.ne_of_gt (card_pos.mpr ⟨k,m⟩)) h
  have back : A⁻¹.mulVec (A.mulVec v) = v := by rw [mulVec_mulVec,A.nonsing_inv_mul ha,one_mulVec]
  have pv : 0 < (nzSet v).card := by
    by_contra! z
    have eq := pos (by omega : (nzSet v).card=0)
    simp [eq,nzSet] at sum
  have py : 0 < (nzSet (A.mulVec v)).card := by
    by_contra! z
    have eq := pos (by omega : (nzSet (A.mulVec v)).card=0)
    rw [eq,mulVec_zero] at back
    simp [← back,nzSet] at pv
  by_cases small : (nzSet v).card ≤ 3
  · exact oriented A ha v ⟨pv,small⟩ sum
  · apply lift (inverse_win A ha) (oriented A⁻¹ _ (A.mulVec v) ⟨py,by omega⟩ _)
    · exact Matrix.isUnit_det_of_left_inverse (A.mul_nonsing_inv ha)
    · rw [back]; omega

end JaegerBalance

namespace JaegerFourRoots
open JaegerMatrix JaegerRectangle Matrix Finset Module
variable {n : ℕ}

abbrev Fixed (v : Fin n → F) := {i : Fin n // v i = 0}
abbrev Moved (v : Fin n → F) := {i : Fin n // v i ≠ 0}

def extend (v : Fin n → F) : (Fixed v → F) →ₗ[F] (Fin n → F) where
  toFun x i := if h : v i = 0 then x ⟨i,h⟩ else 0
  map_add' _ _ := by ext i; split <;> simp_all
  map_smul' _ _ := by ext i; split <;> simp_all

/-- The last coordinate is the sum of normalized moving output coordinates.
The other coordinates are the fixed output entries. -/
def residual (A : Mat n) (v : Fin n → F) :
    (Fixed v → F) →ₗ[F] ((Fixed (A.mulVec v) ⊕ Unit) → F) :=
  let M := A.mulVecLin.comp (extend v)
  LinearMap.pi (fun j => match j with
    | .inl i => (LinearMap.proj i.val).comp M
    | .inr _ => ∑ i : Moved (A.mulVec v),
        (A.mulVec v i.val)⁻¹ • ((LinearMap.proj i.val).comp M))

set_option maxHeartbeats 1500000 in
private theorem four_values : ∀ f : Fin 4 → F, (∑ i, f i) ≠ 0 →
    ∃ t : F, t ≠ 0 ∧ ∀ i, f i+t ≠ 0 := by decide +kernel

/-- An order reduction valid in arbitrary dimension. If a direction has four
moving output coordinates, surjectivity of the explicit residual map suffices
to lift the nowhere-zero theorem on its fixed input coordinates. -/
theorem four_root_transfer (A : Mat n) (v : Fin n → F)
    (four : Fintype.card (Moved (A.mulVec v)) = 4)
    (sur : Function.Surjective (residual A v)) (small : Good (Fintype.card (Fixed v))) :
    Witness A := by
  classical
  let w := A.mulVec v
  let X : (Fixed v → F) →ₗ[F] (Fixed v → F) := LinearMap.id
  have base : Good (finrank F (Fixed v → F)) := by simpa using small
  obtain ⟨u,hx,hy⟩ := avoid_surjective X (residual A v) Function.surjective_id sur base
  let a := extend v u
  let b := A.mulVec a
  let f (i : Moved w) := (w i.val)⁻¹ * b i.val
  have nz := hy (.inr ())
  have nzsum : (∑ i : Moved w, f i) ≠ 0 := by
    simpa [residual,LinearMap.sum_apply,f,w,b,a] using nz
  let e : Fin 4 ≃ Moved w := Fintype.equivOfCardEq (by simp [w,four])
  have nz' : (∑ k : Fin 4, f (e k)) ≠ 0 := by rw [e.sum_comp f]; exact nzsum
  obtain ⟨t,ht,avoid⟩ := four_values (fun k => f (e k)) nz'
  refine ⟨a+t • v,b+t • w,?_,?_,by rw [Matrix.mulVec_add,Matrix.mulVec_smul]⟩
  · intro i
    by_cases hi : v i = 0
    · simpa [a,extend,hi,X] using hx ⟨i,hi⟩
    · simpa [a,extend,hi,ht] using mul_ne_zero ht hi
  · intro i
    by_cases hi : w i = 0
    · have hb : b i ≠ 0 := hy (.inl ⟨i,hi⟩)
      simpa [hi] using hb
    · obtain ⟨k,hk⟩ := e.surjective ⟨i,hi⟩
      have good := avoid k
      rw [hk] at good
      change (w i)⁻¹ * b i+t ≠ 0 at good
      change b i+t*w i ≠ 0
      intro eqn
      apply good
      apply (mul_right_cancel₀ hi)
      rw [zero_mul,add_mul,mul_comm (w i)⁻¹ (b i),mul_assoc,inv_mul_cancel₀ hi,mul_one,eqn]

end JaegerFourRoots

namespace JaegerFourRoots
open JaegerMatrix Finset Matrix
variable {n : ℕ}

/-- Only entries of the inverse matrix at moving input and output coordinates
enter this test. In the three-by-four case it is a square four-row matrix. -/
def localMap (B : Mat n) (v w : Fin n → F) (h : Moved w → F) : Moved v ⊕ Unit → F :=
  Sum.elim (fun i => ∑ j : Moved w, B i.val j.val * (w j.val * h j)) (fun _ => ∑ j, h j)

theorem residual_surjective (A B : Mat n) (ab : A*B=1) (v : Fin n → F)
    (sur : Function.Surjective (localMap B v (A.mulVec v))) :
    Function.Surjective (residual A v) := by
  classical
  intro target
  let w := A.mulVec v
  let y₀ := extend w (fun i => target (.inl i))
  let rhs : Moved v ⊕ Unit → F := Sum.elim (fun i => -(B.mulVec y₀ i.val))
    (fun _ => target (.inr ()))
  obtain ⟨h,hh⟩ := sur rhs
  let extra (j : Fin n) : F := if e : w j ≠ 0 then w j * h ⟨j,e⟩ else 0
  let y := y₀+extra
  let x := B.mulVec y
  have moving (i : Moved v) : x i.val = 0 := by
    have m := congrFun hh (.inl i)
    change (∑ j : Moved w, B i.val j.val * (w j.val * h j)) = -(B.mulVec y₀ i.val) at m
    have e : B.mulVec extra i.val = ∑ j : Moved w, B i.val j.val * (w j.val * h j) := by
      change (∑ j : Fin n, B i.val j * extra j) = _
      calc
        _ = ∑ j ∈ univ.filter (fun j => w j ≠ 0), B i.val j*extra j := by
          symm
          apply sum_subset (filter_subset ..)
          intro j _ hj
          have z : w j = 0 := by simpa using hj
          simp [extra,z]
        _ = ∑ j : Moved w, B i.val j.val * extra j.val :=
          sum_subtype _ (p:=fun j => w j ≠ 0) (by simp) _
        _ = _ := sum_congr rfl (fun j _ => by simp [extra,j.property])
    change (B.mulVec (y₀+extra)) i.val = 0
    rw [mulVec_add,Pi.add_apply,e,m,add_neg_cancel]
  let u (i : Fixed v) := x i.val
  have xx : extend v u = x := by
    funext i
    by_cases z : v i=0
    · simp [extend,u,z]
    · simpa [extend,z] using (moving ⟨i,z⟩).symm
  have image : A.mulVec (extend v u) = y := by rw [xx]; change A.mulVec (B.mulVec y)=y
                                               rw [mulVec_mulVec,ab,one_mulVec]
  refine ⟨u,funext fun j => ?_⟩
  cases j with
  | inl i =>
    change A.mulVec (extend v u) i.val = _
    rw [image]
    have z : w i.val=0 := i.property
    simp [y,y₀,extend,extra,z]
  | inr k =>
    cases k
    have m := congrFun hh (.inr ())
    change ∑ j : Moved w, h j = target (.inr ()) at m
    have eqn (i : Moved w) : y i.val = w i.val*h i := by
      simp [y,y₀,extend,extra,i.property]
    change (∑ i : Moved w, (w i.val)⁻¹ • ((LinearMap.proj i.val).comp
      (A.mulVecLin.comp (extend v)))) u = target (.inr ())
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,
      LinearMap.proj_apply,Matrix.mulVecLin_apply,smul_eq_mul,image]
    rw [← m]
    apply sum_congr rfl
    intro i _
    rw [eqn,← mul_assoc,inv_mul_cancel₀ i.property,one_mul]

/-- A nonsingular local four-row test lifts the smaller-dimensional solution. -/
theorem four_root_minor (A : Mat n) (ha : IsUnit A.det) (v : Fin n → F)
    (four : Fintype.card (Moved (A.mulVec v)) = 4)
    (sur : Function.Surjective (localMap A⁻¹ v (A.mulVec v)))
    (small : Good (Fintype.card (Fixed v))) : Witness A :=
  four_root_transfer A v four (residual_surjective A A⁻¹ (A.mul_nonsing_inv ha) v sur) small

end JaegerFourRoots

namespace JaegerFiveRoots
open JaegerMatrix JaegerMoving JaegerRectangle Module Matrix Finset
variable {n : ℕ}

def form (A : Mat n) : Fin n ⊕ Fin n → Module.Dual F (Fin n → F)
  | .inl i => LinearMap.proj i
  | .inr j => (LinearMap.proj j).comp A.mulVecLin

abbrev Static (A : Mat n) (v : Fin n → F) := {i // form A i v = 0}
abbrev MovingLabels (A : Mat n) (v : Fin n → F) := {i // form A i v ≠ 0}

private theorem missing (r : F → F) (nz : ∑ i, r i ≠ 0) : ∃ t, ∀ i, r i+t ≠ 0 := by
  classical
  by_contra! all
  have sur : Function.Surjective r := by
    intro z
    obtain ⟨i,hi⟩ := all (-z)
    exact ⟨i,sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hi)⟩
  let e := Equiv.ofBijective r ⟨Finite.injective_iff_surjective.mpr sur,sur⟩
  have total := e.sum_comp (fun z : F => z)
  apply nz
  exact total.trans (by decide +kernel)

/-- A rank test for contracting a direction. On the chosen subspace every moving
coordinate has one of five normalized linear forms. The fixed forms can be split
between two independent families, with the sum of the five representatives added
to the second family. -/
theorem transfer (A : Mat n) (v : Fin n → F) (U : Submodule F (Fin n → F))
    (K : Finset (Static A v)) (r : F → Module.Dual F U)
    (roots : ∀ i : MovingLabels A v, ∃ j : F,
      (form A i.val v)⁻¹ • ((form A i.val).comp U.subtype) = r j)
    (left : LinearIndependent F (fun i : K => (form A i.val.val).comp U.subtype))
    (right : LinearIndependent F (fun j : (Kᶜ : Finset (Static A v)) ⊕ Unit =>
      Sum.elim (fun i : (Kᶜ : Finset (Static A v)) => (form A i.val.val).comp U.subtype)
        (fun _ : Unit => ∑ k, r k) j))
    (small : Good (finrank F U)) : Witness A := by
  classical
  obtain ⟨u,hu,hy⟩ := JaegerForms.avoid_two_families _ _ left right small
  have nonzeroSum : ∑ i, r i u ≠ 0 := by
    have h := hy (.inr ())
    simpa [LinearMap.sum_apply] using h
  obtain ⟨t,avoid⟩ := missing (fun i => r i u) nonzeroSum
  have win (i : Fin n ⊕ Fin n) : form A i (u.val+t • v) ≠ 0 := by
    by_cases z : form A i v = 0
    · let k : Static A v := ⟨i,z⟩
      have fixed : form A i u.val ≠ 0 := by
        by_cases hk : k ∈ K
        · exact hu ⟨k,hk⟩
        · exact hy (.inl ⟨k,mem_compl.mpr hk⟩)
      simpa [z] using fixed
    · obtain ⟨j,matchr⟩ := roots ⟨i,z⟩
      have evalr := congrArg (fun l : Module.Dual F U => l u) matchr
      change (form A i v)⁻¹ * (form A i u.val) = r j u at evalr
      have miss := avoid j
      rw [← evalr] at miss
      intro bad
      apply miss
      apply mul_right_cancel₀ z
      rw [zero_mul,add_mul,mul_comm (form A i v)⁻¹ (form A i u.val),
        mul_assoc,inv_mul_cancel₀ z,mul_one]
      simpa using bad
  exact ⟨u.val+t • v,_,fun i => win (.inl i),fun i => win (.inr i),rfl⟩

end JaegerFiveRoots

#print axioms JaegerBalance.balance_seven
#print axioms JaegerFourRoots.four_root_minor
#print axioms JaegerFiveRoots.transfer
