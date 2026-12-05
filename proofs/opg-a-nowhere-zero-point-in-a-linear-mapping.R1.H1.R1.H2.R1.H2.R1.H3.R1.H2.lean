import OMAReductions.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Finset.Sum
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Module
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.CrossProduct

-- Credit: @menelikbaye-digitalmethod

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

namespace JaegerSubcode
open Finset Module JaegerMatrix
variable {I U : Type*} [Fintype I] [AddCommGroup U] [Module F U]

noncomputable def active (c : I → Module.Dual F U) : Finset I :=
  @Finset.filter I (fun i => c i ≠ 0) (fun _ => Classical.propDecidable _) univ

theorem in_active (c : I → Module.Dual F U) (i : I) :
    i ∈ active c ↔ c i ≠ 0 := by
  exact (@Finset.mem_filter I (fun i => c i ≠ 0) (fun _ => Classical.propDecidable _) univ i).trans
    (and_iff_right (mem_univ i))

def weight (c : I → Module.Dual F U) (x : U) : ℕ := (univ.filter (fun i => c i x ≠ 0)).card

theorem weight_le (c : I → Module.Dual F U) (x : U) : weight c x ≤ (active c).card := by
  classical
  apply card_le_card
  intro i hi
  exact (in_active c i).mpr (fun h => (mem_filter.mp hi).2 (by simp [h]))

variable [Fintype U] [FiniteDimensional F U]

/-- Every active coordinate is nonzero on exactly four fifths of the subspace. -/
theorem sum_weight (c : I → Module.Dual F U) (d : ℕ) (hd : finrank F U = d+1) :
    ∑ x : U, weight c x = (active c).card * (4 * 5^d) := by
  classical
  have cardU := Module.card_eq_pow_finrank (K := F) (V := U)
  rw [hd,ZMod.card,pow_succ] at cardU
  have each (i : I) : (univ.filter (fun x : U => c i x ≠ 0)).card =
      if c i ≠ 0 then 4 * 5^d else 0 := by
    by_cases hi : c i = 0
    · simp [hi]
    simp only [ne_eq,hi,not_false_eq_true,if_true]
    have hk := (c i).finrank_ker_add_one_of_ne_zero hi
    have kd : finrank F (c i).ker = d := by omega
    have cardK := Module.card_eq_pow_finrank (K := F) (V := (c i).ker)
    rw [kd,ZMod.card] at cardK
    have zeros : (univ.filter (fun x : U => c i x = 0)).card = Fintype.card (c i).ker := by
      rw [Fintype.card_subtype]
      simp only [LinearMap.mem_ker]
    have all := card_filter_add_card_filter_not (s := (univ : Finset U)) (fun x => c i x = 0)
    rw [zeros,cardK,card_univ,cardU] at all
    omega
  simp only [weight,card_filter]
  rw [sum_comm]
  simp_rw [← card_filter,each]
  simp [active,Finset.sum_ite,Finset.filter_not]

/-- A three-dimensional subspace of a quinary code with minimum distance
seven cannot contain 85 codewords of weight seven. -/
theorem rank_three_few (c : I → Module.Dual F U) (dim : finrank F U = 3)
    (dist : ∀ x : U, x ≠ 0 → 7 ≤ weight c x) :
    (univ.filter fun x : U => weight c x = 7).card < 85 := by
  classical
  by_contra! many
  obtain ⟨t,sub,ct⟩ := exists_subset_card_eq many
  let s := (active c).card
  have cu : Fintype.card U = 125 := by
    rw [Module.card_eq_pow_finrank (K := F),dim,ZMod.card]
    decide
  have rest : (univ \ t).card = 40 := by rw [card_sdiff_of_subset (subset_univ _),card_univ,cu,ct]
  have small : s ≤ 9 := by
    have rem := sum_le_sum (s := univ \ t) (fun x _ => weight_le c x)
    rw [sum_const,rest,smul_eq_mul] at rem
    have inT : ∑ x ∈ t, weight c x = 85 * 7 := by
      calc
        _ = ∑ _x ∈ t, 7 := sum_congr rfl (fun x hx => (mem_filter.mp (sub hx)).2)
        _ = _ := by rw [sum_const,ct]; rfl
    have partition := sum_sdiff (f := weight c) (subset_univ t)
    rw [sum_weight c 2 dim,inT] at partition
    dsimp [s]
    omega
  have ha : (active c).Nonempty := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < t.card by omega)
    have w := (mem_filter.mp (sub hx)).2
    exact card_pos.mp (lt_of_lt_of_le (by omega : 0 < weight c x) (weight_le c x))
  obtain ⟨i,hi⟩ := ha
  have nz : c i ≠ 0 := (in_active c i).mp hi
  let K := (c i).ker
  let e (j : I) := (c j).comp K.subtype
  have kd : finrank F K = 2 := by
    change finrank F (c i).ker = 2
    have h := (c i).finrank_ker_add_one_of_ne_zero nz
    omega
  have used : active e ⊆ (active c).erase i := by
    intro j hj
    have hj' : e j ≠ 0 := (in_active e j).mp hj
    apply mem_erase.mpr
    constructor
    · rintro rfl
      exact hj' (LinearMap.ext fun x => x.property)
    · exact (in_active c j).mpr (fun hz => hj' (by simp [e,hz]))
  have cap := card_le_card used
  rw [card_erase_of_mem hi] at cap
  have ck : Fintype.card K = 25 := by
    rw [Module.card_eq_pow_finrank (K := F),kd,ZMod.card]
    decide
  have all := sum_weight e 1 kd
  have lo := sum_le_sum (s := (univ : Finset K).erase 0) (fun x hx =>
    dist x.val (fun hz => (mem_erase.mp hx).1 (Subtype.ext hz)))
  rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,ck,smul_eq_mul] at lo
  have ub := sum_le_sum_of_subset (f := weight e) (erase_subset 0 (univ : Finset K))
  change ∑ x ∈ (univ : Finset K).erase 0, weight e x ≤ _ at ub
  change _ ≤ ∑ x ∈ (univ : Finset K).erase 0, weight e x at lo
  dsimp [s] at small
  omega

end JaegerSubcode

namespace JaegerShortening
open JaegerMatrix JaegerSubcode Finset Module
variable {I X : Type*} [Fintype I] [DecidableEq I] [AddCommGroup X] [Module F X]
variable [FiniteDimensional F X]

def space (c : I → Module.Dual F X) (s : Finset I) : Submodule F X where
  carrier := {x | ∀ i ∉ s, c i x=0}
  zero_mem' := by simp
  add_mem' := fun hx hy i hi => by rw [map_add,hx i hi,hy i hi,add_zero]
  smul_mem' := fun t x hx i hi => by rw [map_smul,hx i hi,smul_zero]

def coords (c : I → Module.Dual F X) (s : Finset I) (i : I) : Module.Dual F (space c s) :=
  (c i).comp (space c s).subtype
noncomputable def rank (c : I → Module.Dual F X) (s : Finset I) := finrank F (space c s)

theorem active_subset (c : I → Module.Dual F X) (s : Finset I) : active (coords c s) ⊆ s := by
  classical
  intro i hi
  by_contra absent
  exact (in_active (coords c s) i).mp hi (LinearMap.ext fun x => x.property i absent)

theorem erase_rank (c : I → Module.Dual F X) (s : Finset I) (i : I) :
    rank c s = rank c (s.erase i) + if i ∈ active (coords c s) then 1 else 0 := by
  classical
  let S := space c s
  let T := space c (s.erase i)
  have sub : T ≤ S := fun _ hx j hj => hx j (fun h => hj (mem_erase.mp h).2)
  have eqn : T.comap S.subtype = (coords c s i).ker := by
    ext x
    constructor
    · intro h
      exact (show x.val ∈ T from h) i (by simp)
    · intro h
      change ∀ j ∉ s.erase i, c j x.val=0
      intro j hj
      by_cases same : j=i
      · subst j; exact h
      · exact x.property j (fun hs => hj (mem_erase.mpr ⟨same,hs⟩))
  have dims := (Submodule.comapSubtypeEquivOfLe sub).finrank_eq
  rw [eqn] at dims
  by_cases active_i : coords c s i = 0
  · have h : i ∉ active (coords c s) := by simp [active,active_i]
    rw [if_neg h,add_zero]
    rw [active_i,LinearMap.ker_zero,finrank_top] at dims
    exact dims
  · have h : i ∈ active (coords c s) := (in_active (coords c s) i).mpr active_i
    rw [if_pos h]
    have r := (coords c s i).finrank_ker_add_one_of_ne_zero active_i
    rw [dims] at r
    exact r.symm

/-- Any subcode of dimension at least two contains a two-dimensional subcode
after erasing at most one coordinate for each dimension lost. -/
theorem grow_support (c : I → Module.Dual F X) (d : ℕ)
    (separates : ∀ x : X, (∀ i, c i x=0) → x=0)
    (two : ∀ s, rank c s=2 → d ≤ s.card) :
    ∀ s, 2 ≤ rank c s → d + (rank c s-2) ≤ s.card := by
  classical
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro h
    by_cases exactTwo : rank c s=2
    · simpa [exactTwo] using two s exactTwo
    have used : (active (coords c s)).Nonempty := by
      by_contra! empty
      have bottom : space c s=⊥ := by
        apply eq_bot_iff.mpr
        intro x hx
        apply separates x
        intro i
        have zero : coords c s i=0 := by
          by_contra nz
          have mem : i ∈ active (coords c s) := (in_active (coords c s) i).mpr nz
          simpa [empty] using mem
        exact DFunLike.congr_fun zero (⟨x,hx⟩ : space c s)
      have z : rank c s=0 := by simp [rank,bottom]
      omega
    obtain ⟨i,hi⟩ := used
    have hs := active_subset c s hi
    have relation := erase_rank c s i
    rw [if_pos hi] at relation
    have low := ih (s.erase i) (erase_ssubset hs) (by omega)
    have card := card_erase_add_one hs
    omega

end JaegerShortening

namespace JaegerGraphRanks
open JaegerMatrix JaegerMoment JaegerShortening Module Matrix Finset
variable {n : ℕ}
abbrev N (n : ℕ) := Fin n ⊕ Fin n
def primal (A : Mat n) : N n → Module.Dual F (Fin n → F)
  | .inl i => LinearMap.proj i
  | .inr i => (LinearMap.proj i).comp A.mulVecLin
def dual (A : Mat n) : N n → Module.Dual F (Fin n → F)
  | .inl i => (LinearMap.proj i).comp A.transpose.mulVecLin
  | .inr i => LinearMap.proj i

private def graph (A : Mat n) : (Fin n → F) →ₗ[F] (N n → F) where
  toFun := graphWord A
  map_add' x y := by funext k; cases k <;> simp [graphWord,mulVec_add]
  map_smul' t x := by funext k; cases k <;> simp [graphWord,mulVec_smul]
private noncomputable def ge (A : Mat n) : (Fin n → F) ≃ₗ[F] (graph A).range :=
  LinearEquiv.ofInjective (graph A) fun _ _ h => funext fun i => congrFun h (.inl i)
private noncomputable def de (A : Mat n) : (Fin n → F) ≃ OrthogonalWords (graph A).range where
  toFun y := ⟨dualWord A y,fun x => by
    obtain ⟨z,hz⟩ := x.property
    rw [← hz]
    change dualWord A y ⬝ᵥ graphWord A z=0
    simp [dualWord,graphWord,dotProduct_mulVec]⟩
  invFun y := y.val ∘ Sum.inr
  left_inv _ := rfl
  right_inv y := by
    apply Subtype.ext
    funext k
    cases k with
    | inr j => rfl
    | inl i =>
      have h := y.property (ge A (Pi.single i 1))
      change dotProduct y.val (graphWord A (Pi.single i 1)) = 0 at h
      conv at h => lhs; arg 1; rw [← Sum.elim_comp_inl_inr y.val]
      rw [graphWord,sumElim_dotProduct_sumElim,dotProduct_mulVec,dotProduct_single_one,
        dotProduct_single_one] at h
      exact (eq_neg_of_add_eq_zero_left h).symm

private theorem signed_zero (A : Mat n) (y : Fin n → F) (i : N n) :
    dual A i y=0 ↔ dualWord A y i=0 := by
  cases i with
  | inl j => change A.transpose.mulVec y j=0 ↔ -(A.vecMul y j)=0; rw [mulVec_transpose]; simp
  | inr j => rfl

/-- The two complementary shortenings of a graph code and its orthogonal
have dimensions differing by the size of the projected coordinate set minus n. -/
theorem complementary (A : Mat n) (s : Finset (N n)) :
    rank (primal A) sᶜ + s.card = n + rank (dual A) s := by
  classical
  let C := (graph A).range
  let E : space (primal A) sᶜ ≃ {x : C // ∀ i ∈ s, x.val i=0} :=
    (ge A).toEquiv.subtypeEquiv (fun x => by
      change (∀ i ∉ sᶜ, primal A i x=0) ↔ _
      simp only [mem_compl,not_not]
      constructor <;> intro h i hi <;> cases i <;> exact h _ hi)
  let D : space (dual A) s ≃ {y : OrthogonalWords C // ∀ i ∉ s,y.val i=0} :=
    (de A).subtypeEquiv (fun x => by
      change (∀ i ∉ s, dual A i x=0) ↔ ∀ i ∉ s, dualWord A x i=0
      simp only [signed_zero])
  let pack : {y : OrthogonalWords C // ∀ i ∉ s,y.val i=0} ≃
      {y : N n → F // (∀ i ∉ s,y i=0) ∧ ∀ x : C, y ⬝ᵥ x.val=0} :=
    ⟨fun y => ⟨y.val.val,y.property,y.val.property⟩,fun y => ⟨⟨y.val,y.property.2⟩,y.property.1⟩,
      fun _ => rfl,fun _ => rfl⟩
  have h := card_vanishing_scaled C s
  have dim : finrank F C=n := by rw [← (ge A).finrank_eq,finrank_fintype_fun_eq_card,Fintype.card_fin]
  rw [← Nat.card_congr E,← Nat.card_congr (D.trans pack),dim,ZMod.card,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=F) (V:=space (primal A) sᶜ),
    Module.card_eq_pow_finrank (K:=F) (V:=space (dual A) s),ZMod.card,← pow_add,← pow_add] at h
  have eqn := Nat.pow_right_injective (by decide : 1 < 5) h
  change finrank F (space (primal A) sᶜ)+s.card = n+finrank F (space (dual A) s)
  omega

end JaegerGraphRanks

namespace JaegerLayers
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

def layer (t : ℕ) : Finset (Finset I) := univ.powersetCard t
theorem in_layer {s : Finset I} {t : ℕ} : s ∈ layer t ↔ s.card=t := by
  simp [layer,mem_powersetCard]

def up (t : ℕ) : Finset (Finset I × I) :=
  ((layer t) ×ˢ univ).filter fun e => e.2 ∉ e.1
def down (t : ℕ) : Finset (Finset I × I) :=
  ((layer t) ×ˢ univ).filter fun e => e.2 ∈ e.1
theorem in_up (t : ℕ) (s : Finset I) (i : I) : (s,i) ∈ up t ↔ s.card=t ∧ i∉s := by
  simp [up,in_layer]
theorem in_down (t : ℕ) (s : Finset I) (i : I) : (s,i) ∈ down t ↔ s.card=t ∧ i∈s := by
  simp [down,in_layer]

/-- Count the same marked extension of a coordinate set in both directions. -/
theorem switch (t : ℕ) (f : Finset I → I → ℕ) :
    ∑ e ∈ up t, f e.1 e.2 = ∑ e ∈ down (t+1), f (e.1.erase e.2) e.2 := by
  refine sum_bij' (fun e _ => (insert e.2 e.1,e.2)) (fun e _ => (e.1.erase e.2,e.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨s,i⟩ h
    obtain ⟨card,ni⟩ := (in_up _ _ _).mp h
    exact (in_down (t+1) (insert i s) i).mpr ⟨by rw [card_insert_of_notMem ni,card],mem_insert_self ..⟩
  · rintro ⟨s,i⟩ h
    obtain ⟨card,mi⟩ := (in_down _ _ _).mp h
    exact (in_up t (s.erase i) i).mpr ⟨by rw [card_erase_of_mem mi,card]; omega,by simp⟩
  · rintro ⟨s,i⟩ h
    simp [(in_up _ _ _).mp h |>.2]
  · rintro ⟨s,i⟩ h
    simp [(in_down _ _ _).mp h |>.2]
  · rintro ⟨s,i⟩ h
    simp [(in_up _ _ _).mp h |>.2]

theorem up_sum (t : ℕ) (f : Finset I → I → ℕ) :
    ∑ e ∈ up t, f e.1 e.2 = ∑ s ∈ layer t, ∑ i ∈ sᶜ, f s i := by
  classical
  rw [up,sum_filter,sum_product]
  apply sum_congr rfl
  intro s _
  rw [← sum_filter]
  congr 1
  ext i; simp

theorem down_sum (t : ℕ) (f : Finset I → I → ℕ) :
    ∑ e ∈ down t, f e.1 e.2 = ∑ s ∈ layer t, ∑ i ∈ s, f s i := by
  classical
  rw [down,sum_filter,sum_product]
  apply sum_congr rfl
  intro s _
  rw [← sum_filter]
  congr 1
  ext i; simp

end JaegerLayers

namespace JaegerFlow
open JaegerLayers Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

def states (r : Finset I → ℕ) (t k : ℕ) :=
  ((layer t).filter fun s => r s=k).card
def indicator (a b k : ℕ) : ℕ := if a=k ∧ b=k+1 then 1 else 0
def edges (r : Finset I → ℕ) (t k : ℕ) :=
  ∑ e ∈ up t, indicator (r e.1) (r (insert e.2 e.1)) k

theorem states_sum (r : Finset I → ℕ) (t k : ℕ) :
    states r t k = ∑ s ∈ layer t, if r s=k then 1 else 0 := by rw [states,card_filter]

private theorem count_base (r : Finset I → ℕ) (t k : ℕ) :
    ∑ e ∈ up t, (if r e.1=k then 1 else 0 : ℕ) = (Fintype.card I-t)*states r t k := by
  rw [up_sum t (fun s _ => if r s=k then 1 else 0),states_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro s hs
  rw [sum_const,card_compl,smul_eq_mul,in_layer.mp hs]

private theorem count_extended (r : Finset I → ℕ) (t k : ℕ) :
    ∑ e ∈ up t, (if r (insert e.2 e.1)=k then 1 else 0 : ℕ) = (t+1)*states r (t+1) k := by
  rw [switch t (fun s i => if r (insert i s)=k then 1 else 0)]
  have eqn : ∑ e ∈ down (t+1), (if r (insert e.2 (e.1.erase e.2))=k then 1 else 0 : ℕ) =
      ∑ e ∈ down (t+1), (if r e.1=k then 1 else 0 : ℕ) := by
    apply sum_congr rfl
    rintro ⟨s,i⟩ h
    simp only [insert_erase ((in_down _ _ _).mp h).2]
  rw [eqn,down_sum (t+1) (fun s _ => if r s=k then 1 else 0),states_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro s hs
  rw [sum_const,smul_eq_mul,in_layer.mp hs]

/-- The extensions in a fixed layer either keep the shortened dimension or
increase it by one. Double counting marked extensions gives the adjacent-layer identity. -/
theorem transition (r : Finset I → ℕ) (inc : ∀ s i, i ∉ s →
    r (insert i s)=r s ∨ r (insert i s)=r s+1) (t k : ℕ) :
    (t+1)*states r (t+1) k + edges r t k =
      (Fintype.card I-t)*states r t k + if 0 < k then edges r t (k-1) else 0 := by
  rw [← count_base,← count_extended]
  by_cases pos : 0 < k
  · rw [if_pos pos,edges,edges,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    rintro ⟨s,i⟩ h
    have step := inc s i ((in_up _ _ _).mp h).2
    dsimp only
    unfold indicator
    split_ifs <;> omega
  · rw [if_neg pos,add_zero,edges,← sum_add_distrib]
    apply sum_congr rfl
    rintro ⟨s,i⟩ h
    have step := inc s i ((in_up _ _ _).mp h).2
    dsimp only
    unfold indicator
    split_ifs <;> omega

end JaegerFlow

namespace JaegerRankCone
open Finset

inductive K where
  | word (dual : Bool) (weight : ℕ)
  | state (edge : Bool) (size rank : ℕ)
  deriving DecidableEq, Repr
inductive R where
  | mass (t : ℕ)
  | moment (dual : Bool) (t : ℕ)
  | flow (t k : ℕ)
  | dualActive (t k : ℕ)
  | graphActive (t k : ℕ)
  | out (t k : ℕ)
  | cap (i : K)
  deriving DecidableEq, Repr

def need (dual : Bool) : ℕ → ℕ
  | 0 => 0
  | 1 => if dual then 5 else 7
  | k+2 => (if dual then 7 else 9)+k
def legal (t k : ℕ) : Bool :=
  decide (t ≤ 26 ∧ k ≤ 13 ∧ k ≤ t ∧ t ≤ 13+k ∧ need true k ≤ t ∧ need false (13+k-t) ≤ 26-t)
def keys : Finset K :=
  (univ ×ˢ range 27).image (fun p : Bool × ℕ => .word p.1 p.2) ∪
  (univ ×ˢ ((range 27) ×ˢ (range 14))).image (fun p : Bool × ℕ × ℕ => .state p.1 p.2.1 p.2.2)
def cap : K → ℕ
  | .word _ _ => 5^13
  | .state e t k => if legal t k then (if e then 26-t else 1)*(26 : ℕ).choose t else 0
def ind (i j : K) : ℤ := if i=j then 1 else 0
def co : R → K → ℤ
  | .mass t, .state false u _ => if t=u then 1 else 0
  | .moment d t, .state false u k =>
      if t=u then ((5 : ℕ)^(if d then k else 13+k-t) : ℕ) else 0
  | .moment d t, .word b w =>
      let s := if d then t else 26-t
      if b=d ∧ w ≤ s then -((26-w).choose (s-w) : ℤ) else 0
  | .flow t k, i =>
      (t+1 : ℤ)*ind (.state false (t+1) k) i - ((26-t : ℕ) : ℤ)*ind (.state false t k) i +
        ind (.state true t k) i - (if 0 < k then ind (.state true t (k-1)) i else 0)
  | .dualActive t k, i =>
      (if 0 < t ∧ 0 < k then ind (.state true (t-1) (k-1)) i else 0) -
        (need true k : ℤ)*ind (.state false t k) i
  | .graphActive t k, i =>
      (((26-t : ℕ) : ℤ)-(need false (13+k-t) : ℤ))*ind (.state false t k) i - ind (.state true t k) i
  | .out t k, i => ((26-t : ℕ) : ℤ)*ind (.state false t k) i - ind (.state true t k) i
  | .cap j, i => -ind j i
  | _, _ => 0
def rhs : R → ℤ
  | .mass t => (26 : ℕ).choose t
  | .cap i => -(cap i : ℤ)
  | _ => 0
def inequality : R → Bool
  | .mass _ | .moment _ _ | .flow _ _ => false
  | _ => true
def val (x : K → ℕ) (f : K → ℤ) : ℤ := ∑ i ∈ keys, f i*(x i : ℤ)
def Valid (x : K → ℕ) (r : R) :=
  if inequality r then rhs r ≤ val x (co r) else rhs r = val x (co r)
abbrev Cert := List (ℤ × R)
def combo : Cert → K → ℤ
  | [],_ => 0
  | (a,r)::l,i => a*co r i+combo l i
def total : Cert → ℤ
  | [] => 0
  | (a,r)::l => a*rhs r+total l

theorem combine (x : K → ℕ) (c : Cert) (rows : ∀ z ∈ c, Valid x z.2)
    (pos : ∀ z ∈ c, inequality z.2 = true → 0 ≤ z.1) : total c ≤ val x (combo c) := by
  induction c with
  | nil => simp [total,combo,val]
  | cons z l ih =>
    obtain ⟨a,r⟩ := z
    have step := ih (fun z hz => rows z (List.mem_cons_of_mem _ hz))
      (fun z hz => pos z (List.mem_cons_of_mem _ hz))
    have hr := rows (a,r) (List.mem_cons_self ..)
    have hr' : a*rhs r ≤ a*val x (co r) := by
      by_cases s : inequality r = true
      · exact mul_le_mul_of_nonneg_left (by simpa [Valid,s] using hr) (pos _ (List.mem_cons_self ..) s)
      · exact le_of_eq (congrArg (a*·) (by simpa [Valid,s] using hr : rhs r = val x (co r)))
    simp only [total,combo,val,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum] at *
    exact add_le_add hr' step

end JaegerRankCone

namespace JaegerShortening
open JaegerMatrix JaegerSubcode JaegerRankCone Finset Module
variable {I X : Type*} [Fintype I] [DecidableEq I] [AddCommGroup X] [Module F X]
    [FiniteDimensional F X] [Fintype X]

theorem restrict_weight (c : I → Module.Dual F X) (s : Finset I) (x : space c s) :
    weight (coords c s) x = weight c x.val := rfl

theorem plane_nine (c : I → Module.Dual F X) (dist : ∀ x : X, x≠0 → 7 ≤ weight c x)
    (s : Finset I) (two : rank c s=2) : 9 ≤ s.card := by
  classical
  let U := space c s
  have dim : finrank F U = 2 := two
  have size : Fintype.card U = 25 := by
    rw [Module.card_eq_pow_finrank (K:=F),dim,ZMod.card]
    decide
  have low := sum_le_sum (s:=(univ : Finset U).erase 0) (fun x hx =>
    dist x.val (fun hz => (mem_erase.mp hx).1 (Subtype.ext hz)))
  rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,size,smul_eq_mul] at low
  have more := sum_le_sum_of_subset (f:=weight (coords c s)) (erase_subset 0 (univ : Finset U))
  have total := sum_weight (coords c s) 1 dim
  have cap := card_le_card (active_subset c s)
  change _ ≤ ∑ x ∈ (univ : Finset U).erase 0, weight (coords c s) x at low
  have joined := low.trans more
  rw [total] at joined
  omega

theorem need_support (b : Bool) (c : I → Module.Dual F X)
    (dist : ∀ x : X, x≠0 → need b 1 ≤ weight c x)
    (two : ∀ s, rank c s=2 → need b 2 ≤ s.card) (s : Finset I) :
    need b (rank c s) ≤ s.card := by
  classical
  have sep : ∀ x : X, (∀ i, c i x=0) → x=0 := by
    intro x h
    by_contra nz
    have hl := dist x nz
    have zero : weight c x=0 := by simp [weight,h]
    cases b <;> simp [zero,need] at hl
  cases eqn : rank c s with
  | zero => simp [need]
  | succ k =>
    cases k with
    | zero =>
      have dim : 0 < finrank F (space c s) := by change 0 < rank c s; omega
      obtain ⟨u,hn⟩ := (Module.finrank_pos_iff_exists_ne_zero (R:=F)).mp dim
      have low := dist u.val (fun hz => hn (Subtype.ext hz))
      have cap := (weight_le (coords c s) u).trans (card_le_card (active_subset c s))
      exact low.trans cap
    | succ k =>
      have all := grow_support c (need b 2) sep two s (by omega)
      rw [eqn] at all
      cases b <;> simpa [need] using all

theorem active_need (b : Bool) (c : I → Module.Dual F X)
    (bound : ∀ s, need b (rank c s) ≤ s.card) (s : Finset I) :
    need b (rank c s) ≤ (active (coords c s)).card := by
  classical
  have eqn : space c (active (coords c s)) = space c s := by
    ext x
    constructor
    · intro hx
      exact fun i hi => hx i (fun mem => hi (active_subset c s mem))
    · intro hx i absent
      have zero : coords c s i=0 := by simpa [active] using absent
      exact DFunLike.congr_fun zero (⟨x,hx⟩ : space c s)
  have h := bound (active (coords c s))
  have rr : rank c (active (coords c s))=rank c s :=
    congrArg (fun U : Submodule F X => finrank F U) eqn
  rwa [rr] at h

end JaegerShortening

namespace JaegerFlow
open JaegerLayers JaegerShortening JaegerRankCone Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem edges_down (r : Finset I → ℕ) (a : Finset I → Finset I) (sub : ∀ s, a s ⊆ s)
    (drop : ∀ s i, r s=r (s.erase i)+(if i ∈ a s then 1 else 0)) (t k : ℕ) :
    edges r t k = ∑ s ∈ layer (t+1), if r s=k+1 then (a s).card else 0 := by
  classical
  rw [edges,switch t (fun s i => indicator (r s) (r (insert i s)) k)]
  rw [down_sum (t+1) (fun s i => indicator (r (s.erase i)) (r (insert i (s.erase i))) k)]
  apply sum_congr rfl
  intro s _
  have count : ∑ i ∈ s, (if i ∈ a s then 1 else 0 : ℕ) = (a s).card := by
    rw [← card_filter]
    exact congrArg Finset.card (by ext j; simp; exact fun h => sub s h)
  by_cases h : r s=k+1
  · rw [if_pos h,← count]
    apply sum_congr rfl
    intro i hi
    rw [insert_erase hi]
    have step := drop s i
    unfold indicator
    split_ifs at * <;> omega
  · rw [if_neg h]
    apply sum_eq_zero
    intro i hi
    simp [indicator,insert_erase hi,h]

theorem active_in (r : Finset I → ℕ) (a : Finset I → Finset I) (sub : ∀ s, a s ⊆ s)
    (drop : ∀ s i, r s=r (s.erase i)+(if i ∈ a s then 1 else 0))
    (need : ℕ → ℕ) (bound : ∀ s, need (r s) ≤ (a s).card) (t k : ℕ) :
    need (k+1)*states r (t+1) (k+1) ≤ edges r t k := by
  rw [edges_down r a sub drop,states_sum,mul_sum]
  apply sum_le_sum
  intro s _
  by_cases hr : r s=k+1
  · simpa [hr] using (hr ▸ bound s : need (k+1) ≤ (a s).card)
  · simp [hr]

theorem active_out (r h : Finset I → ℕ) (a : Finset I → Finset I) (sub : ∀ s, a s ⊆ s)
    (drop : ∀ s i, h s=h (s.erase i)+(if i ∈ a s then 1 else 0))
    (m : ℕ) (dual : ∀ s, h sᶜ+s.card = m+r s)
    (need : ℕ → ℕ) (bound : ∀ s, need (h s) ≤ (a s).card) (t k : ℕ) :
    need (m+k-t)*states r t k + edges r t k ≤ (Fintype.card I-t)*states r t k := by
  classical
  rw [edges,up_sum t (fun s i => indicator (r s) (r (insert i s)) k),
    states_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro s hs
  have st := in_layer.mp hs
  by_cases rs : r s=k
  · simp only [rs,if_true,mul_one]
    have hc := dual s
    have hc' : h sᶜ=m+k-t := by omega
    have low := bound sᶜ
    rw [hc'] at low
    have counts : ∑ i ∈ sᶜ, indicator k (r (insert i s)) k =
        (sᶜ.filter fun i => i ∉ a sᶜ).card := by
      rw [card_filter]
      apply sum_congr rfl
      intro i hi
      have ni : i∉s := mem_compl.mp hi
      have next := dual (insert i s)
      have co : (insert i s)ᶜ = sᶜ.erase i := by ext j; simp [and_comm]
      rw [co,card_insert_of_notMem ni] at next
      have change := drop sᶜ i
      unfold indicator
      split_ifs at * <;> omega
    rw [counts]
    have partition := card_filter_add_card_filter_not (s:=sᶜ) (fun i => i ∈ a sᶜ)
    have subset : sᶜ.filter (fun i => i ∈ a sᶜ)=a sᶜ := by
      ext i; simp; exact fun h => mem_compl.mp (sub sᶜ h)
    rw [subset,card_compl,st] at partition
    omega
  · simp [rs,indicator]

end JaegerFlow

namespace JaegerRankMoment
open JaegerMatrix JaegerLayers JaegerShortening JaegerFlow JaegerSubcode Module Finset
variable {I X : Type*} [Fintype I] [DecidableEq I] [AddCommGroup X] [Module F X]
    [FiniteDimensional F X] [Fintype X]
def words (c : I → Module.Dual F X) (w : ℕ) := (univ.filter fun x : X => weight c x=w).card

private theorem contains_count (z : Finset I) (t : ℕ) :
    ∑ s ∈ layer t, (if z ⊆ s then 1 else 0 : ℕ) = JaegerMoment.extensions (Fintype.card I) t z.card := by
  classical
  rw [← card_filter,JaegerMoment.extensions]
  split_ifs with h
  · simpa [layer] using card_filter_powersetCard_subset z univ t (subset_univ _) h
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨hs,hz⟩ := mem_filter.mp hs
    exact h ((card_le_card hz).trans_eq (in_layer.mp hs))

theorem moment (c : I → Module.Dual F X) (t : ℕ) :
    ∑ s ∈ layer t, 5^(rank c s) =
      ∑ w ∈ range (Fintype.card I+1), words c w * JaegerMoment.extensions (Fintype.card I) t w := by
  classical
  let supp (x : X) := univ.filter fun i => c i x≠0
  have card (s : Finset I) : 5^(rank c s) = ∑ x : X, if supp x ⊆ s then 1 else 0 := by
    rw [← card_filter]
    have defn : (univ.filter fun x : X => supp x ⊆ s) = univ.filter fun x : X => x∈space c s := by
      ext x
      simp only [mem_filter,mem_univ,true_and]
      constructor
      · intro sub i hi
        by_contra ne
        exact hi (sub (mem_filter.mpr ⟨mem_univ _,ne⟩))
      · intro hx i hi
        by_contra absent
        exact (mem_filter.mp hi).2 (hx i absent)
    rw [defn,← Fintype.card_subtype,Module.card_eq_pow_finrank (K:=F),ZMod.card]
    rfl
  simp_rw [card]
  rw [sum_comm]
  simp_rw [contains_count]
  have rangeOf : ∀ x ∈ (univ : Finset X), (supp x).card ∈ range (Fintype.card I+1) := by
    intro x _
    exact mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _))
  have eqn := sum_fiberwise_of_maps_to' rangeOf (JaegerMoment.extensions (Fintype.card I) t)
  simpa [words,weight,supp] using eqn.symm

theorem by_rank (r : Finset I → ℕ) (t m : ℕ) (cap : ∀ s, r s ≤ m) (f : ℕ → ℕ) :
    ∑ k ∈ range (m+1), states r t k * f k = ∑ s ∈ layer t, f (r s) := by
  classical
  have hm : ∀ s ∈ layer t, r s∈range (m+1) := fun s _ => mem_range.mpr (Nat.lt_succ_of_le (cap s))
  simpa [states] using sum_fiberwise_of_maps_to' hm f

theorem complement_sum (f : Finset I → ℕ) (t : ℕ) (ht : t ≤ Fintype.card I) :
    ∑ s ∈ layer t, f sᶜ = ∑ s ∈ layer (Fintype.card I-t), f s := by
  classical
  refine sum_bij' (fun s _ => sᶜ) (fun s _ => sᶜ) ?_ ?_ ?_ ?_ ?_
  · intro s hs; rw [in_layer,card_compl,in_layer.mp hs]
  · intro s hs; rw [in_layer,card_compl,in_layer.mp hs]; omega
  · intro s _; simp
  · intro s _; simp
  · intro s _; rfl

end JaegerRankMoment

namespace JaegerRankCone
open Finset

theorem key_sum (f : K → ℤ) :
    ∑ i ∈ keys, f i = (∑ b : Bool, ∑ w ∈ range 27, f (.word b w)) +
      ∑ e : Bool, ∑ t ∈ range 27, ∑ k ∈ range 14, f (.state e t k) := by
  classical
  let W : Bool × ℕ → K := fun p => .word p.1 p.2
  let S : Bool × ℕ × ℕ → K := fun p => .state p.1 p.2.1 p.2.2
  have wi : Function.Injective W := by rintro ⟨a,b⟩ ⟨c,d⟩ h; simpa [W] using h
  have si : Function.Injective S := by rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h; simpa [S,and_assoc] using h
  have dis : Disjoint (((univ : Finset Bool) ×ˢ range 27).image W)
      ((univ ×ˢ (range 27 ×ˢ range 14)).image S) := by
    apply disjoint_left.mpr
    rintro _ hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,h⟩ := mem_image.mp hy
    change K.state j.1 j.2.1 j.2.2 = K.word i.1 i.2 at h
    cases h
  rw [keys,sum_union dis,sum_image (fun i _ j _ (h : W i=W j) => wi h),
    sum_image (fun i _ j _ (h : S i=S j) => si h),
    sum_product,sum_product]
  congr 1
  apply sum_congr rfl
  intro e _
  rw [sum_product]

end JaegerRankCone

namespace JaegerRankCone
open Finset

def ok : R → Bool
  | .mass t | .moment _ t => decide (t ≤ 26)
  | .flow t k => decide (t < 26 ∧ k ≤ 13)
  | .dualActive t k => decide (0 < t ∧ t ≤ 26 ∧ 0 < k ∧ k ≤ 13)
  | .graphActive t k | .out t k => decide (t ≤ 26 ∧ k ≤ 13)
  | .cap _ => false

def sem (x : K → ℕ) : R → ℤ
  | .mass t => ∑ k ∈ range 14, (x (.state false t k) : ℤ)
  | .moment d t =>
    (∑ k ∈ range 14, ((5^(if d then k else 13+k-t) : ℕ) : ℤ)*(x (.state false t k) : ℤ)) -
      ∑ w ∈ range 27, (JaegerMoment.extensions 26 (if d then t else 26-t) w : ℤ)*(x (.word d w) : ℤ)
  | .flow t k =>
    (t+1 : ℤ)*(x (.state false (t+1) k) : ℤ)-((26-t : ℕ) : ℤ)*(x (.state false t k) : ℤ)+
    (x (.state true t k) : ℤ)-(if 0 < k then (x (.state true t (k-1)) : ℤ) else 0)
  | .dualActive t k => (x (.state true (t-1) (k-1)) : ℤ)-(need true k : ℤ)*(x (.state false t k) : ℤ)
  | .graphActive t k =>
    (((26-t : ℕ) : ℤ)-(need false (13+k-t) : ℤ))*(x (.state false t k) : ℤ)-(x (.state true t k) : ℤ)
  | .out t k => ((26-t : ℕ) : ℤ)*(x (.state false t k) : ℤ)-(x (.state true t k) : ℤ)
  | .cap i => -(x i : ℤ)

theorem key_state (b : Bool) {t k : ℕ} (ht : t ≤ 26) (hk : k ≤ 13) : K.state b t k ∈ keys := by
  apply mem_union_right
  exact mem_image.mpr ⟨(b,t,k),mem_product.mpr ⟨mem_univ _,mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le ht),mem_range.mpr (Nat.lt_succ_of_le hk)⟩⟩,rfl⟩

private theorem ind_sum (x : K → ℕ) (j : K) (hj : j ∈ keys) :
    (∑ i ∈ keys, ind j i*(x i : ℤ))=x j := by
  classical
  simp [ind,ite_mul,hj]

theorem eval_sem (x : K → ℕ) (r : R) (hr : ok r=true) : val x (co r)=sem x r := by
  classical
  cases r with
  | cap i => contradiction
  | mass t =>
    have ht : t∈range 27 := mem_range.mpr (Nat.lt_succ_of_le (of_decide_eq_true hr))
    rw [val,key_sum]
    simp [co,sem,Fintype.sum_bool,ite_mul,ht,Finset.sum_ite_eq]
  | moment d t =>
    have ht : t∈range 27 := mem_range.mpr (Nat.lt_succ_of_le (of_decide_eq_true hr))
    rw [val,key_sum]
    cases d <;> simp [co,sem,Fintype.sum_bool,JaegerMoment.extensions,ite_mul,ht,
      Finset.sum_ite_eq,Finset.sum_neg_distrib,sub_eq_add_neg,add_comm] <;>
      rw [← Finset.sum_neg_distrib] <;> apply sum_congr rfl <;>
      intro w _ <;> split_ifs <;> simp
  | flow t k =>
    obtain ⟨ht,hk⟩ : t < 26 ∧ k ≤ 13 := of_decide_eq_true hr
    rw [val]
    by_cases pos : 0 < k <;>
      simp only [co,sem,pos,if_true,if_false,sub_mul,add_mul,mul_assoc,Finset.sum_add_distrib,
        Finset.sum_sub_distrib,← Finset.mul_sum,zero_mul,Finset.sum_const_zero,sub_zero] <;>
      simp only [ind_sum x _ (key_state false (show t+1 ≤ 26 by omega) hk),
        ind_sum x _ (key_state false (Nat.le_of_lt ht) hk),ind_sum x _ (key_state true (Nat.le_of_lt ht) hk),
        ind_sum x _ (key_state true (Nat.le_of_lt ht) (show k-1 ≤ 13 by omega))]
  | dualActive t k =>
    obtain ⟨p,ht,q,hk⟩ : 0 < t ∧ t ≤ 26 ∧ 0 < k ∧ k ≤ 13 := of_decide_eq_true hr
    simp only [val,co,sem,if_pos (And.intro p q),sub_mul,mul_assoc,Finset.sum_sub_distrib,
      ← Finset.mul_sum,ind_sum x _ (key_state false ht hk),
      ind_sum x _ (key_state true (show t-1 ≤ 26 by omega) (show k-1 ≤ 13 by omega))]
  | graphActive t k =>
    obtain ⟨ht,hk⟩ : t ≤ 26 ∧ k ≤ 13 := of_decide_eq_true hr
    simp only [val,co,sem,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,
      ind_sum _ _ (key_state _ ht hk)]
  | out t k =>
    obtain ⟨ht,hk⟩ : t ≤ 26 ∧ k ≤ 13 := of_decide_eq_true hr
    simp only [val,co,sem,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,
      ind_sum _ _ (key_state _ ht hk)]

end JaegerRankCone

namespace JaegerRankModel
open JaegerMatrix JaegerRankCone JaegerGraphRanks JaegerShortening JaegerFlow JaegerLayers
open JaegerRankMoment JaegerSubcode Module Finset
abbrev M := Mat 13
noncomputable abbrev dimD (A : M) := rank (dual A)
noncomputable abbrev dimC (A : M) := rank (primal A)
abbrev Bounds (A : M) := (∀ s, need false (dimC A s) ≤ s.card) ∧ (∀ s, need true (dimD A s) ≤ s.card)
noncomputable def data (A : M) : K → ℕ
  | .word false w => words (primal A) w
  | .word true w => words (dual A) w
  | .state false t k => states (dimD A) t k
  | .state true t k => edges (dimD A) t k

theorem sizeN : Fintype.card (N 13)=26 := by simp [N]
theorem rd_le (A : M) (s : Finset (N 13)) : dimD A s ≤ 13 := by
  change finrank F (space (dual A) s) ≤ 13
  simpa only [finrank_fintype_fun_eq_card,Fintype.card_fin] using (space (dual A) s).finrank_le
theorem grow (A : M) (s : Finset (N 13)) (i : N 13) (hi : i∉s) :
    dimD A (insert i s)=dimD A s ∨ dimD A (insert i s)=dimD A s+1 := by
  have h := erase_rank (dual A) (insert i s) i
  rw [erase_insert hi] at h
  unfold dimD
  split_ifs at h <;> omega

theorem edge_cap (A : M) (t k : ℕ) :
    edges (dimD A) t k ≤ (26-t)*states (dimD A) t k := by
  have b := active_out (dimD A) (dimC A) (fun s => active (coords (primal A) s))
    (active_subset _) (erase_rank _) 13 (complementary A) (fun _ => 0) (fun _ => Nat.zero_le _) t k
  simpa only [zero_mul,zero_add,sizeN] using b

private theorem legal_set (A : M) (b : Bounds A) (s : Finset (N 13)) :
    legal s.card (dimD A s)=true := by
  have size := card_le_univ s
  rw [sizeN] at size
  have comp := complementary A s
  change dimC A sᶜ + s.card = 13 + dimD A s at comp
  have primalB := b.1 sᶜ
  rw [card_compl,sizeN] at primalB
  have dualB := b.2 s
  have bound : dimD A s ≤ s.card := by
    generalize he : dimD A s=k at *
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => simp [need] at dualB; omega
      | succ k => simp [need] at dualB; omega
  have rankEq : 13+dimD A s-s.card=dimC A sᶜ := by omega
  exact decide_eq_true ⟨size,rd_le A s,bound,by omega,dualB,by rwa [rankEq]⟩

theorem bounded (A : M) (b : Bounds A) (i : K) : data A i ≤ cap i := by
  classical
  cases i with
  | word d w =>
    have upper (c : N 13 → Module.Dual F (Fin 13 → F)) : words c w ≤ 5^13 := by
      apply le_trans (card_le_univ _)
      simp [Fintype.card_fun,ZMod.card,JaegerMatrix.F]
    cases d <;> exact upper _
  | state e t k =>
    have num : states (dimD A) t k ≤ (26 : ℕ).choose t := by
      have h := card_le_card (filter_subset (fun s => dimD A s=k) (layer t))
      simpa only [states,layer,card_powersetCard,card_univ,sizeN] using h
    by_cases good : legal t k=true
    · cases e with
      | false => simpa [data,cap,good] using num
      | true => simpa [data,cap,good] using (edge_cap A t k).trans (Nat.mul_le_mul_left (26-t) num)
    · have zero : states (dimD A) t k=0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro s hs
        obtain ⟨hs,hr⟩ := mem_filter.mp hs
        apply good
        simpa only [in_layer.mp hs,hr] using legal_set A b s
      have ez := edge_cap A t k
      rw [zero,mul_zero] at ez
      cases e <;> simp [cap,good,data,zero,Nat.eq_zero_of_le_zero ez]

theorem layer_moment (A : M) (d : Bool) (t : ℕ) (ht : t ≤ 26) :
    (∑ k ∈ range 14, 5^(if d then k else 13+k-t)*states (dimD A) t k) =
      ∑ w ∈ range 27, JaegerMoment.extensions 26 (if d then t else 26-t) w*data A (.word d w) := by
  have regroup := by_rank (dimD A) t 13 (rd_le A) (fun k => 5^(if d then k else 13+k-t))
  conv_lhs => arg 2; ext k; rw [mul_comm]
  rw [regroup]
  cases d with
  | true => simpa only [if_true,sizeN,data,mul_comm] using moment (dual A) t
  | false =>
    have e : ∀ s ∈ layer t, 13+dimD A s-t = dimC A sᶜ := by
      intro s hs
      have h := complementary A s
      change dimC A sᶜ + s.card = 13 + dimD A s at h
      have st := in_layer.mp hs
      omega
    simp only [Bool.false_eq_true,if_false,data]
    calc
      _ = ∑ s ∈ layer t, 5^(dimC A sᶜ) := sum_congr rfl (fun s hs => by rw [e s hs])
      _ = ∑ s ∈ layer (26-t), 5^(dimC A s) := by
        have h := complement_sum (fun s => 5^(dimC A s)) t (by rwa [sizeN])
        simpa only [sizeN] using h
      _ = _ := by simpa only [sizeN,mul_comm] using moment (primal A) (26-t)

end JaegerRankModel

namespace JaegerRankCone
open Finset

def certificate : Cert := [
  (4499837575191974639892578, .mass 0),
  (638204659013975501060485840, .moment true 0),
  (-1000000000000000000, .moment false 0),
  (-22230716477339707888089694, .flow 0 0),
  (-22230716477339707888089694, .flow 0 1),
  (-167486997427981339968167819, .moment true 1),
  (1000000000000000000, .moment false 1),
  (2176916443787158085749700, .flow 1 0),
  (2176916443787158085749700, .flow 1 1),
  (40609459524968514075646034, .moment true 2),
  (-1000000000000000000, .moment false 2),
  (-161034691144048739702274, .flow 2 0),
  (-161034691144048739702274, .flow 2 1),
  (-9127385163841155125544621, .moment true 3),
  (1000000000000000000, .moment false 3),
  (6745033162030376319503, .flow 3 0),
  (6745033162030376319503, .flow 3 1),
  (1926144867351880791195260, .moment true 4),
  (-1000000000000001176, .moment false 4),
  (-390625000000002366063369, .moment true 5),
  (1000000000000006057, .moment false 5),
  (78125000000001338780954, .moment true 6),
  (-1000000000000017136, .moment false 6),
  (2899587, .mass 7),
  (-15625000000000619815816, .moment true 7),
  (1000000000000039549, .moment false 7),
  (3125000000000280040326, .moment true 8),
  (-1000000000000089613, .moment false 8),
  (-625000000000117766958, .moment true 9),
  (1000000000000188427, .moment false 9),
  (-533128656087623073, .mass 10),
  (125086564142175002612, .moment true 10),
  (-999839507287659776, .moment false 10),
  (-26656432804384520, .flow 10 0),
  (133282164021928211, .flow 10 2),
  (799692984131569266, .flow 10 3),
  (4131747084679774540, .flow 10 4),
  (20792017587420800912, .flow 10 5),
  (20792017587420800912, .flow 10 6),
  (-118594304952514615, .mass 11),
  (-24905489210234838523, .moment true 11),
  (998234580161188579, .moment false 11),
  (-24095984800393227, .flow 11 0),
  (111594446400473211, .flow 11 2),
  (642910245598471577, .flow 11 3),
  (3121779689559278112, .flow 11 4),
  (14627579149217072124, .flow 11 5),
  (67713837646773823850, .flow 11 6),
  (67713837646773823850, .flow 11 7),
  (-445970500234810679, .mass 12),
  (4932393223301145880, .moment true 12),
  (-989407480965475087, .moment false 12),
  (-28711614351464778, .flow 12 0),
  (-18150200456297394, .flow 12 2),
  (231293794672441791, .flow 12 3),
  (581785341633411335, .flow 12 4),
  (1100763420329108909, .flow 12 5),
  (-46007039955439364, .flow 12 6),
  (-46007039955439364, .flow 12 7),
  (376806327051500484, .mass 13),
  (-958731540937594270, .moment true 13),
  (955176200455136002, .moment false 13),
  (-5493300525044763, .flow 13 2),
  (145453308528521639, .flow 13 3),
  (-170292316276386254, .flow 13 4),
  (-856954881906981624, .flow 13 5),
  (-4290267710059931422, .flow 13 6),
  (-4290267710059931422, .flow 13 7),
  (-19226551837656478, .mass 14),
  (174730594855912337, .moment true 14),
  (-854426422441905164, .moment false 14),
  (-68, .flow 14 4),
  (-9129, .flow 14 5),
  (-25245503695947423, .moment true 15),
  (631137592398685570, .moment false 15),
  (2295045790540675, .moment true 16),
  (-286880723817584350, .moment false 16),
  (-328979196924450385, .mass 20),
  (-2382749323175312078, .moment false 20),
  (-451954753349960410, .flow 20 7),
  (-451954753349960410, .flow 20 8),
  (46246998239107210247, .moment false 21),
  (7351189683751608326, .flow 21 8),
  (7351189683751608326, .flow 21 9),
  (-380533891994068056445, .moment false 22),
  (-54701929737883168319, .flow 22 9),
  (-54701929737883168319, .flow 22 10),
  (2118430465789849941547, .moment false 23),
  (286762027272845690067, .flow 23 10),
  (286762027272845690067, .flow 23 11),
  (-9304524096878950412457, .moment false 24),
  (-1211117721165326925424, .flow 24 11),
  (-1211117721165326925424, .flow 24 12),
  (34669521960365371062205, .moment false 25),
  (4391578931232197926595, .flow 25 12),
  (4391578931232197926595, .flow 25 13),
  (-114181052212037146091461, .moment false 26),
  (26656432804384520, .dualActive 11 1),
  (133282164021928211, .dualActive 11 2),
  (666410820109641055, .dualActive 11 3),
  (3332054100548205274, .dualActive 11 4),
  (16660270502741026371, .dualActive 11 5),
  (49686271206430695, .graphActive 12 0),
  (24095984800393227, .dualActive 12 1),
  (127934266373585151, .graphActive 12 1),
  (111594446400473211, .dualActive 12 2),
  (531315799197998366, .dualActive 12 3),
  (683403254106100063, .graphActive 12 3),
  (2478869443960806535, .dualActive 12 4),
  (1296023728963500526, .graphActive 12 4),
  (11505799459657794526, .dualActive 12 5),
  (1146770460284548273, .graphActive 12 5),
  (53086258497556751726, .dualActive 12 6),
  (78397885557895473, .dualActive 13 1),
  (5493300525044763, .graphActive 13 1),
  (109784065917287757, .dualActive 13 2),
  (161276336384315914, .graphActive 13 2),
  (249443995128739212, .dualActive 13 3),
  (315745624804907892, .graphActive 13 3),
  (1033894801067069579, .dualActive 13 4),
  (686662565630595426, .graphActive 13 4),
  (1815001807659198100, .dualActive 13 5),
  (3433312828152949797, .graphActive 13 5),
  (312222945437882344, .dualActive 14 3),
  (68, .graphActive 14 3)]
def scale : ℤ := 1000000000000000000
def cost (i : K) : ℤ := scale * ind (.word false 26) i
def loss (i : K) : ℤ := max 0 (combo certificate i-cost i)
def charge (i : K) : ℤ := if cap i=0 then 0 else loss i*(cap i : ℤ)
def blockCost (t : ℕ) : ℤ := ∑ k ∈ range 14, (charge (.state false t k)+charge (.state true t k))
def wordCost : ℤ := ∑ w ∈ range 27, (charge (.word false w)+charge (.word true w))
set_option maxRecDepth 30000 in
theorem words_checked : wordCost = 358779530642089843750 := by decide +kernel
set_option maxRecDepth 30000 in
theorem block_checked0 : blockCost 0 = 0 := by decide +kernel
set_option maxRecDepth 30000 in
theorem block_checked1 : blockCost 1 = 0 := by decide +kernel
set_option maxRecDepth 30000 in
theorem block_checked2 : blockCost 2 = 3250 := by decide +kernel
set_option maxRecDepth 30000 in
theorem block_checked3 : blockCost 3 = 0 := by decide +kernel
set_option maxRecDepth 30000 in
theorem block_checked4 : blockCost 4 = 0 := by decide +kernel
set_option maxRecDepth 30000 in
theorem block_checked5 : blockCost 5 = 0 := by decide +kernel
set_option maxRecDepth 30000 in
theorem block_checked6 : blockCost 6 = 42759236520 := by decide +kernel
set_option maxRecDepth 30000 in
theorem block_checked7 : blockCost 7 = 682070188800 := by decide +kernel
set_option maxRecDepth 30000 in
theorem block_checked8 : blockCost 8 = 0 := by decide +kernel
set_option maxRecDepth 30000 in
theorem block_checked9 : blockCost 9 = 0 := by decide +kernel
set_option maxRecDepth 30000 in
theorem block_checked10 : blockCost 10 = 477238142810 := by decide +kernel
set_option maxRecDepth 30000 in
theorem block_checked11 : blockCost 11 = 44538337828400 := by decide +kernel
set_option maxRecDepth 30000 in
theorem block_checked12 : blockCost 12 = 17144976790500 := by decide +kernel
set_option maxRecDepth 30000 in
theorem block_checked13 : blockCost 13 = 271133241400 := by decide +kernel
set_option maxRecDepth 30000 in
theorem block_checked14 : blockCost 14 = 1425341312200 := by decide +kernel
set_option maxRecDepth 30000 in
theorem block_checked15 : blockCost 15 = 0 := by decide +kernel
set_option maxRecDepth 30000 in
theorem block_checked16 : blockCost 16 = 20715766500 := by decide +kernel
set_option maxRecDepth 30000 in
theorem block_checked17 : blockCost 17 = 0 := by decide +kernel
set_option maxRecDepth 30000 in
theorem block_checked18 : blockCost 18 = 0 := by decide +kernel
set_option maxRecDepth 30000 in
theorem block_checked19 : blockCost 19 = 0 := by decide +kernel
set_option maxRecDepth 30000 in
theorem block_checked20 : blockCost 20 = 0 := by decide +kernel
set_option maxRecDepth 30000 in
theorem block_checked21 : blockCost 21 = 460460 := by decide +kernel
set_option maxRecDepth 30000 in
theorem block_checked22 : blockCost 22 = 44850 := by decide +kernel
set_option maxRecDepth 30000 in
theorem block_checked23 : blockCost 23 = 23400 := by decide +kernel
set_option maxRecDepth 30000 in
theorem block_checked24 : blockCost 24 = 0 := by decide +kernel
set_option maxRecDepth 30000 in
theorem block_checked25 : blockCost 25 = 260 := by decide +kernel
set_option maxRecDepth 30000 in
theorem block_checked26 : blockCost 26 = 9 := by decide +kernel
theorem agg0 : (∑ t ∈ range 0, blockCost t) = 0 := by simp
theorem agg1 : (∑ t ∈ range 1, blockCost t) = 0 := by
  rw [show 1=0+1 by rfl,sum_range_succ,agg0,block_checked0] <;> decide +kernel
theorem agg2 : (∑ t ∈ range 2, blockCost t) = 0 := by
  rw [show 2=1+1 by rfl,sum_range_succ,agg1,block_checked1] <;> decide +kernel
theorem agg3 : (∑ t ∈ range 3, blockCost t) = 3250 := by
  rw [show 3=2+1 by rfl,sum_range_succ,agg2,block_checked2] <;> decide +kernel
theorem agg4 : (∑ t ∈ range 4, blockCost t) = 3250 := by
  rw [show 4=3+1 by rfl,sum_range_succ,agg3,block_checked3] <;> decide +kernel
theorem agg5 : (∑ t ∈ range 5, blockCost t) = 3250 := by
  rw [show 5=4+1 by rfl,sum_range_succ,agg4,block_checked4] <;> decide +kernel
theorem agg6 : (∑ t ∈ range 6, blockCost t) = 3250 := by
  rw [show 6=5+1 by rfl,sum_range_succ,agg5,block_checked5] <;> decide +kernel
theorem agg7 : (∑ t ∈ range 7, blockCost t) = 42759239770 := by
  rw [show 7=6+1 by rfl,sum_range_succ,agg6,block_checked6] <;> decide +kernel
theorem agg8 : (∑ t ∈ range 8, blockCost t) = 724829428570 := by
  rw [show 8=7+1 by rfl,sum_range_succ,agg7,block_checked7] <;> decide +kernel
theorem agg9 : (∑ t ∈ range 9, blockCost t) = 724829428570 := by
  rw [show 9=8+1 by rfl,sum_range_succ,agg8,block_checked8] <;> decide +kernel
theorem agg10 : (∑ t ∈ range 10, blockCost t) = 724829428570 := by
  rw [show 10=9+1 by rfl,sum_range_succ,agg9,block_checked9] <;> decide +kernel
theorem agg11 : (∑ t ∈ range 11, blockCost t) = 1202067571380 := by
  rw [show 11=10+1 by rfl,sum_range_succ,agg10,block_checked10] <;> decide +kernel
theorem agg12 : (∑ t ∈ range 12, blockCost t) = 45740405399780 := by
  rw [show 12=11+1 by rfl,sum_range_succ,agg11,block_checked11] <;> decide +kernel
theorem agg13 : (∑ t ∈ range 13, blockCost t) = 62885382190280 := by
  rw [show 13=12+1 by rfl,sum_range_succ,agg12,block_checked12] <;> decide +kernel
theorem agg14 : (∑ t ∈ range 14, blockCost t) = 63156515431680 := by
  rw [show 14=13+1 by rfl,sum_range_succ,agg13,block_checked13] <;> decide +kernel
theorem agg15 : (∑ t ∈ range 15, blockCost t) = 64581856743880 := by
  rw [show 15=14+1 by rfl,sum_range_succ,agg14,block_checked14] <;> decide +kernel
theorem agg16 : (∑ t ∈ range 16, blockCost t) = 64581856743880 := by
  rw [show 16=15+1 by rfl,sum_range_succ,agg15,block_checked15] <;> decide +kernel
theorem agg17 : (∑ t ∈ range 17, blockCost t) = 64602572510380 := by
  rw [show 17=16+1 by rfl,sum_range_succ,agg16,block_checked16] <;> decide +kernel
theorem agg18 : (∑ t ∈ range 18, blockCost t) = 64602572510380 := by
  rw [show 18=17+1 by rfl,sum_range_succ,agg17,block_checked17] <;> decide +kernel
theorem agg19 : (∑ t ∈ range 19, blockCost t) = 64602572510380 := by
  rw [show 19=18+1 by rfl,sum_range_succ,agg18,block_checked18] <;> decide +kernel
theorem agg20 : (∑ t ∈ range 20, blockCost t) = 64602572510380 := by
  rw [show 20=19+1 by rfl,sum_range_succ,agg19,block_checked19] <;> decide +kernel
theorem agg21 : (∑ t ∈ range 21, blockCost t) = 64602572510380 := by
  rw [show 21=20+1 by rfl,sum_range_succ,agg20,block_checked20] <;> decide +kernel
theorem agg22 : (∑ t ∈ range 22, blockCost t) = 64602572970840 := by
  rw [show 22=21+1 by rfl,sum_range_succ,agg21,block_checked21] <;> decide +kernel
theorem agg23 : (∑ t ∈ range 23, blockCost t) = 64602573015690 := by
  rw [show 23=22+1 by rfl,sum_range_succ,agg22,block_checked22] <;> decide +kernel
theorem agg24 : (∑ t ∈ range 24, blockCost t) = 64602573039090 := by
  rw [show 24=23+1 by rfl,sum_range_succ,agg23,block_checked23] <;> decide +kernel
theorem agg25 : (∑ t ∈ range 25, blockCost t) = 64602573039090 := by
  rw [show 25=24+1 by rfl,sum_range_succ,agg24,block_checked24] <;> decide +kernel
theorem agg26 : (∑ t ∈ range 26, blockCost t) = 64602573039350 := by
  rw [show 26=25+1 by rfl,sum_range_succ,agg25,block_checked25] <;> decide +kernel
theorem agg27 : (∑ t ∈ range 27, blockCost t) = 64602573039359 := by
  rw [show 27=26+1 by rfl,sum_range_succ,agg26,block_checked26] <;> decide +kernel
set_option maxRecDepth 10000 in
theorem charge_sum : (∑ i ∈ keys, loss i*(cap i : ℤ)) = wordCost + ∑ t ∈ range 27, blockCost t := by
  have eqn (i : K) : loss i*(cap i : ℤ) = charge i := by by_cases h : cap i=0 <;> simp [charge,h]
  simp_rw [eqn]
  rw [key_sum]
  simp only [Fintype.sum_bool,wordCost,blockCost,sum_add_distrib]
  abel
set_option maxRecDepth 10000 in
theorem checked : (∑ i ∈ keys, loss i*(cap i : ℤ)) < total certificate ∧
    certificate.all (fun z => !inequality z.2 || decide (0 ≤ z.1)) = true := by
  rw [charge_sum,words_checked,agg27]
  decide +kernel

theorem weight_full (x : K → ℕ) (rows : ∀ z ∈ certificate, Valid x z.2)
    (bounded : ∀ i ∈ keys, x i ≤ cap i) : 0 < x (.word false 26) := by
  by_contra! no
  obtain ⟨lt,b⟩ := checked
  have s := combine x certificate rows (by
    intro z hz hi
    have ok := List.all_eq_true.mp b z hz
    simpa [hi] using ok)
  have ub := sum_le_sum (s:=keys) (fun i hi => show combo certificate i * (x i : ℤ) ≤ loss i*(cap i : ℤ) by
    have zero : cost i*(x i : ℤ)=0 := by
      by_cases he : K.word false 26=i
      · subst i; simp [show x (.word false 26)=0 by omega]
      · simp [cost,ind,he]
    have m := mul_le_mul_of_nonneg_right (le_max_right 0 (combo certificate i-cost i)) (Int.natCast_nonneg (x i))
    have h := mul_le_mul_of_nonneg_left (show (x i : ℤ) ≤ cap i by exact_mod_cast bounded i hi)
      (le_max_left 0 (combo certificate i-cost i))
    change _ ≤ loss i*(x i : ℤ) at m
    change loss i*(x i : ℤ) ≤ _ at h
    rw [sub_mul,zero,sub_zero] at m
    exact m.trans h)
  exact (not_lt_of_ge (s.trans ub)) lt

end JaegerRankCone

namespace JaegerPairs
open Finset JaegerMoment Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev UnitVal (F : Type*) [Zero F] := {c : F // c ≠ 0}
def pairWord {n} (p : Pair n) (c : UnitVal F × UnitVal F) : Fin n → F :=
  Pi.single p.val.1 c.1.val + Pi.single p.val.2 c.2.val

private theorem pair_support {n} (p : Pair n) (c : UnitVal F × UnitVal F) :
    supportPositions (pairWord p c) = {p.val.1,p.val.2} := by
  classical
  ext k
  have h := p.property.ne
  by_cases hi : k = p.val.1
  · subst k
    simp [supportPositions,pairWord,Pi.single_apply,h,h.symm,c.1.property]
  by_cases hj : k = p.val.2
  · subst k
    simp [supportPositions,pairWord,Pi.single_apply,h,h.symm,c.2.property]
  · simp [supportPositions,pairWord,Pi.single_apply,hi,hj,Ne.symm hi,Ne.symm hj]

private theorem word_inj {n} :
    Function.Injective (fun z : Pair n × (UnitVal F × UnitVal F) => pairWord z.1 z.2) := by
  rintro ⟨⟨⟨i,j⟩,hij⟩,⟨a,b⟩⟩ ⟨⟨⟨k,l⟩,hkl⟩,⟨c,d⟩⟩ eqn
  have supp := congrArg supportPositions eqn
  simp only [pair_support] at supp
  change ({i,j} : Finset (Fin n)) = {k,l} at supp
  have hi : i = k ∨ i = l := by
    have : i ∈ ({k,l} : Finset (Fin n)) := supp ▸ mem_insert_self i _
    simpa using this
  have hj : j = k ∨ j = l := by
    have : j ∈ ({k,l} : Finset (Fin n)) := supp ▸ (show j ∈ ({i,j} : Finset (Fin n)) by simp)
    simpa using this
  obtain ⟨rfl,rfl⟩ : i=k ∧ j=l := by grind
  have ha := congrFun eqn i
  have hb := congrFun eqn j
  simp [pairWord,Pi.single_apply,hij.ne,hij.ne.symm] at ha hb
  exact Prod.ext rfl (Prod.ext (Subtype.ext ha) (Subtype.ext hb))

private theorem word_sur {n} (x : Fin n → F) (hs : (supportPositions x).card = 2) :
    ∃ p c, pairWord p c = x := by
  classical
  obtain ⟨i,j,hij,hpos⟩ := card_eq_two.mp hs
  have ordered (i j : Fin n) (lt : i < j) (eqn : supportPositions x = {i,j}) :
      ∃ p c, pairWord p c = x := by
    have hi : x i ≠ 0 := (mem_filter.mp (show i ∈ supportPositions x by simp [eqn])).2
    have hj : x j ≠ 0 := (mem_filter.mp (show j ∈ supportPositions x by simp [eqn])).2
    refine ⟨⟨(i,j),lt⟩,(⟨x i,hi⟩,⟨x j,hj⟩),?_⟩
    funext k
    by_cases ki : k=i
    · subst k; simp [pairWord,Pi.single_apply,lt.ne,lt.ne.symm]
    by_cases kj : k=j
    · subst k; simp [pairWord,Pi.single_apply,lt.ne,lt.ne.symm]
    have hz : x k = 0 := by
      by_contra nz
      have mem : k ∈ supportPositions x := mem_filter.mpr ⟨mem_univ _,nz⟩
      simpa [eqn,ki,kj] using mem
    simp [pairWord,Pi.single_apply,ki,kj,Ne.symm ki,Ne.symm kj,hz]
  rcases lt_or_gt_of_ne hij with h|h
  · exact ordered i j h hpos
  · exact ordered j i h (by rw [hpos,pair_comm])

def ratioCount {n} (M : Matrix (Fin n) (Fin n) F) (p : Pair n) (j : ℕ) :=
  (univ.filter (fun c : UnitVal F =>
    (supportPositions (M.col p.val.1 + c.val • M.col p.val.2)).card = j)).card

/-- Count all weight-two inputs by their ordered support pair and normalized ratio. -/
theorem weight_two {n} (M : Matrix (Fin n) (Fin n) F) (j : ℕ) :
    weightTable (graphWord M) (2,j) =
      (Fintype.card F - 1) * ∑ p : Pair n, ratioCount M p j := by
  classical
  let Fiber (p : Pair n) := {c : UnitVal F × UnitVal F //
    (supportPositions (M.mulVec (pairWord p c))).card = j}
  let T := {x : Fin n → F // blockWeights (graphWord M x) = (2,j)}
  let f (z : Σ p, Fiber p) : T := ⟨pairWord z.1 z.2.val,by
    change ((supportPositions (pairWord z.1 z.2.val)).card,
      (supportPositions (M.mulVec (pairWord z.1 z.2.val))).card) = (2,j)
    rw [pair_support,Finset.card_pair z.1.property.ne,z.2.property]⟩
  have inj : Function.Injective f := by
    rintro ⟨p,c⟩ ⟨q,d⟩ h
    have hh : (p,c.val) = (q,d.val) := word_inj (congrArg Subtype.val h)
    obtain rfl := congrArg Prod.fst hh
    obtain rfl : c = d := Subtype.ext (congrArg Prod.snd hh)
    rfl
  have sur : Function.Surjective f := by
    rintro ⟨x,hx⟩
    change ((supportPositions x).card,(supportPositions (M.mulVec x)).card) = (2,j) at hx
    obtain ⟨hs,hj⟩ := Prod.mk.inj hx
    obtain ⟨p,c,rfl⟩ := word_sur x hs
    exact ⟨⟨p,⟨c,hj⟩⟩,rfl⟩
  have count := Fintype.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)
  change Fintype.card (Σ p, Fiber p) = Fintype.card T at count
  unfold weightTable
  rw [← Fintype.card_subtype]
  change Fintype.card T = _
  rw [← count,Fintype.card_sigma,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [Fintype.card_subtype]
  exact column_pair_ratio_count M _ _ j

end JaegerPairs

namespace JaegerMatrix
open JaegerMoment Matrix Finset

theorem transpose_cell {n} (A : Mat n) (i j : ℕ) : W A.transpose (i,j) = V A (j,i) := by
  classical
  unfold W V weightTable
  congr 1
  ext x
  simp only [mem_filter,mem_univ,true_and]
  change ((supportPositions x).card,(supportPositions (A.transpose.mulVec x)).card) = (i,j) ↔
    ((supportPositions (-(A.vecMul x))).card,(supportPositions x).card) = (j,i)
  have same : supportPositions (-(A.vecMul x)) = supportPositions (A.vecMul x) := by
    ext k; simp [supportPositions]
  rw [Matrix.mulVec_transpose,same]
  simp [and_comm]

theorem inverse_cell {n} (A B : Mat n) (ab : A*B=1) (ba : B*A=1) (i j : ℕ) :
    W B (i,j) = W A (j,i) := by
  classical
  let e : (Fin n → F) ≃ (Fin n → F) :=
    ⟨B.mulVec,A.mulVec,fun v => by rw [Matrix.mulVec_mulVec,ab,Matrix.one_mulVec],
      fun v => by rw [Matrix.mulVec_mulVec,ba,Matrix.one_mulVec]⟩
  unfold W weightTable
  rw [← Fintype.card_subtype,← Fintype.card_subtype]
  apply Fintype.card_congr (e.subtypeEquiv ?_)
  intro x
  change ((supportPositions x).card,(supportPositions (B.mulVec x)).card) = (i,j) ↔
    ((supportPositions (B.mulVec x)).card,(supportPositions (A.mulVec (B.mulVec x))).card) = (j,i)
  rw [Matrix.mulVec_mulVec,ab,Matrix.one_mulVec]
  simp [and_comm]

inductive Ori where
  | direct | inverse | trans | invTrans
  deriving DecidableEq, Repr

noncomputable def matrixOf {n} (A : Mat n) : Ori → Mat n
  | .direct => A
  | .inverse => A⁻¹
  | .trans => A.transpose
  | .invTrans => (A⁻¹).transpose

def cellOf (W V : JaegerCounting.Table) : Ori → ℕ → ℕ → ℕ
  | .direct,i,j => W (i,j)
  | .inverse,i,j => W (j,i)
  | .trans,i,j => V (j,i)
  | .invTrans,i,j => V (i,j)

def Ori.transpose : Ori → Ori
  | .direct => .trans
  | .inverse => .invTrans
  | .trans => .direct
  | .invTrans => .inverse

theorem oriented_cell {n} (A : Mat n) (ha : IsUnit A.det) (o : Ori) (i j : ℕ) :
    W (matrixOf A o) (i,j) = cellOf (W A) (V A) o i j := by
  have ab := Matrix.mul_nonsing_inv A ha
  have ba := Matrix.nonsing_inv_mul A ha
  cases o with
  | direct => rfl
  | inverse => exact inverse_cell A A⁻¹ ab ba i j
  | trans => exact transpose_cell A i j
  | invTrans =>
    have g : A.transpose * (A⁻¹).transpose = 1 := by rw [← transpose_mul,ba,transpose_one]
    have h : (A⁻¹).transpose * A.transpose = 1 := by rw [← transpose_mul,ab,transpose_one]
    exact (inverse_cell A.transpose (A⁻¹).transpose g h i j).trans (transpose_cell A j i)

theorem oriented_transpose {n} (A : Mat n) (o : Ori) : (matrixOf A o).transpose = matrixOf A o.transpose := by
  cases o <;> simp [matrixOf,Ori.transpose]

theorem column_multiple {n} (A : Mat n) (ha : IsUnit A.det) (o : Ori) (k : ℕ) :
    4 ∣ cellOf (W A) (V A) o 1 k := by
  rw [← oriented_cell A ha,show W (matrixOf A o) (1,k) = _ from weight_one_columns (matrixOf A o) k]
  simp [ZMod.card]

end JaegerMatrix

namespace JaegerMatrix
open JaegerCounting JaegerMoment Finset Matrix

private theorem empty_cell {I T : Type*} [Fintype I] [Fintype T]
    (f : T → I ⊕ I → F) (p : ℕ × ℕ) (h : ∀ x, blockWeights (f x) ≠ p) :
    weightTable f p = 0 := by
  classical
  simp [weightTable,h]

private theorem support_zero {I : Type*} [Fintype I] (v : I → F) :
    (supportPositions v).card = 0 ↔ v = 0 := by
  classical
  constructor
  · intro h
    have he := card_eq_zero.mp h
    funext i
    by_contra hi
    have hm : i ∈ supportPositions v := mem_filter.mpr ⟨mem_univ _,hi⟩
    simpa [he] using hm
  · rintro rfl
    simp [supportPositions]

private theorem axes_of_iff {I T : Type*} [Fintype I] [Fintype T] (f g : T → I → F)
    (h : ∀ x, f x = 0 ↔ g x = 0) (i j : ℕ) (mismatch : ¬ (i=0 ↔ j=0)) :
    weightTable (fun x => Sum.elim (f x) (g x)) (i,j) = 0 := by
  apply empty_cell
  intro x eqn
  apply mismatch
  change ((supportPositions (f x)).card,(supportPositions (g x)).card) = (i,j) at eqn
  rw [← (Prod.mk.inj eqn).1,← (Prod.mk.inj eqn).2,support_zero,support_zero]
  exact h x

theorem axes {n} (A : Mat n) (ha : IsUnit A.det) (d : Bool) (i j : ℕ)
    (h : ¬ (i=0 ↔ j=0)) : Valid n (W A) (V A) (.zero d i j) := by
  apply zero_valid
  have hu := A.isUnit_iff_isUnit_det.mpr ha
  cases d with
  | false =>
    apply axes_of_iff id A.mulVec _ i j h
    intro x
    exact ⟨fun hz => by rw [show x = 0 from hz,Matrix.mulVec_zero],
      fun hz => Matrix.mulVec_injective_iff_isUnit.mpr hu (by simpa using hz)⟩
  | true =>
    apply axes_of_iff (fun y => -(A.vecMul y)) id _ i j h
    intro y
    simp only [neg_eq_zero,id_eq]
    exact ⟨fun hz => Matrix.vecMul_injective_iff_isUnit.mpr hu (by simpa using hz),
      fun h => by simp [h]⟩

theorem full {n} (A : Mat n) (no : ¬ Witness A) : Valid n (W A) (V A) (.zero false n n) := by
  apply zero_valid
  exact Nat.eq_zero_of_not_pos (fun h => no ((full_cell_positive_iff A).mp (by simpa using h)))

theorem sparse {n} (A : Mat n) (ha : IsUnit A.det) (no : ¬ Witness A)
    (smaller : ∀ m < n, Good m) (i j : ℕ) (pos : 0 < i+j) (low : i+j < 5) :
    Valid n (W A) (V A) (.zero false i j) := by
  apply zero_valid
  apply empty_cell
  intro x eqn
  change ((supportPositions x).card,(supportPositions (A.mulVec x)).card) = (i,j) at eqn
  obtain ⟨hx,hy⟩ := Prod.mk.inj eqn
  have nz : x ≠ 0 := by
    intro he
    subst x
    simp [supportPositions] at hx hy
    omega
  cases n with
  | zero => exact nz (funext fun k => Fin.elim0 k)
  | succ m =>
    apply no
    apply JaegerPrimal.transfer_sparse_direction A ha x nz _ (smaller m (by omega))
    change (supportPositions x).card + (supportPositions (A.mulVec x)).card < Fintype.card F
    simpa only [hx,hy,ZMod.card] using low

theorem collision {n} (A : Mat n) (ha : IsUnit A.det) (no : ¬ Witness A)
    (smaller : ∀ m < n, Good m) (i j : ℕ) (low : i+j ≤ 5) (wide : i+j < i*j) :
    Valid n (W A) (V A) (.zero false i j) := by
  apply zero_valid
  apply empty_cell
  intro x eqn
  change ((supportPositions x).card,(supportPositions (A.mulVec x)).card) = (i,j) at eqn
  obtain ⟨hx,hy⟩ := Prod.mk.inj eqn
  have cx : Fintype.card (JaegerMoving.Moving x) = i := by
    simpa [JaegerMoving.Moving,Fintype.card_subtype,supportPositions] using hx
  have cy : Fintype.card (JaegerMoving.Moving (A.mulVec x)) = j := by
    simpa [JaegerMoving.Moving,Fintype.card_subtype,supportPositions] using hy
  apply no
  exact JaegerMoving.transfer_collision A A⁻¹ (Matrix.mul_nonsing_inv A ha) x
    (by simpa only [cx,cy,ZMod.card] using low) (by simpa only [cx,cy] using wide) smaller

end JaegerMatrix

namespace JaegerTwoRow
open Finset Matrix
open scoped BigOperators
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem choose_ratio (a b u v : F) (ha : a ≠ 0) (h : a*u+b*v=1)
    (hq : 4 ≤ Fintype.card F) :
    ∃ c : F, c ≠ 0 ∧ a*c+b ≠ 0 ∧ u ≠ c*v := by
  classical
  let bad : Finset F := {0,-b/a,u/v}
  have hlt : bad.card < (univ : Finset F).card :=
    lt_of_le_of_lt Finset.card_le_three (by rw [card_univ]; omega)
  obtain ⟨c,_,hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hex : c ≠ 0 ∧ c ≠ -b/a ∧ c ≠ u/v := by simpa [bad] using hc
  refine ⟨c,hex.1,?_,?_⟩
  · intro hx
    apply hex.2.1
    apply (eq_div_iff ha).mpr
    linear_combination hx
  · intro hx
    by_cases hv : v=0
    · simp [hv] at hx
      simp [hx,hv] at h
    · exact hex.2.2 ((eq_div_iff hv).mpr hx.symm)

/-- Contract an input coordinate when its ratio keeps the deleted output nonzero
and excludes the kernel line of the other outputs. -/
private theorem transfer_at_ratio {n : ℕ} (A B : Matrix (Fin (n+1)) (Fin (n+1)) F)
    (hAB : A*B=1) (hBA : B*A=1) (r i : Fin (n+1)) (j : Fin n) (c : F)
    (hc : c ≠ 0) (separate : B.col r i ≠ c * B.col r (i.succAbove j))
    (keep : ∀ x : Fin (n+1) → F, (∀ l, x l ≠ 0) →
      x i = c*x (i.succAbove j) → A.mulVec x r ≠ 0)
    (smaller : ∀ M : Matrix (Fin n) (Fin n) F, IsUnit M.det →
      ∃ x y : Fin n → F, (∀ l, x l ≠ 0) ∧ (∀ l, y l ≠ 0) ∧ M.mulVec x=y) :
    ∃ x y : Fin (n+1) → F, (∀ l, x l ≠ 0) ∧ (∀ l, y l ≠ 0) ∧ A.mulVec x=y := by
  classical
  let embedRatio (i : Fin (n+1)) (j : Fin n) (c : F) :
      (Fin n → F) →ₗ[F] (Fin (n+1) → F) := {
    toFun x := i.insertNth (c*x j) x
    map_add' x y := by
      funext k
      induction k using i.succAboveCases <;> simp [mul_add]
    map_smul' b x := by
      funext k
      induction k using i.succAboveCases <;> simp [mul_left_comm] }
  let deleteIndex (r : Fin (n+1)) :
      (Fin (n+1) → F) →ₗ[F] (Fin n → F) := {
    toFun x k := x (r.succAbove k)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  let w := B.col r
  let E := embedRatio i j c
  let L := (deleteIndex r).comp (A.mulVecLin.comp E)
  let M := L.toMatrix'
  have mval (x : Fin n → F) (t : Fin n) : M.mulVec x t = A.mulVec (E x) (r.succAbove t) := by
    exact congrFun (L.toMatrix'_mulVec x) t
  have hinj : Function.Injective M.mulVec := by
    change Function.Injective M.mulVecLin
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    let y := A.mulVec (E x)
    have ys : y = Pi.single r (y r) := by
      funext t
      refine r.succAboveCases ?_ (fun t => ?_) t
      · simp
      ·
        have ht : M.mulVec x t = 0 := congrFun hx t
        simpa [y,← mval,Pi.single_apply,Fin.succAbove_ne] using ht
    have col : E x = B.mulVec (Pi.single r (y r)) := by
      calc
        _ = B.mulVec y := by dsimp [y]; rw [Matrix.mulVec_mulVec,hBA,Matrix.one_mulVec]
        _ = _ := congrArg B.mulVec ys
    rw [Matrix.mulVec_single] at col
    have atI := congrFun col i
    have atJ := congrFun col (i.succAbove j)
    change i.insertNth (α := fun _ => F) (c*x j) x i = w i * y r at atI
    change i.insertNth (α := fun _ => F) (c*x j) x (i.succAbove j) = w (i.succAbove j) * y r at atJ
    simp only [Fin.insertNth_apply_same] at atI
    simp only [Fin.insertNth_apply_succAbove] at atJ
    have hy : (w i-c*w (i.succAbove j))*y r = 0 := by linear_combination -atI+c*atJ
    have hz := (mul_eq_zero.mp hy).resolve_left (sub_ne_zero.mpr separate)
    funext t
    have hv := congrFun col (i.succAbove t)
    change i.insertNth (α := fun _ => F) (c*x j) x (i.succAbove t) = w (i.succAbove t)*y r at hv
    simpa [hz] using hv
  have hdet := M.isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  obtain ⟨x,y,hx,hy,hxy⟩ := smaller M hdet
  have nz (t : Fin (n+1)) : E x t ≠ 0 := by
    induction t using i.succAboveCases <;> simp [E,embedRatio,hc,hx]
  refine ⟨E x,A.mulVec (E x),nz,?_,rfl⟩
  intro t
  refine r.succAboveCases ?_ (fun t => ?_) t
  · exact keep (E x) nz (by simp [E,embedRatio])
  · rw [← mval,hxy]; exact hy t


theorem sparse_transfer {n : ℕ} (A B : Matrix (Fin (n+1)) (Fin (n+1)) F)
    (hAB : A*B=1) (hBA : B*A=1) (r i : Fin (n+1)) (j : Fin n) (a b : F)
    (ha : a≠0) (hrow : ∀ x, A.mulVec x r = a*x i+b*x (i.succAbove j))
    (hq : 4 ≤ Fintype.card F)
    (smaller : ∀ M : Matrix (Fin n) (Fin n) F, IsUnit M.det →
      ∃ x y : Fin n → F, (∀ l, x l ≠ 0) ∧ (∀ l, y l ≠ 0) ∧ M.mulVec x=y) :
    ∃ x y : Fin (n+1) → F, (∀ l, x l ≠ 0) ∧ (∀ l, y l ≠ 0) ∧ A.mulVec x=y := by
  classical
  let w := B.col r
  have hw : A.mulVec w = Pi.single r 1 := by
    dsimp [w]
    rw [← Matrix.mulVec_single_one,Matrix.mulVec_mulVec,hAB,Matrix.one_mulVec]
  have eqn := hrow w
  rw [hw,Pi.single_eq_same] at eqn
  obtain ⟨c,hc,nonzero,separate⟩ := choose_ratio a b (w i) (w (i.succAbove j)) ha eqn.symm hq
  refine transfer_at_ratio A B hAB hBA r i j c hc separate ?_ smaller
  intro x hx rel
  rw [hrow,rel,← mul_assoc,← add_mul]
  exact mul_ne_zero nonzero (hx _)


end JaegerTwoRow

namespace JaegerMatrix
open JaegerMoment JaegerCounting Finset Matrix

private theorem dot_support {n} (u x : Fin n → F) :
    u ⬝ᵥ x = ∑ k ∈ supportPositions u, u k*x k := by
  classical
  symm
  apply Finset.sum_subset (subset_univ _)
  intro k _ h
  have hz : u k = 0 := by simpa [supportPositions] using h
  simp [hz]

private theorem one_two {n} (A B : Mat n) (hab : A*B=1) (hba : B*A=1)
    (u : Fin n → F) (hu : (supportPositions u).card = 1)
    (hv : (supportPositions (A.vecMul u)).card = 2)
    (smaller : ∀ m < n, Good m) : Witness A := by
  classical
  obtain ⟨r,hs⟩ := card_eq_one.mp hu
  obtain ⟨i,j,hij,hp⟩ := card_eq_two.mp hv
  have hr : u r ≠ 0 := (mem_filter.mp (show r ∈ supportPositions u by simp [hs])).2
  have hi : A.vecMul u i ≠ 0 := (mem_filter.mp (show i ∈ supportPositions (A.vecMul u) by simp [hp])).2
  cases n with
  | zero => exact Fin.elim0 r
  | succ m =>
    obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hij.symm
    apply JaegerTwoRow.sparse_transfer A B hab hba r i k
      (A.vecMul u i / u r) (A.vecMul u j / u r) (div_ne_zero hi hr) _
      (by rw [ZMod.card]; decide) (smaller m (by omega))
    intro x
    have eqn := Matrix.dotProduct_mulVec u A x
    rw [dot_support u,hs,sum_singleton,dot_support (A.vecMul u),hp,sum_pair hij] at eqn
    rw [hk]
    field_simp [hr]
    linear_combination eqn

theorem dual_one_two {n} (A : Mat n) (ha : IsUnit A.det) (no : ¬ Witness A)
    (smaller : ∀ m < n, Good m) (i j : ℕ) (shape : (i=2 ∧ j=1) ∨ (i=1 ∧ j=2)) :
    Valid n (W A) (V A) (.zero true i j) := by
  classical
  apply zero_valid
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro y mem
  have eqn := (Finset.mem_filter.mp mem).2
  change ((supportPositions (-(A.vecMul y))).card,(supportPositions y).card) = (i,j) at eqn
  have same : supportPositions (-(A.vecMul y)) = supportPositions (A.vecMul y) := by
    ext k
    simp [supportPositions]
  rw [same] at eqn
  obtain ⟨hz,hy⟩ := Prod.mk.inj eqn
  have hab := Matrix.mul_nonsing_inv A ha
  have hba := Matrix.nonsing_inv_mul A ha
  apply no
  rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact one_two A A⁻¹ hab hba y hy hz smaller
  · have restore : (A⁻¹).vecMul (A.vecMul y) = y := by
      rw [Matrix.vecMul_vecMul,hab,Matrix.vecMul_one]
    obtain ⟨v,w,hv,hw,he⟩ := one_two A⁻¹ A hba hab (A.vecMul y) hz (by rw [restore]; exact hy) smaller
    refine ⟨w,v,hw,hv,?_⟩
    rw [← he,Matrix.mulVec_mulVec,hab,Matrix.one_mulVec]

end JaegerMatrix

namespace JaegerCounting

def allowed (n : ℕ) : Rule → Bool
  | .marg _ _ _ => true
  | .moment _ s t => decide (s + t ≤ n)
  | .zero d i j => decide (¬ (i = 0 ↔ j = 0) ∨ (d = false ∧
      (i = n ∧ j = n ∨ 0 < (i + j) ∧ (i + j) < 5 ∨ (i + j) ≤ 5 ∧ (i + j) < (i * j))) ∨
      d = true ∧ ((i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 2)))

def verified (n : ℕ) (c : Certificate) : Bool :=
  check n c && c.all (fun z => allowed n z.2)

def cert1 : Certificate := [
  (-1, .marg false false 1),
  (1, .zero false 1 0),
  (1, .zero false 1 1)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem checked1 : verified 1 cert1 = true := by decide +kernel

def cert2 : Certificate := [
  (-1, .marg false false 2),
  (1, .zero false 2 0),
  (1, .zero false 2 1),
  (1, .zero false 2 2)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem checked2 : verified 2 cert2 = true := by decide +kernel

def cert3 : Certificate := [
  (-1, .marg false false 1),
  (1, .zero false 1 0),
  (1, .zero false 1 1),
  (1, .zero false 1 2),
  (1, .zero false 1 3)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem checked3 : verified 3 cert3 = true := by decide +kernel

def cert4 : Certificate := [
  (34, .marg false false 0),
  (30, .marg false true 0),
  (10, .zero false 0 1),
  (-2, .marg false false 1),
  (20, .zero false 1 0),
  (35, .zero false 1 1),
  (20, .zero false 1 2),
  (5, .zero false 1 3),
  (2, .marg false false 2),
  (20, .zero false 2 1),
  (10, .zero false 2 2),
  (6, .marg false false 3),
  (5, .zero false 3 1),
  (-10, .marg false true 4),
  (10, .zero false 4 4),
  (4, .moment false 1 0),
  (-5, .moment false 1 1)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem checked4 : verified 4 cert4 = true := by decide +kernel

def cert5 : Certificate := [
  (53011, .marg false false 0),
  (58209, .marg false true 0),
  (6375, .zero false 0 1),
  (-330, .marg false false 1),
  (-1194, .marg false true 1),
  (28000, .zero false 1 1),
  (10400, .zero false 1 2),
  (2600, .zero false 1 3),
  (-46, .marg false false 2),
  (-597, .marg false true 2),
  (10400, .zero false 2 1),
  (2425, .zero false 2 2),
  (238, .marg false false 3),
  (2600, .zero false 3 1),
  (522, .marg false false 4),
  (597, .marg false true 4),
  (-1194, .marg false false 5),
  (-806, .marg false true 5),
  (2000, .zero false 5 5),
  (60000, .zero true 0 2),
  (60000, .zero true 2 0),
  (597, .moment false 0 1),
  (284, .moment false 1 0),
  (-1825, .moment false 1 1),
  (1650, .moment false 1 2),
  (-1150, .moment false 1 3),
  (1650, .moment false 2 1),
  (-1200, .moment false 2 2),
  (-1150, .moment false 3 1)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem checked5 : verified 5 cert5 = true := by decide +kernel

def cert6 : Certificate := [
  (3738888, .marg false false 0),
  (3026760, .marg false true 0),
  (87970, .marg false false 1),
  (82320, .marg false true 1),
  (804000, .zero false 1 1),
  (240000, .zero false 1 2),
  (71250, .zero false 1 3),
  (-4948, .marg false false 2),
  (-9120, .marg false true 2),
  (240000, .zero false 2 1),
  (25500, .zero false 2 2),
  (-1866, .marg false false 3),
  (-4560, .marg false true 3),
  (71250, .zero false 3 1),
  (1216, .marg false false 4),
  (4298, .marg false false 5),
  (4560, .marg false true 5),
  (-9120, .marg false false 6),
  (-7380, .marg false true 6),
  (16500, .zero false 6 6),
  (1845000, .zero true 0 2),
  (1845000, .zero true 2 0),
  (4560, .moment false 0 1),
  (3082, .moment false 1 0),
  (-16500, .moment false 1 1),
  (16500, .moment false 1 2),
  (-15750, .moment false 1 3),
  (13500, .moment false 1 4),
  (16500, .moment false 2 1),
  (-16500, .moment false 2 2),
  (15000, .moment false 2 3),
  (-15750, .moment false 3 1),
  (15000, .moment false 3 2),
  (13500, .moment false 4 1),
  (56250, .moment true 1 5),
  (10500, .moment true 2 4),
  (10875, .moment true 3 3),
  (10500, .moment true 4 2),
  (56250, .moment true 5 1)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem checked6 : verified 6 cert6 = true := by decide +kernel

def cert7 : Certificate := [
  (358652530, .marg false false 0),
  (504304306, .marg false true 0),
  (11206399, .marg false false 1),
  (11236514, .marg false true 1),
  (72125000, .zero false 1 1),
  (19937500, .zero false 1 2),
  (7078125, .zero false 1 3),
  (-302232, .marg false false 2),
  (-268778, .marg false true 2),
  (19937500, .zero false 2 1),
  (875000, .zero false 2 2),
  (-201488, .marg false false 3),
  (-164695, .marg false true 3),
  (7078125, .zero false 3 1),
  (-100744, .marg false false 4),
  (-60612, .marg false true 4),
  (43471, .marg false true 5),
  (100744, .marg false false 6),
  (147554, .marg false true 6),
  (-251637, .marg false false 7),
  (-201488, .marg false true 7),
  (453125, .zero false 7 7),
  (254625000, .zero true 0 2),
  (254625000, .zero true 2 0),
  (104083, .moment false 0 1),
  (100744, .moment false 1 0),
  (-453125, .moment false 1 1),
  (453125, .moment false 1 2),
  (-453125, .moment false 1 3),
  (453125, .moment false 1 4),
  (-359375, .moment false 1 5),
  (453125, .moment false 2 1),
  (-453125, .moment false 2 2),
  (453125, .moment false 2 3),
  (-453125, .moment false 2 4),
  (265625, .moment false 2 5),
  (-453125, .moment false 3 1),
  (453125, .moment false 3 2),
  (-453125, .moment false 3 3),
  (453125, .moment false 3 4),
  (453125, .moment false 4 1),
  (-453125, .moment false 4 2),
  (453125, .moment false 4 3),
  (-359375, .moment false 5 1),
  (265625, .moment false 5 2),
  (312500, .moment true 1 5),
  (2156250, .moment true 1 6),
  (34375, .moment true 2 4),
  (87500, .moment true 3 3),
  (34375, .moment true 4 2),
  (312500, .moment true 5 1),
  (2156250, .moment true 6 1)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem checked7 : verified 7 cert7 = true := by decide +kernel

def cert8 : Certificate := [
  (58827583060, .marg false false 0),
  (48574539180, .marg false true 0),
  (1940828948, .marg false false 1),
  (1953693844, .marg false true 1),
  (10605468750, .zero false 1 1),
  (3490625000, .zero false 1 2),
  (1067734375, .zero false 1 3),
  (-10862664, .marg false false 2),
  (-1213992, .marg false true 2),
  (3490625000, .zero false 2 1),
  (686250000, .zero false 2 2),
  (114843750, .zero false 2 3),
  (-7241776, .marg false false 3),
  (-809328, .marg false true 3),
  (1067734375, .zero false 3 1),
  (114843750, .zero false 3 2),
  (-3620888, .marg false false 4),
  (-404664, .marg false true 4),
  (3620888, .marg false false 6),
  (404664, .marg false true 6),
  (7241776, .marg false false 7),
  (809328, .marg false true 7),
  (-7887336, .marg false false 8),
  (-17536008, .marg false true 8),
  (18750000, .zero false 8 8),
  (42315000000, .zero true 0 2),
  (42315000000, .zero true 2 0),
  (6673344, .moment false 0 0),
  (404664, .moment false 0 1),
  (3620888, .moment false 1 0),
  (-18750000, .moment false 1 1),
  (18750000, .moment false 1 2),
  (-18750000, .moment false 1 3),
  (18750000, .moment false 1 4),
  (-18750000, .moment false 1 5),
  (20156250, .moment false 1 6),
  (18750000, .moment false 2 1),
  (-18750000, .moment false 2 2),
  (18750000, .moment false 2 3),
  (-18750000, .moment false 2 4),
  (18750000, .moment false 2 5),
  (-18750000, .moment false 3 1),
  (18750000, .moment false 3 2),
  (-18187500, .moment false 3 3),
  (16500000, .moment false 3 4),
  (18750000, .moment false 4 1),
  (-18750000, .moment false 4 2),
  (16500000, .moment false 4 3),
  (-18750000, .moment false 5 1),
  (18750000, .moment false 5 2),
  (20156250, .moment false 6 1),
  (473828125, .moment true 1 7),
  (14062500, .moment true 2 6),
  (13125000, .moment true 3 5),
  (9750000, .moment true 4 4),
  (13125000, .moment true 5 3),
  (14062500, .moment true 6 2),
  (473828125, .moment true 7 1)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem checked8 : verified 8 cert8 = true := by decide +kernel

def cert9 : Certificate := [
  (436988256204, .marg false false 0),
  (282680379108, .marg false true 0),
  (57875000000, .zero false 0 1),
  (17817036420, .marg false false 1),
  (17930263840, .marg false true 1),
  (212318750000, .zero false 1 0),
  (237911718750, .zero false 1 1),
  (84354687500, .zero false 1 2),
  (20970312500, .zero false 1 3),
  (-168245864, .marg false false 2),
  (-77663928, .marg false true 2),
  (84354687500, .zero false 2 1),
  (24909765625, .zero false 2 2),
  (4157421875, .zero false 2 3),
  (-126184398, .marg false false 3),
  (-58247946, .marg false true 3),
  (20970312500, .zero false 3 1),
  (4157421875, .zero false 3 2),
  (-84122932, .marg false false 4),
  (-38831964, .marg false true 4),
  (-42061466, .marg false false 5),
  (-19415982, .marg false true 5),
  (42061466, .marg false false 7),
  (19415982, .marg false true 7),
  (84122932, .marg false false 8),
  (38831964, .marg false true 8),
  (-166784352, .marg false false 9),
  (-234720804, .marg false true 9),
  (292968750, .zero false 9 9),
  (360656250000, .marg true false 0),
  (360656250000, .marg true true 0),
  (4113323437500, .zero true 0 2),
  (5843750000, .marg true false 1),
  (5843750000, .marg true true 1),
  (148040625000, .zero true 1 2),
  (4113323437500, .zero true 2 0),
  (148040625000, .zero true 2 1),
  (171875000, .marg true false 3),
  (171875000, .marg true true 3),
  (108536406, .moment false 0 0),
  (19415982, .moment false 0 1),
  (42061466, .moment false 1 0),
  (-292968750, .moment false 1 1),
  (292968750, .moment false 1 2),
  (-292968750, .moment false 1 3),
  (292968750, .moment false 1 4),
  (-292968750, .moment false 1 5),
  (292968750, .moment false 1 6),
  (110156250, .moment false 1 7),
  (292968750, .moment false 2 1),
  (-292968750, .moment false 2 2),
  (292968750, .moment false 2 3),
  (-292968750, .moment false 2 4),
  (292968750, .moment false 2 5),
  (-251953125, .moment false 2 6),
  (747656250, .moment false 2 7),
  (-292968750, .moment false 3 1),
  (292968750, .moment false 3 2),
  (-291796875, .moment false 3 3),
  (288281250, .moment false 3 4),
  (-281250000, .moment false 3 5),
  (146484375, .moment false 3 6),
  (292968750, .moment false 4 1),
  (-292968750, .moment false 4 2),
  (288281250, .moment false 4 3),
  (-274218750, .moment false 4 4),
  (253906250, .moment false 4 5),
  (-292968750, .moment false 5 1),
  (292968750, .moment false 5 2),
  (-281250000, .moment false 5 3),
  (253906250, .moment false 5 4),
  (292968750, .moment false 6 1),
  (-251953125, .moment false 6 2),
  (146484375, .moment false 6 3),
  (110156250, .moment false 7 1),
  (747656250, .moment false 7 2),
  (-171875000, .moment true 1 6),
  (1203125000, .moment true 1 7),
  (171875000, .moment true 2 6),
  (50781250, .moment true 4 4),
  (-171875000, .moment true 6 1),
  (171875000, .moment true 6 2),
  (1203125000, .moment true 7 1)]
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem checked9 : verified 9 cert9 = true := by decide +kernel

end JaegerCounting

namespace JaegerMatrix
open JaegerCounting

theorem valid_of_allowed {n} (A : Mat n) (ha : IsUnit A.det) (no : ¬ Witness A)
    (smaller : ∀ m < n, Good m) (r : Rule) (ok : allowed n r = true) :
    Valid n (W A) (V A) r := by
  cases r with
  | marg d f k => exact marg_valid A ha d f k
  | moment d s t => exact moment_valid A d s t (of_decide_eq_true ok)
  | zero d i j =>
    rcases of_decide_eq_true ok with h | ⟨rfl, h | h | h⟩ | ⟨rfl,h⟩
    · exact axes A ha d i j h
    · obtain ⟨rfl,rfl⟩ := h
      exact full A no
    · exact sparse A ha no smaller i j h.1 h.2
    · exact collision A ha no smaller i j h.1 h.2
    · exact dual_one_two A ha no smaller i j h

/-- The Alon–Jaeger–Tarsi conjecture for matrices of order at most nine
over the five-element field. -/
theorem f5_through_nine (n : ℕ) (hn : n ≤ 9) : Good n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A ha
    by_contra no
    have smaller (m) (hm : m < n) : Good m := ih m hm (by omega)
    have use_cert (c : Certificate) (hc : verified n c = true) : False := by
      obtain ⟨hcheck,allowedRows⟩ := Bool.and_eq_true_iff.mp hc
      apply impossible (W A) (V A) c hcheck
      intro z hz
      exact valid_of_allowed A ha no smaller z.2 (List.all_eq_true.mp allowedRows z hz)
    interval_cases n
    · apply no
      exact ⟨0,0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,Matrix.mulVec_zero _⟩
    · exact use_cert _ checked1
    · exact use_cert _ checked2
    · exact use_cert _ checked3
    · exact use_cert _ checked4
    · exact use_cert _ checked5
    · exact use_cert _ checked6
    · exact use_cert _ checked7
    · exact use_cert _ checked8
    · exact use_cert _ checked9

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

namespace JaegerCounting
def tenData : Certificate := [
  (9176945058746494306, .marg false false 0),
  (5750296334848770230, .marg false true 0),
  (1859758713585626160, .zero false 1 1),
  (691744109652272590, .zero false 1 2),
  (190801342809291545, .zero false 1 3),
  (-288216856430976, .marg false false 2),
  (691624019295426350, .zero false 2 1),
  (236007399152461300, .zero false 2 2),
  (59092318311655300, .zero false 2 3),
  (-216162642323232, .marg false false 3),
  (190741297630868425, .zero false 3 1),
  (59092318311655300, .zero false 3 2),
  (13664328867289800, .zero false 3 3),
  (-144108428215488, .marg false false 4),
  (-72054214107744, .marg false false 5),
  (72054214107744, .marg false false 7),
  (144108428215488, .marg false false 8),
  (216162642323232, .marg false false 9),
  (-412239221824524, .marg false false 10),
  (-700456078255500, .marg false true 10),
  (700456078255500, .zero false 10 10),
  (5637486683755124100, .marg true false 0),
  (5633883973049736900, .marg true true 0),
  (42447414107369356400, .zero true 0 2),
  (236535870152039850, .marg true false 1),
  (236175599081501130, .marg true true 1),
  (1311372964654737950, .zero true 1 2),
  (42446213203800894000, .zero true 2 0),
  (1311252874297891710, .zero true 2 1),
  (412239221824524, .moment false 0 0),
  (72054214107744, .moment false 1 0),
  (-700456078255500, .moment false 1 1),
  (700456078255500, .moment false 1 2),
  (-700456078255500, .moment false 1 3),
  (700456078255500, .moment false 1 4),
  (-700456078255500, .moment false 1 5),
  (700456078255500, .moment false 1 6),
  (-700456078255500, .moment false 1 7),
  (7670472563573750, .moment false 1 8),
  (700456078255500, .moment false 2 1),
  (-700456078255500, .moment false 2 2),
  (700456078255500, .moment false 2 3),
  (-700456078255500, .moment false 2 4),
  (700456078255500, .moment false 2 5),
  (-700456078255500, .moment false 2 6),
  (1361372206217100, .moment false 2 7),
  (-700456078255500, .moment false 3 1),
  (700456078255500, .moment false 3 2),
  (-700456078255500, .moment false 3 3),
  (700456078255500, .moment false 3 4),
  (-692253144333975, .moment false 3 5),
  (651238474726350, .moment false 3 6),
  (700456078255500, .moment false 4 1),
  (-700456078255500, .moment false 4 2),
  (700456078255500, .moment false 4 3),
  (-700456078255500, .moment false 4 4),
  (667644342569400, .moment false 4 5),
  (-700456078255500, .moment false 5 1),
  (700456078255500, .moment false 5 2),
  (-692253144333975, .moment false 5 3),
  (667644342569400, .moment false 5 4),
  (700456078255500, .moment false 6 1),
  (-700456078255500, .moment false 6 2),
  (651238474726350, .moment false 6 3),
  (-700456078255500, .moment false 7 1),
  (1361372206217100, .moment false 7 2),
  (7670472563573750, .moment false 8 1),
  (13429974092325, .moment true 1 5),
  (-80579844553950, .moment true 1 6),
  (571056072256950, .moment true 1 7),
  (-3064291479715200, .moment true 1 8),
  (22908003312830120, .moment true 1 9),
  (-26859948184650, .moment true 2 5),
  (161159689107900, .moment true 2 6),
  (-1142112144513900, .moment true 2 7),
  (6128582959430400, .moment true 2 8),
  (40289922276975, .moment true 3 5),
  (-241739533661850, .moment true 3 6),
  (1713168216770850, .moment true 3 7),
  (-53719896369300, .moment true 4 5),
  (503585664138900, .moment true 4 6),
  (13429974092325, .moment true 5 1),
  (-26859948184650, .moment true 5 2),
  (40289922276975, .moment true 5 3),
  (-53719896369300, .moment true 5 4),
  (536397399825000, .moment true 5 5),
  (-80579844553950, .moment true 6 1),
  (161159689107900, .moment true 6 2),
  (-241739533661850, .moment true 6 3),
  (503585664138900, .moment true 6 4),
  (571056072256950, .moment true 7 1),
  (-1142112144513900, .moment true 7 2),
  (1713168216770850, .moment true 7 3),
  (-3064291479715200, .moment true 8 1),
  (6128582959430400, .moment true 8 2),
  (22847958134407000, .moment true 9 1)]
def allowedTen (r : Rule) : Bool := allowed 10 r || decide (r = .zero false 3 3)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem tenData_checked : check 10 tenData && tenData.all (fun z => allowedTen z.2) := by
  decide +kernel
end JaegerCounting

namespace JaegerMatrix
open JaegerCounting

/-- Every invertible square matrix of order at most ten over the field of
five elements maps a nowhere-zero vector to a nowhere-zero vector. -/
theorem f5_through_ten (n : ℕ) (hn : n ≤ 10) : Good n := by
  by_cases hs : n ≤ 9
  · exact f5_through_nine n hs
  have he : n = 10 := by omega
  subst n
  intro A ha
  by_contra no
  have small (m) (hm : m < 10) : Good m := f5_through_nine m (by omega)
  obtain ⟨check,rows⟩ := Bool.and_eq_true_iff.mp tenData_checked
  apply impossible (W A) (V A) tenData check
  intro z hz
  have ok := List.all_eq_true.mp rows z hz
  rcases Bool.or_eq_true_iff.mp (show allowedTen z.2 = true from ok) with h|h
  · exact valid_of_allowed A ha no small _ h
  · rw [show z.2 = .zero false 3 3 from of_decide_eq_true h]
    exact rectangle A ha no small

end JaegerMatrix

namespace JaegerCritical
open Finset Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private def embedRatio {n : ℕ} (i : Fin (n+1)) (j : Fin n) (c : F) :
    (Fin n → F) →ₗ[F] (Fin (n+1) → F) where
  toFun x := i.insertNth (c*x j) x
  map_add' x y := by
    funext k
    induction k using i.succAboveCases <;> simp [mul_add]
  map_smul' b x := by
    funext k
    induction k using i.succAboveCases <;> simp [mul_left_comm]

private def deleteIndex {n : ℕ} (r : Fin (n+1)) :
    (Fin (n+1) → F) →ₗ[F] (Fin n → F) where
  toFun x k := x (r.succAbove k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Contract an input coordinate when its ratio keeps the deleted output nonzero
and excludes the kernel line of the other outputs. -/
private theorem transfer_at_ratio {n : ℕ} (A B : Matrix (Fin (n+1)) (Fin (n+1)) F)
    (hBA : B*A=1) (r i : Fin (n+1)) (j : Fin n) (c : F)
    (hc : c ≠ 0) (separate : B.col r i ≠ c * B.col r (i.succAbove j))
    (keep : ∀ x : Fin (n+1) → F, (∀ l, x l ≠ 0) →
      x i = c*x (i.succAbove j) → (∀ l, l ≠ r → A.mulVec x l ≠ 0) → A.mulVec x r ≠ 0)
    (smaller : ∀ M : Matrix (Fin n) (Fin n) F, IsUnit M.det →
      ∃ x y : Fin n → F, (∀ l, x l ≠ 0) ∧ (∀ l, y l ≠ 0) ∧ M.mulVec x=y) :
    ∃ x y : Fin (n+1) → F, (∀ l, x l ≠ 0) ∧ (∀ l, y l ≠ 0) ∧ A.mulVec x=y := by
  classical
  let w := B.col r
  let E := embedRatio i j c
  let L := (deleteIndex (F:=F) r).comp (A.mulVecLin.comp E)
  let M := L.toMatrix'
  have mval (x : Fin n → F) (t : Fin n) : M.mulVec x t = A.mulVec (E x) (r.succAbove t) := by
    exact congrFun (L.toMatrix'_mulVec x) t
  have hinj : Function.Injective M.mulVec := by
    change Function.Injective M.mulVecLin
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    let y := A.mulVec (E x)
    have ys : y = Pi.single r (y r) := by
      funext t
      refine r.succAboveCases ?_ (fun t => ?_) t
      · simp
      ·
        have ht : M.mulVec x t = 0 := congrFun hx t
        simpa [y,← mval,Pi.single_apply,Fin.succAbove_ne] using ht
    have col : E x = B.mulVec (Pi.single r (y r)) := by
      calc
        _ = B.mulVec y := by dsimp [y]; rw [Matrix.mulVec_mulVec,hBA,Matrix.one_mulVec]
        _ = _ := congrArg B.mulVec ys
    rw [Matrix.mulVec_single] at col
    have atI := congrFun col i
    have atJ := congrFun col (i.succAbove j)
    change i.insertNth (α := fun _ => F) (c*x j) x i = w i * y r at atI
    change i.insertNth (α := fun _ => F) (c*x j) x (i.succAbove j) = w (i.succAbove j) * y r at atJ
    simp only [Fin.insertNth_apply_same] at atI
    simp only [Fin.insertNth_apply_succAbove] at atJ
    have hy : (w i-c*w (i.succAbove j))*y r = 0 := by linear_combination -atI+c*atJ
    have hz := (mul_eq_zero.mp hy).resolve_left (sub_ne_zero.mpr separate)
    funext t
    have hv := congrFun col (i.succAbove t)
    change i.insertNth (α := fun _ => F) (c*x j) x (i.succAbove t) = w (i.succAbove t)*y r at hv
    simpa [hz] using hv
  have hdet := M.isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  obtain ⟨x,y,hx,hy,hxy⟩ := smaller M hdet
  have nz (t : Fin (n+1)) : E x t ≠ 0 := by
    induction t using i.succAboveCases <;> simp [E,embedRatio,hc,hx]
  refine ⟨E x,A.mulVec (E x),nz,?_,rfl⟩
  intro t
  refine r.succAboveCases ?_ (fun t => ?_) t
  · apply keep (E x) nz (by simp [E,embedRatio])
    intro l hl
    obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq hl
    rw [← mval,hxy]
    exact hy t
  · rw [← mval,hxy]; exact hy t

private theorem cancel_two_of_three {n : ℕ} (A B : Matrix (Fin (n+1)) (Fin (n+1)) F)
    (hAB : A*B=1) (hBA : B*A=1) (r i j k : Fin (n+1))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b d : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (hrow : ∀ x, A.mulVec x r = a*x i+b*x j+d*x k)
    (hpair : a*B.col r i+b*B.col r j ≠ 0)
    (smaller : ∀ M : Matrix (Fin n) (Fin n) F, IsUnit M.det →
      ∃ x y : Fin n → F, (∀ l, x l ≠ 0) ∧ (∀ l, y l ≠ 0) ∧ M.mulVec x=y) :
    ∃ x y : Fin (n+1) → F, (∀ l, x l ≠ 0) ∧ (∀ l, y l ≠ 0) ∧ A.mulVec x=y := by
  classical
  obtain ⟨t,ht⟩ := Fin.exists_succAbove_eq hij.symm
  let c := -b/a
  have hc : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) ha
  have hac : a*c = -b := by dsimp [c]; field_simp
  refine transfer_at_ratio A B hBA r i t c hc ?_ ?_ smaller
  · rw [ht]
    intro h
    apply hpair
    rw [h,← mul_assoc,hac]
    ring
  · intro x hx h _
    rw [ht] at h
    rw [hrow,h,←mul_assoc,hac,neg_mul,neg_add_cancel,zero_add]
    exact mul_ne_zero hd (hx k)

/-- In odd characteristic, a row supported on three inputs contracts. -/
theorem transfer_three {n : ℕ} (A B : Matrix (Fin (n+1)) (Fin (n+1)) F)
    (hAB : A*B=1) (hBA : B*A=1) (r i j k : Fin (n+1))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b d : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (hrow : ∀ x, A.mulVec x r = a*x i+b*x j+d*x k)
    (hchar : (2 : F) ≠ 0)
    (smaller : ∀ M : Matrix (Fin n) (Fin n) F, IsUnit M.det →
      ∃ x y : Fin n → F, (∀ l, x l ≠ 0) ∧ (∀ l, y l ≠ 0) ∧ M.mulVec x=y) :
    ∃ x y : Fin (n+1) → F, (∀ l, x l ≠ 0) ∧ (∀ l, y l ≠ 0) ∧ A.mulVec x=y := by
  classical
  let w := B.col r
  have eqn := hrow w
  have hw : A.mulVec w = Pi.single r 1 := by
    dsimp [w]
    rw [← Matrix.mulVec_single_one,Matrix.mulVec_mulVec,hAB,Matrix.one_mulVec]
  rw [hw,Pi.single_eq_same] at eqn
  by_cases hab : a*w i+b*w j ≠ 0
  · exact cancel_two_of_three A B hAB hBA r i j k hij hik hjk a b d ha hb hd hrow hab smaller
  by_cases had : a*w i+d*w k ≠ 0
  · exact cancel_two_of_three A B hAB hBA r i k j hik hij hjk.symm a d b ha hd hb
      (fun x => by rw [hrow]; ring) had smaller
  have hbd : b*w j+d*w k ≠ 0 := by
    intro hf
    apply hchar
    push Not at hab had
    linear_combination 2*eqn+hab+had+hf
  exact cancel_two_of_three A B hAB hBA r j k i hjk hij.symm hik.symm b d a hb hd ha
    (fun x => by rw [hrow]; ring) hbd smaller

/-- A linear relation involving exactly two input coordinates and two output
coordinates contracts to one dimension less, over any field. -/
theorem transfer_two_pairs {n : ℕ} (A B : Matrix (Fin (n+1)) (Fin (n+1)) F)
    (hAB : A*B=1) (hBA : B*A=1) (i j r t : Fin (n+1)) (hij : i ≠ j) (hrt : r ≠ t)
    (a b c d : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (rel : ∀ x, a*x i+b*x j=c*A.mulVec x r+d*A.mulVec x t)
    (smaller : ∀ M : Matrix (Fin n) (Fin n) F, IsUnit M.det →
      ∃ x y : Fin n → F, (∀ l, x l ≠ 0) ∧ (∀ l, y l ≠ 0) ∧ M.mulVec x=y) :
    ∃ x y : Fin (n+1) → F, (∀ l, x l ≠ 0) ∧ (∀ l, y l ≠ 0) ∧ A.mulVec x=y := by
  classical
  obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hij.symm
  let u := -b/a
  have hu : u ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) ha
  have hau : a*u = -b := by dsimp [u]; field_simp
  let w := B.col r
  have hw : A.mulVec w = Pi.single r 1 := by
    dsimp [w]
    rw [← Matrix.mulVec_single_one,Matrix.mulVec_mulVec,hAB,Matrix.one_mulVec]
  have atw := rel w
  rw [hw,Pi.single_eq_same,Pi.single_eq_of_ne hrt.symm,mul_one,mul_zero,add_zero] at atw
  refine transfer_at_ratio A B hBA r i k u hu ?_ ?_ smaller
  · rw [hk]
    change w i ≠ u * w j
    intro h
    apply hc
    rw [← atw,h,← mul_assoc,hau]
    ring
  · intro x _ heq retained
    rw [hk] at heq
    have h := rel x
    rw [heq,← mul_assoc,hau,neg_mul,neg_add_cancel] at h
    intro zero
    rw [zero,mul_zero,zero_add] at h
    exact (mul_ne_zero hd (retained t hrt.symm)) h.symm

end JaegerCritical

namespace JaegerMatrix
open JaegerMoment JaegerCounting Finset Matrix
private theorem row_dot {n} (A : Mat n) (r : Fin n) (x : Fin n → F) :
    A.mulVec x r = ∑ k ∈ supportPositions (A r), A r k * x k := by
  symm
  apply sum_subset (subset_univ _)
  intro k _ h
  have hz : A r k = 0 := by simpa [supportPositions] using h
  simp [hz]

theorem four_row_generic {m : ℕ} (A B : Mat (m+1)) (ab : A*B=1) (ba : B*A=1) (no : ¬ Witness A) (r : Fin (m+1)) (hm : 0 < m) (small : Good m) :
    4 ≤ (supportPositions (A r)).card := by
  classical
  by_contra! h
  apply no
  have nz (i) (hi : i ∈ supportPositions (A r)) : A r i ≠ 0 := (mem_filter.mp hi).2
  have hq : 4 ≤ Fintype.card F := by rw [ZMod.card]; decide

  have pos : (supportPositions (A r)).card ≠ 0 := by
    intro z
    have row (k) : A r k = 0 := by
      by_contra nonzero
      have mem : k ∈ supportPositions (A r) := mem_filter.mpr ⟨mem_univ _,nonzero⟩
      simpa [card_eq_zero.mp z] using mem
    have eqn := congrArg (fun T : Mat (m+1) => T r r) ab
    simpa [Matrix.mul_apply,row] using eqn
  rcases (show (supportPositions (A r)).card = 1 ∨ (supportPositions (A r)).card = 2 ∨
      (supportPositions (A r)).card = 3 by omega) with one|two|three
  · obtain ⟨i,hi⟩ := card_eq_one.mp one
    apply JaegerTwoRow.sparse_transfer A B ab ba r i (⟨0,hm⟩ : Fin m) (A r i) 0
      (nz i (by simp [hi])) _ hq small
    intro x
    rw [row_dot,hi]
    simp
  · obtain ⟨i,j,hij,hs⟩ := card_eq_two.mp two
    obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hij.symm
    apply JaegerTwoRow.sparse_transfer A B ab ba r i k (A r i) (A r j)
      (nz i (by simp [hs])) _ hq small
    intro x
    rw [hk,row_dot,hs,sum_pair hij]
  · obtain ⟨i,j,k,hij,hik,hjk,hs⟩ := card_eq_three.mp three
    apply JaegerCritical.transfer_three A B ab ba r i j k hij hik hjk (A r i) (A r j) (A r k)
      (nz i (by simp [hs])) (nz j (by simp [hs])) (nz k (by simp [hs])) _ (by decide) small
    intro x
    rw [row_dot,hs]
    simp [hij,hik,hjk,add_assoc]

end JaegerMatrix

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

namespace JaegerMatrix
open Finset Matrix JaegerMoment JaegerPivotRank

private theorem dot_on_support {n} (z x : Fin n → F) :
    z ⬝ᵥ x = ∑ k ∈ nzSet z,z k*x k := by
  symm
  apply sum_subset (subset_univ _)
  intro j _ hj
  have zero : z j = 0 := by simpa [nzSet] using hj
  simp [zero]

private theorem one_row_length {m : ℕ} (A B : Mat (m+1)) (ab : A*B=1) (ba : B*A=1)
    (no : ¬ Witness A) (hm : 0 < m) (small : Good m) (y : Fin (m+1) → F)
    (one : (nzSet y).card=1) : 4 ≤ (nzSet (A.vecMul y)).card := by
  classical
  obtain ⟨r,hr⟩ := card_eq_one.mp one
  have yr : y r ≠ 0 := (mem_filter.mp (show r ∈ nzSet y by simp [hr])).2
  have eqn : nzSet (A.vecMul y) = supportPositions (A r) := by
    ext j
    have val : A.vecMul y j = y r*A r j := by
      change y ⬝ᵥ (fun k => A k j) = _
      rw [dot_on_support,hr,sum_singleton]
    simp [nzSet,supportPositions,val,yr]
  rw [eqn]
  exact four_row_generic A B ab ba no r hm small

private theorem dual_two_each {m : ℕ} (A : Mat (m+1)) (ha : IsUnit A.det) (y : Fin (m+1) → F)
    (one : (nzSet y).card=2) (two : (nzSet (A.vecMul y)).card=2) (small : Good m) : Witness A := by
  classical
  obtain ⟨r,t,rt,ys⟩ := card_eq_two.mp one
  obtain ⟨i,j,ij,zs⟩ := card_eq_two.mp two
  let z := A.vecMul y
  have zi : z i ≠ 0 := (mem_filter.mp (show i ∈ nzSet (A.vecMul y) by simp [zs])).2
  have zj : z j ≠ 0 := (mem_filter.mp (show j ∈ nzSet (A.vecMul y) by simp [zs])).2
  have yr : y r ≠ 0 := (mem_filter.mp (show r ∈ nzSet y by simp [ys])).2
  have yt : y t ≠ 0 := (mem_filter.mp (show t ∈ nzSet y by simp [ys])).2
  apply JaegerCritical.transfer_two_pairs A A⁻¹ (A.mul_nonsing_inv ha) (A.nonsing_inv_mul ha)
    i j r t ij rt (z i) (z j) (y r) (y t) zi zj yr yt _ small
  intro x
  have e := Matrix.dotProduct_mulVec y A x
  rw [dot_on_support y,ys,sum_pair rt,dot_on_support (A.vecMul y),zs,sum_pair ij] at e
  exact e.symm

theorem dual_min_five {m : ℕ} (A : Mat (m+1)) (ha : IsUnit A.det) (hm : 0 < m)
    (no : ¬ Witness A) (small : Good m) (y : Fin (m+1) → F) (hy : y≠0) :
    5 ≤ (nzSet y).card + (nzSet (A.vecMul y)).card := by
  classical
  have back : A⁻¹.vecMul (A.vecMul y) = y := by rw [vecMul_vecMul,A.mul_nonsing_inv ha,vecMul_one]
  have pos (z : Fin (m+1) → F) (hz : z≠0) : 0 < (nzSet z).card := by
    by_contra! zero
    apply hz
    funext i
    by_contra nonzero
    have mem : i ∈ nzSet z := mem_filter.mpr ⟨mem_univ _,nonzero⟩
    exact (Nat.not_lt_of_ge zero) (card_pos.mpr ⟨i,mem⟩)
  have py := pos y hy
  have pz := pos (A.vecMul y) (by intro hz; rw [hz,zero_vecMul] at back; exact hy back.symm)
  by_contra! few
  by_cases first : (nzSet y).card=1
  · have bound := one_row_length A A⁻¹ (A.mul_nonsing_inv ha) (A.nonsing_inv_mul ha) no hm small y first
    omega
  by_cases last : (nzSet (A.vecMul y)).card=1
  · have invNo : ¬ Witness A⁻¹ := by
      rintro ⟨u,w,hu,hw,e⟩
      apply no
      exact ⟨w,u,hw,hu,by rw [← e,mulVec_mulVec,A.mul_nonsing_inv ha,one_mulVec]⟩
    have bound := one_row_length A⁻¹ A (A.nonsing_inv_mul ha) (A.mul_nonsing_inv ha)
      invNo hm small (A.vecMul y) last
    rw [back] at bound
    omega
  exact no (dual_two_each A ha y (by omega) (by omega) small)

end JaegerMatrix

namespace JaegerGrouped
open JaegerMatrix JaegerRectangle Matrix Module

def expand {N I : Type*} (p : N → I) (a : N → F) : (I → F) →ₗ[F] (N → F) where
  toFun x i := a i*x (p i)
  map_add' x y := by ext i; simp [mul_add]
  map_smul' t x := by ext i; simp [mul_left_comm]

/-- If the matrix maps a coordinate subspace obtained by tying entries in fixed
nonzero ratios onto another such subspace, the smaller nowhere-zero theorem lifts. -/
theorem transfer {n : ℕ} {I J : Type*} [Fintype I] [Fintype J]
    (A : Mat n) (p : Fin n → I) (q : Fin n → J) (a b : Fin n → F)
    (qb : Function.Surjective q) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (ranges : LinearMap.range (A.mulVecLin.comp (expand p a)) = LinearMap.range (expand q b))
    (small : Good (Fintype.card I)) : Witness A := by
  classical
  let t := Function.surjInv qb
  let D : (Fin n → F) →ₗ[F] (J → F) :=
    LinearMap.pi fun j => (b (t j))⁻¹ • LinearMap.proj (t j)
  have left (z : J → F) : D (expand q b z) = z := by
    funext j
    change (b (t j))⁻¹ * (b (t j)*z (q (t j))) = z j
    rw [← mul_assoc,inv_mul_cancel₀ (hb _),one_mul,Function.surjInv_eq qb]
  let L := A.mulVecLin.comp (expand p a)
  have sur : Function.Surjective (D.comp L) := by
    intro z
    have hz : expand q b z ∈ LinearMap.range L := ranges.symm ▸ ⟨z,rfl⟩
    obtain ⟨v,hv⟩ := hz
    exact ⟨v, (congrArg D hv).trans (left z)⟩
  have dim : Good (finrank F (I → F)) := by simpa using small
  obtain ⟨x,hx,hy⟩ := avoid_surjective (LinearMap.id : (I → F) →ₗ[F] (I → F))
    (D.comp L) Function.surjective_id sur dim
  have mem : L x ∈ LinearMap.range (expand q b) := ranges ▸ (show L x ∈ LinearMap.range L from ⟨x,rfl⟩)
  obtain ⟨y,eqn⟩ := mem
  have good (j : J) : y j ≠ 0 := by
    have h := hy j
    change D (L x) j ≠ 0 at h
    rwa [← eqn,left] at h
  exact ⟨expand p a x,expand q b y,fun i => mul_ne_zero (ha i) (hx (p i)),
    fun j => mul_ne_zero (hb j) (good (q j)),eqn.symm⟩

end JaegerGrouped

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

namespace JaegerCircuitPlane
open JaegerGrouped JaegerMatrix JaegerFourRoots Matrix Finset
variable {n : ℕ}

def groupOf (w : Fin n → F) (i : Fin n) : Fixed w ⊕ Unit :=
  if h : w i=0 then .inl ⟨i,h⟩ else .inr ()
def scaleOf (w : Fin n → F) (i : Fin n) : F := if w i=0 then 1 else w i
def parallelOn (w x : Fin n → F) : Prop := ∃ c : F, ∀ i, w i≠0 → x i=w i*c

private theorem class_range (w x : Fin n → F) :
    x ∈ LinearMap.range (expand (groupOf w) (scaleOf w)) ↔ parallelOn w x := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z (.inr ()),fun i hi => by simp [expand,groupOf,scaleOf,hi]⟩
  · rintro ⟨t,ht⟩
    refine ⟨Sum.elim (fun i : Fixed w => x i.val) (fun _ => t),?_⟩
    funext i
    by_cases h : w i=0
    · simp [expand,groupOf,scaleOf,h]
    · simp [expand,groupOf,scaleOf,h,ht i h]

/-- A block of input coordinates and a block of output coordinates can each
be replaced by a single coordinate when proportionality on them is equivalent. -/
theorem block_transfer (A : Mat n) (ha : IsUnit A.det) (v w : Fin n → F)
    (nw : ∃ i, w i≠0) (equiv : ∀ x, parallelOn v x ↔ parallelOn w (A.mulVec x))
    (small : Good (Fintype.card (Fixed v)+1)) : Witness A := by
  classical
  apply transfer A (groupOf v) (groupOf w) (scaleOf v) (scaleOf w)
  · intro j
    cases j with
    | inl k => exact ⟨k.val,by simp [groupOf,k.property]⟩
    | inr k =>
      obtain ⟨i,hi⟩ := nw
      exact ⟨i,by cases k; simp [groupOf,hi]⟩
  · intro i; by_cases h : v i=0 <;> simp [scaleOf,h]
  · intro i; by_cases h : w i=0 <;> simp [scaleOf,h]
  · ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact (class_range _ _).mpr ((equiv _).mp ((class_range _ _).mp ⟨z,rfl⟩))
    · intro hy
      let x := A⁻¹.mulVec y
      have ax : A.mulVec x = y := by
        dsimp [x]; rw [mulVec_mulVec,A.mul_nonsing_inv ha,one_mulVec]
      have hp := (equiv x).mpr (ax.symm ▸ (class_range _ _).mp hy)
      obtain ⟨z,hz⟩ := (class_range _ _).mpr hp
      exact ⟨z, (congrArg A.mulVec hz).trans ax⟩
  · simpa using small

/-- Over F5 an independent pair of local equations on three entries has a
nowhere-zero kernel direction precisely in the case of three nonzero minors. -/
private theorem cross_kernel : ∀ a b : Fin 3 → F, (∀ i, (a ⨯₃ b) i ≠ 0) →
    ∀ z : Fin 3 → F, a ⬝ᵥ z=0 ∧ b ⬝ᵥ z=0 ↔ ∃ t : F, ∀ i, z i=(a ⨯₃ b) i*t := by
  intro a b h z
  constructor
  · rintro ⟨u,v⟩
    have d := h 0
    refine ⟨z 0/((a ⨯₃ b) 0),?_⟩
    intro i
    apply mul_right_cancel₀ d
    rw [mul_assoc,div_mul_cancel₀ _ d]
    simp only [vec3_dotProduct] at u v
    fin_cases i <;> simp [cross_apply] <;>
      first | linear_combination b 2*u-a 2*v | linear_combination a 1*v-b 1*u | ring
  · rintro ⟨t,ht⟩
    have val : z = t • (a ⨯₃ b) := by funext i; simpa [mul_comm] using ht i
    rw [val]
    simp

private noncomputable def fill (s : Fin 3 ↪ Fin n) (u : Fin 3 → F) : Fin n → F :=
  Function.extend s u 0

private theorem in_block (s : Fin 3 ↪ Fin n) (u : Fin 3 → F) (hu : ∀ i, u i≠0)
    (x : Fin n → F) : parallelOn (fill s u) x ↔ ∃ t : F, ∀ i, x (s i)=u i*t := by
  classical
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨t,fun i => ?_⟩
    have hh : fill s u (s i) = u i := s.injective.extend_apply _ _ _
    simpa only [hh] using ht (s i) (hh.symm ▸ hu i)
  · rintro ⟨t,ht⟩
    refine ⟨t,fun j nz => ?_⟩
    by_cases h : ∃ i, s i=j
    · obtain ⟨i,rfl⟩ := h
      simpa only [fill,s.injective.extend_apply] using ht i
    · exact False.elim (nz (Function.extend_apply' _ _ _ h))

/-- Two dual relations supported on three input and three output positions
contract two dimensions if all the two-column minors on both sides are nonzero. -/
theorem contract_three_three (A : Mat n) (ha : IsUnit A.det) (s t : Fin 3 ↪ Fin n)
    (a b c d : Fin 3 → F) (left : ∀ i, (a ⨯₃ b) i ≠ 0) (right : ∀ i, (c ⨯₃ d) i ≠ 0)
    (one : ∀ x, a ⬝ᵥ (x ∘ s) = c ⬝ᵥ (A.mulVec x ∘ t))
    (two : ∀ x, b ⬝ᵥ (x ∘ s) = d ⬝ᵥ (A.mulVec x ∘ t))
    (small : Good (n-2)) : Witness A := by
  classical
  let v := fill s (a ⨯₃ b)
  let w := fill t (c ⨯₃ d)
  apply block_transfer A ha v w
  · exact ⟨t 0,by simpa only [w,fill,t.injective.extend_apply] using right 0⟩
  · intro x
    rw [in_block s _ left,in_block t _ right]
    exact (cross_kernel a b left (x ∘ s)).symm.trans
      ((and_congr (by rw [one x]) (by rw [two x])).trans
        (cross_kernel c d right (A.mulVec x ∘ t)))
  · have supp : (univ.filter fun j => v j ≠ 0) = univ.map s := by
      ext j
      constructor
      · intro h
        by_contra absent
        have outside : ¬∃ i, s i=j := by
          rintro ⟨i,rfl⟩
          exact absent (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
        exact (mem_filter.mp h).2 (Function.extend_apply' _ _ _ outside)
      · intro h
        obtain ⟨i,_,rfl⟩ := mem_map.mp h
        exact mem_filter.mpr ⟨mem_univ _,by simpa only [v,fill,s.injective.extend_apply] using left i⟩
    have counts := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun j => v j=0)
    rw [supp,card_map,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin] at counts
    have dim : Fintype.card (Fixed v) + 1 = n-2 := by
      rw [Fintype.card_subtype]; omega
    rwa [dim]

end JaegerCircuitPlane

namespace JaegerFourTwo
open JaegerMatrix JaegerGrouped JaegerCircuitPlane JaegerFourRoots JaegerRectangle Matrix Finset Module
variable {n : ℕ}

private theorem expand_inj {N I : Type*} (p : N → I) (hp : Function.Surjective p)
    (s : N → F) (hs : ∀ i, s i≠0) : Function.Injective (expand p s) := by
  intro x y h
  funext i
  obtain ⟨j,rfl⟩ := hp i
  exact mul_left_cancel₀ (hs j) (congrFun h j)

/-- Drop two output rows after tying a triple of input entries. Both dropped
outputs are forced nonzero by the same retained input coordinate. -/
theorem drop_two (A : Mat n) (ha : IsUnit A.det) (r : Fin 2 ↪ Fin n) (v : Fin n → F)
    (three : Fintype.card (Moved v)=3) (l : Fixed v) (c : Fin 2 → F) (hc : ∀ j, c j≠0)
    (eqn : ∀ z, ∀ j, A.mulVec (expand (groupOf v) (scaleOf v) z) (r j)=c j*z (.inl l))
    (diag : ∑ j, A⁻¹ l.val (r j)*c j ≠ 1) (small : Good (n-2)) : Witness A := by
  classical
  let I := Fixed v ⊕ Unit
  let J := {i : Fin n // i ∉ Set.range r}
  let E := expand (groupOf v) (scaleOf v)
  let P : (Fin n → F) →ₗ[F] (J → F) := LinearMap.pi fun j : J => LinearMap.proj j.val
  let L := P.comp (A.mulVecLin.comp E)
  have gs : Function.Surjective (groupOf v) := by
    intro j
    cases j with
    | inl k => exact ⟨k.val,by simp [groupOf,k.property]⟩
    | inr k =>
      obtain ⟨m⟩ := Fintype.card_pos_iff.mp (three ▸ (by decide : 0 < 3))
      exact ⟨m.val,by cases k; simp [groupOf,m.property]⟩
  have scales : ∀ i, scaleOf v i≠0 := fun i => by by_cases h : v i=0 <;> simp [scaleOf,h]
  have ei := expand_inj _ gs _ scales
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    let x := E z
    let y := A.mulVec x
    have away (i : Fin n) (h : i ∉ Set.range r) : y i=0 := congrFun hz (⟨i,h⟩ : J)
    have back : A⁻¹.mulVec y=x := by dsimp [y]; rw [mulVec_mulVec,A.nonsing_inv_mul ha,one_mulVec]
    have at_l : A⁻¹.mulVec y l.val = (∑ j, A⁻¹ l.val (r j)*c j)*z (.inl l) := by
      change (∑ i, A⁻¹ l.val i*y i) = _
      rw [sum_mul]
      calc
        _ = ∑ i ∈ univ.map r,A⁻¹ l.val i*y i := by
          symm; apply sum_subset (subset_univ _)
          intro i _ h
          have absent : i ∉ Set.range r := by rintro ⟨j,rfl⟩; exact h (mem_map.mpr ⟨j,mem_univ _,rfl⟩)
          rw [away i absent,mul_zero]
        _ = _ := by rw [sum_map]; apply sum_congr rfl; intro j _; rw [show y (r j)=_ from eqn z j,mul_assoc]
    have xl : x l.val=z (.inl l) := by simp [x,E,expand,groupOf,scaleOf,l.property]
    rw [back,xl] at at_l
    have zero : z (.inl l)=0 := by
      by_contra nz
      apply diag
      exact mul_right_cancel₀ nz (at_l.symm.trans (one_mul _).symm)
    have yz : y=0 := by
      funext i
      by_cases h : i ∈ Set.range r
      · obtain ⟨j,rfl⟩ := h
        simpa [zero] using eqn z j
      · exact away i h
    rw [yz,mulVec_zero] at back
    exact ei (back.symm.trans E.map_zero.symm)
  have ci : Fintype.card I = n-2 := by
    have h : Fintype.card (Fixed v)+3=n := by
      rw [← three]
      simpa only [Fixed,Moved,Fintype.card_subtype,card_univ,Fintype.card_fin] using
        (card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => v i=0))
    change Fintype.card (Fixed v ⊕ Unit) = n-2
    rw [Fintype.card_sum,Fintype.card_unit]
    omega
  have cj : Fintype.card J=n-2 := by
    have h : Fintype.card (Set.range r)=2 := by
      simpa using (Fintype.card_congr (Equiv.ofInjective r r.injective)).symm
    change Fintype.card {i : Fin n // ¬i ∈ Set.range r}=_
    rw [Fintype.card_subtype_compl,Fintype.card_fin,h]
  have dim : finrank F (I → F) = finrank F (J → F) := by simpa only [finrank_fintype_fun_eq_card] using ci.trans cj.symm
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj
  have induct : Good (finrank F (I → F)) := by rwa [finrank_fintype_fun_eq_card,ci]
  obtain ⟨z,hx,hy⟩ := avoid_surjective (LinearMap.id : (I → F) →ₗ[F] (I → F)) L
    Function.surjective_id sur induct
  refine ⟨E z,A.mulVec (E z),fun i => mul_ne_zero (scales i) (hx (groupOf v i)),?_,rfl⟩
  intro i
  by_cases h : i ∈ Set.range r
  · obtain ⟨j,rfl⟩ := h
    rw [eqn z j]
    exact mul_ne_zero (hc j) (hx _)
  · exact hy (⟨i,h⟩ : J)

theorem select_column (A : Mat n) (ha : IsUnit A.det)
    (r : Fin 2 ↪ Fin n) (s : Fin 4 ↪ Fin n) (C : Matrix (Fin 2) (Fin 4) F)
    (rows : ∀ x j, A.mulVec x (r j)=C j ⬝ᵥ (x ∘ s)) :
    ∃ l, ∑ j, A⁻¹ (s l) (r j)*C j l ≠ 1 := by
  have identity (j : Fin 2) : ∑ l, A⁻¹ (s l) (r j)*C j l=1 := by
    let x := A⁻¹.mulVec (Pi.single (r j) 1)
    have ax : A.mulVec x = Pi.single (r j) 1 := by
      dsimp [x]; rw [mulVec_mulVec,A.mul_nonsing_inv ha,one_mulVec]
    have value := rows x j
    rw [ax,Pi.single_eq_same] at value
    rw [value]
    apply sum_congr rfl
    intro l _
    simp [x,mulVec_single,mul_comm]
  by_contra! every
  have both := Finset.sum_comm (s:=univ) (t:=univ)
    (f:=fun (l : Fin 4) (j : Fin 2) => A⁻¹ (s l) (r j)*C j l)
  simp only [every,identity,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at both
  exact (by decide : (4 : F) ≠ 2) both

/-- Two output rows supported on the same four columns contract when the six
local syndrome directions are distinct in the projective line over F5. -/
theorem contract_four_two (A : Mat n) (ha : IsUnit A.det)
    (r : Fin 2 ↪ Fin n) (s : Fin 4 ↪ Fin n) (C : Matrix (Fin 2) (Fin 4) F)
    (rows : ∀ x j, A.mulVec x (r j)=C j ⬝ᵥ (x ∘ s)) (nz : ∀ j l, C j l ≠ 0)
    (minors : ∀ l : Fin 4, ∀ i, ((C 0 ∘ l.succAbove) ⨯₃ (C 1 ∘ l.succAbove)) i ≠ 0)
    (small : Good (n-2)) : Witness A := by
  classical
  obtain ⟨l,diag⟩ := select_column A ha r s C rows
  let e : Fin 3 ↪ Fin n := l.succAboveEmb.trans s
  let u := ((C 0 ∘ l.succAbove) ⨯₃ (C 1 ∘ l.succAbove))
  let v : Fin n → F := Function.extend e u 0
  have on (i : Fin 3) : v (e i) = u i := e.injective.extend_apply _ _ _
  have off (j : Fin n) (h : j ∉ Set.range e) : v j=0 := Function.extend_apply' _ _ _ h
  have vl : v (s l)=0 := off _ (by
    rintro ⟨i,hi⟩
    exact Fin.succAbove_ne l i (s.injective hi))
  have supp : (univ.filter fun j => v j≠0)=univ.map e := by
    ext j
    constructor
    · intro h
      by_contra ne
      exact (mem_filter.mp h).2 (off j (by rintro ⟨k,rfl⟩; exact ne (mem_map.mpr ⟨k,mem_univ _,rfl⟩)))
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨mem_univ _,(on i).symm ▸ minors l i⟩
  apply drop_two A ha r v _ (⟨s l,vl⟩ : Fixed v) (fun j => C j l)
    (fun j => nz j l) _ diag small
  · rw [Fintype.card_subtype,supp,card_map,card_univ,Fintype.card_fin]
  · intro z j
    let x := expand (groupOf v) (scaleOf v) z
    have at_l : x (s l)=z (.inl ⟨s l,vl⟩) := by simp [x,expand,groupOf,scaleOf,vl]
    have in_three (i : Fin 3) : x (e i) = u i*z (.inr ()) := by
      have nzv : v (e i)≠0 := (on i).symm ▸ minors l i
      simp [x,expand,groupOf,scaleOf,on i,show u i≠0 from minors l i]
    have kill : (C j ∘ l.succAbove) ⬝ᵥ u=0 := by fin_cases j <;> simp [u]
    change A.mulVec x (r j)=_
    rw [rows]
    change (∑ i, C j i*x (s i))=_
    rw [Fin.sum_univ_succAbove _ l,at_l]
    have rest : (∑ i : Fin 3, C j (l.succAbove i)*x (s (l.succAbove i)))=0 := by
      calc
        _ = ∑ i, (C j (l.succAbove i)*u i)*z (.inr ()) := by
          apply sum_congr rfl; intro k _; change C j _ * x (e k) = _; rw [in_three,mul_assoc]
        _ = 0 := by rw [← sum_mul]; exact (congrArg (fun a : F => a*z (.inr ())) kill).trans (zero_mul _)
    rw [rest,add_zero]

end JaegerFourTwo

namespace JaegerSixPlane
open JaegerMatrix JaegerPivotRank Finset Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

def used (u v : I → F) := univ.filter fun i => u i≠0 ∨ v i≠0
def line (u v : I → F) (a b : F) (i : I) := a*u i+b*v i
def minimum (u v : I → F) := ∀ a b : F, a≠0 ∨ b≠0 → 5 ≤ (nzSet (line u v a b)).card

theorem in_used {u v : I → F} {i : I} :
    i ∈ used u v ↔ u i≠0 ∨ v i≠0 := by simp [used]

theorem union_six (u v : I → F) (dist : minimum u v) (small : (used u v).card ≤ 6) :
    (used u v).card=6 := by
  have sub (a b : F) : nzSet (line u v a b) ⊆ used u v := by
    intro i hi
    by_contra absent
    have zero : u i=0 ∧ v i=0 := by simpa [used] using absent
    exact (mem_filter.mp hi).2 (by simp [line,zero.1,zero.2])
  have positive := dist 1 0 (Or.inl one_ne_zero)
  have bound := card_le_card (sub 1 0)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (used u v).card by omega)
  have active_i := in_used.mp hi
  have low := dist (v i) (-(u i)) (by rcases active_i with h|h <;> simp_all)
  have remaining : nzSet (line u v (v i) (-(u i))) ⊆ (used u v).erase i := by
    intro j hj
    refine mem_erase.mpr ⟨?_,sub _ _ hj⟩
    rintro rfl
    exact (mem_filter.mp hj).2 (by simp [line,mul_comm])
  have ub := card_le_card remaining
  rw [card_erase_of_mem hi] at ub
  omega

/-- The columns at every two distinct active labels of a two-dimensional
quinary code on six coordinates of minimum weight five have nonzero determinant. -/
theorem separate (u v : I → F) (dist : minimum u v) (small : (used u v).card ≤ 6)
    {i j : I} (hi : i ∈ used u v) (hj : j ∈ used u v) (ij : i≠j) :
    u i*v j-u j*v i≠0 := by
  intro same
  have active_i := in_used.mp hi
  have low := dist (v i) (-(u i)) (by rcases active_i with h|h <;> simp_all)
  have remaining : nzSet (line u v (v i) (-(u i))) ⊆ ((used u v).erase i).erase j := by
    intro k hk
    have nonzero := (mem_filter.mp hk).2
    apply mem_erase.mpr
    constructor
    · rintro rfl
      apply nonzero
      dsimp [line]
      linear_combination -same
    · apply mem_erase.mpr
      constructor
      · rintro rfl
        exact nonzero (by simp [line,mul_comm])
      · by_contra absent
        have zero : u k=0 ∧ v k=0 := by simpa [used] using absent
        exact nonzero (by simp [line,zero.1,zero.2])
  have ub := card_le_card remaining
  rw [card_erase_of_mem (mem_erase.mpr ⟨ij.symm,hj⟩),card_erase_of_mem hi] at ub
  omega

end JaegerSixPlane

namespace JaegerSixPlane
open JaegerMatrix JaegerPivotRank JaegerCircuitPlane JaegerFourTwo Matrix Finset
variable {n : ℕ}

theorem cross_nonzero {I : Type*} (a b : I → F) (s : Fin 3 ↪ I)
    (h : ∀ i j : Fin 3, i≠j → a (s i)*b (s j)-a (s j)*b (s i)≠0) :
    ∀ i, ((a ∘ s) ⨯₃ (b ∘ s)) i≠0 := by
  intro i
  fin_cases i
  · simpa [cross_apply] using h 1 2 (by decide)
  · simpa [cross_apply] using h 2 0 (by decide)
  · simpa [cross_apply] using h 0 1 (by decide)

theorem dot_restrict {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}
    (s : Fin k ↪ I) (a x : I → F) (off : ∀ i ∉ Set.range s, a i=0) :
    a ⬝ᵥ x = (a ∘ s) ⬝ᵥ (x ∘ s) := by
  change (∑ i, a i*x i) = ∑ i, a (s i)*x (s i)
  rw [← sum_map (univ : Finset (Fin k)) s (fun j => a j*x j)]
  symm
  apply sum_subset (subset_univ _)
  intro i _ hi
  have miss : i ∉ Set.range s := by rintro ⟨j,rfl⟩; exact hi (mem_map.mpr ⟨j,mem_univ _,rfl⟩)
  rw [off i miss,zero_mul]

noncomputable def index {I : Type*} [DecidableEq I] (s : Finset I) {k : ℕ} (h : s.card=k) :
    Fin k ↪ I := (Fintype.equivFinOfCardEq (by simpa using h : Fintype.card s=k)).symm.toEmbedding.trans
      (Function.Embedding.subtype _)
theorem range_index {I : Type*} [DecidableEq I] (s : Finset I) {k : ℕ} (h : s.card=k) :
    Set.range (index s h)= (s : Set I) := by
  classical
  ext i
  constructor
  · rintro ⟨j,rfl⟩; exact ((Fintype.equivFinOfCardEq (by simpa using h : Fintype.card s=k)).symm j).property
  · intro hi
    exact ⟨Fintype.equivFinOfCardEq (by simpa using h : Fintype.card s=k) (⟨i,hi⟩ : s),by simp [index]⟩

def independentColumns {I : Type*} (a b : I → F) (i j : I) := a i*b j-a j*b i≠0

theorem three_three (A : Mat n) (ha : IsUnit A.det) (a b u v : Fin n → F)
    (one : ∀ x, a ⬝ᵥ x = u ⬝ᵥ A.mulVec x) (two : ∀ x, b ⬝ᵥ x = v ⬝ᵥ A.mulVec x)
    (small : Good (n-2)) (ca : (used a b).card=3) (cu : (used u v).card=3)
    (sep : ∀ i ∈ used (Sum.elim a u) (Sum.elim b v), ∀ j ∈ used (Sum.elim a u) (Sum.elim b v),
      i≠j → independentColumns (Sum.elim a u) (Sum.elim b v) i j) : Witness A := by
  classical
  let s := index (used a b) ca
  let t := index (used u v) cu
  have left (i : Fin 3) : s i ∈ used a b := by
    change s i ∈ (used a b : Set (Fin n)); rw [← range_index _ ca]; exact ⟨i,rfl⟩
  have right (j : Fin 3) : t j ∈ used u v := by
    change t j ∈ (used u v : Set (Fin n)); rw [← range_index _ cu]; exact ⟨j,rfl⟩
  have lcase (i : Fin 3) : Sum.inl (s i) ∈ used (Sum.elim a u) (Sum.elim b v) := by
    simpa only [in_used,Sum.elim_inl] using left i
  have rcase (i : Fin 3) : Sum.inr (t i) ∈ used (Sum.elim a u) (Sum.elim b v) := by
    simpa only [in_used,Sum.elim_inr] using right i
  have ls (i : Fin n) (h : i ∉ Set.range s) : a i=0 ∧ b i=0 := by
    change i ∉ Set.range (index (used a b) ca) at h
    rw [range_index] at h
    simpa [used] using h
  have rt (i : Fin n) (h : i ∉ Set.range t) : u i=0 ∧ v i=0 := by
    change i ∉ Set.range (index (used u v) cu) at h
    rw [range_index] at h
    simpa [used] using h
  apply contract_three_three A ha s t (a ∘ s) (b ∘ s) (u ∘ t) (v ∘ t)
  · exact cross_nonzero _ _ _ (fun i j ne => sep _ (lcase i) _ (lcase j) (by simpa using s.injective.ne ne))
  · exact cross_nonzero _ _ _ (fun i j ne => sep _ (rcase i) _ (rcase j) (by simpa using t.injective.ne ne))
  · intro x
    rw [← dot_restrict s _ _ (fun i h => (ls i h).1),one,
      dot_restrict t _ _ (fun i h => (rt i h).1)]
  · intro x
    rw [← dot_restrict s _ _ (fun i h => (ls i h).2),two,
      dot_restrict t _ _ (fun i h => (rt i h).2)]
  · exact small

end JaegerSixPlane

namespace JaegerSixPlane
open JaegerMatrix JaegerFourTwo Matrix Finset
variable {n : ℕ}

theorem four_two (A : Mat n) (ha : IsUnit A.det) (a b u v : Fin n → F)
    (one : ∀ x, a ⬝ᵥ x = u ⬝ᵥ A.mulVec x) (two : ∀ x, b ⬝ᵥ x = v ⬝ᵥ A.mulVec x)
    (small : Good (n-2)) (ca : (used a b).card=4) (cu : (used u v).card=2)
    (sep : ∀ i ∈ used (Sum.elim a u) (Sum.elim b v), ∀ j ∈ used (Sum.elim a u) (Sum.elim b v),
      i≠j → independentColumns (Sum.elim a u) (Sum.elim b v) i j) : Witness A := by
  classical
  let s := index (used a b) ca
  let t := index (used u v) cu
  have left (i : Fin 4) : s i ∈ used a b := by
    change s i ∈ (used a b : Set (Fin n)); rw [← range_index _ ca]; exact ⟨i,rfl⟩
  have right (j : Fin 2) : t j ∈ used u v := by
    change t j ∈ (used u v : Set (Fin n)); rw [← range_index _ cu]; exact ⟨j,rfl⟩
  have lcase (i : Fin 4) : Sum.inl (s i) ∈ used (Sum.elim a u) (Sum.elim b v) := by
    simpa only [in_used,Sum.elim_inl] using left i
  have rcase (i : Fin 2) : Sum.inr (t i) ∈ used (Sum.elim a u) (Sum.elim b v) := by
    simpa only [in_used,Sum.elim_inr] using right i
  have ls (i : Fin n) (h : i ∉ Set.range s) : a i=0 ∧ b i=0 := by
    change i ∉ Set.range (index (used a b) ca) at h
    rw [range_index] at h; simpa [used] using h
  have rt (i : Fin n) (h : i ∉ Set.range t) : u i=0 ∧ v i=0 := by
    change i ∉ Set.range (index (used u v) cu) at h
    rw [range_index] at h; simpa [used] using h
  have entry (p q : Fin n → F) (link : ∀ x, p ⬝ᵥ x=q ⬝ᵥ A.mulVec x)
      (off : ∀ i ∉ Set.range t, q i=0) (i : Fin n) :
      p i=q (t 0)*A (t 0) i+q (t 1)*A (t 1) i := by
    have h := link (Pi.single i 1)
    rw [dotProduct_single_one,dot_restrict t q _ off,Matrix.mulVec_single_one] at h
    simpa [dotProduct,Fin.sum_univ_two] using h
  have ea := entry a u one (fun i h => (rt i h).1)
  have eb := entry b v two (fun i h => (rt i h).2)
  let D := u (t 0)*v (t 1)-u (t 1)*v (t 0)
  have unit : D≠0 := sep _ (rcase 0) _ (rcase 1) (by simpa using t.injective.ne (by decide : (0 : Fin 2)≠1))
  have z0 (i : Fin n) : D*A (t 0) i=a i*v (t 1)-u (t 1)*b i := by rw [ea,eb]; dsimp [D]; ring
  have z1 (i : Fin n) : D*A (t 1) i=u (t 0)*b i-a i*v (t 0) := by rw [ea,eb]; dsimp [D]; ring
  let C := A.submatrix t s
  apply contract_four_two A ha t s C
  · intro x j
    change (A (t j)) ⬝ᵥ x = _
    apply dot_restrict
    intro i outside
    obtain ⟨ai,bi⟩ := ls i outside
    fin_cases j
    · exact (mul_eq_zero.mp (by simpa [ai,bi] using z0 i)).resolve_left unit
    · exact (mul_eq_zero.mp (by simpa [ai,bi] using z1 i)).resolve_left unit
  · intro j i hz
    fin_cases j
    · have h := sep _ (lcase i) _ (rcase 1) (by simp)
      apply h
      change a (s i)*v (t 1)-u (t 1)*b (s i)=0
      rw [← z0,show A (t 0) (s i)=0 from hz,mul_zero]
    · have h := sep _ (rcase 0) _ (lcase i) (by simp)
      apply h
      change u (t 0)*b (s i)-a (s i)*v (t 0)=0
      rw [← z1,show A (t 1) (s i)=0 from hz,mul_zero]
  · intro l
    apply cross_nonzero (C 0) (C 1) l.succAboveEmb
    intro i j ne hz
    let p := l.succAbove i
    let q := l.succAbove j
    have e : p≠q := l.succAboveEmb.injective.ne ne
    have h := sep _ (lcase p) _ (lcase q) (by simpa using s.injective.ne e)
    apply h
    change a (s p)*b (s q)-a (s q)*b (s p)=0
    have factor : a (s p)*b (s q)-a (s q)*b (s p) =
        D*(A (t 0) (s p)*A (t 1) (s q)-A (t 0) (s q)*A (t 1) (s p)) := by
      rw [ea,ea,eb,eb]; dsimp [D]; ring
    rw [factor,show A (t 0) (s p)*A (t 1) (s q)-A (t 0) (s q)*A (t 1) (s p)=0 from hz,mul_zero]
  · exact small

end JaegerSixPlane

namespace JaegerSixPlane
open JaegerMatrix JaegerPivotRank Matrix Finset
variable {n : ℕ}

theorem used_card {I J : Type*} [Fintype I] [Fintype J] (a b : I → F) (u v : J → F) :
    (used (Sum.elim a u) (Sum.elim b v)).card = (used a b).card+(used u v).card := by
  classical
  have eqn : used (Sum.elim a u) (Sum.elim b v) = (used a b).disjSum (used u v) := by
    ext i; cases i <;> simp [used]
  rw [eqn,card_disjSum]

theorem line_card {I J : Type*} [Fintype I] [Fintype J] (a b : I → F) (u v : J → F) (l m : F) :
    (nzSet (line (Sum.elim a u) (Sum.elim b v) l m)).card =
      (nzSet (line a b l m)).card+(nzSet (line u v l m)).card := by
  classical
  have eqn : nzSet (line (Sum.elim a u) (Sum.elim b v) l m) =
      (nzSet (line a b l m)).disjSum (nzSet (line u v l m)) := by
    ext i; cases i <;> simp only [inl_mem_disjSum,inr_mem_disjSum,nzSet,mem_filter,mem_univ,true_and] <;> rfl
  rw [eqn,card_disjSum]

private theorem at_least_two (a b : Fin n → F) (inj : ∀ l m : F, l≠0 ∨ m≠0 → line a b l m≠0) :
    2 ≤ (used a b).card := by
  classical
  have nonempty : (used a b).Nonempty := by
    by_contra! empty
    apply inj 1 0 (Or.inl one_ne_zero)
    funext i
    have h : i ∉ used a b := by simp [empty]
    have z : a i=0 ∧ b i=0 := by simpa [used] using h
    simp [line,z.1]
  obtain ⟨i,hi⟩ := nonempty
  have one := in_used.mp hi
  have ne := inj (b i) (-(a i)) (by rcases one with h|h <;> simp_all)
  obtain ⟨j,hj⟩ : ∃ j, line a b (b i) (-(a i)) j≠0 := by
    by_contra! h
    exact ne (funext h)
  have jmem : j ∈ used a b := by
    by_contra absent
    have z : a j=0 ∧ b j=0 := by simpa [used] using absent
    exact hj (by simp [line,z.1,z.2])
  have distinct : j≠i := by rintro rfl; exact hj (by simp [line,mul_comm])
  have pos := card_pos.mpr ⟨j,mem_erase.mpr ⟨distinct,jmem⟩⟩
  rw [card_erase_of_mem hi] at pos
  omega

theorem contract_plane (A : Mat n) (ha : IsUnit A.det) (a b u v : Fin n → F)
    (one : ∀ x, a ⬝ᵥ x=u ⬝ᵥ A.mulVec x) (two : ∀ x, b ⬝ᵥ x=v ⬝ᵥ A.mulVec x)
    (lx : ∀ l m : F, l≠0 ∨ m≠0 → line a b l m≠0)
    (ly : ∀ l m : F, l≠0 ∨ m≠0 → line u v l m≠0)
    (dist : ∀ l m : F, l≠0 ∨ m≠0 →
      5 ≤ (nzSet (line a b l m)).card+(nzSet (line u v l m)).card)
    (few : (used a b).card+(used u v).card ≤ 6) (small : Good (n-2)) : Witness A := by
  have cond : minimum (Sum.elim a u) (Sum.elim b v) := fun l m h => by rw [line_card]; exact dist _ _ h
  have co : (used (Sum.elim a u) (Sum.elim b v)).card ≤ 6 := by rwa [used_card]
  have sep : ∀ i ∈ used (Sum.elim a u) (Sum.elim b v), ∀ j ∈ used (Sum.elim a u) (Sum.elim b v),
      i≠j → independentColumns (Sum.elim a u) (Sum.elim b v) i j := fun _ hi _ hj ne => separate _ _ cond co hi hj ne
  have six := union_six _ _ cond co
  rw [used_card] at six
  have left := at_least_two a b lx
  have right := at_least_two u v ly
  rcases (by omega : ((used a b).card=3 ∧ (used u v).card=3) ∨
    ((used a b).card=4 ∧ (used u v).card=2) ∨ ((used a b).card=2 ∧ (used u v).card=4)) with h|h|h
  · exact three_three A ha a b u v one two small h.1 h.2 sep
  · exact four_two A ha a b u v one two small h.1 h.2 sep
  · have inv : IsUnit A⁻¹.det := Matrix.isUnit_det_of_left_inverse (A.mul_nonsing_inv ha)
    have rev (p q : Fin n → F) (rel : ∀ x, p ⬝ᵥ x=q ⬝ᵥ A.mulVec x) (x : Fin n → F) :
        q ⬝ᵥ x=p ⬝ᵥ A⁻¹.mulVec x := by
      rw [rel,mulVec_mulVec,A.mul_nonsing_inv ha,one_mulVec]
    have dist' : minimum (Sum.elim u a) (Sum.elim v b) := by
      intro l m h
      rw [line_card,add_comm]
      exact dist _ _ h
    have co' : (used (Sum.elim u a) (Sum.elim v b)).card ≤ 6 := by rw [used_card]; omega
    obtain ⟨x,y,hx,hy,e⟩ := four_two A⁻¹ inv u v a b (rev _ _ one) (rev _ _ two) small h.2 h.1
      (fun _ hi _ hj ne => separate _ _ dist' co' hi hj ne)
    exact ⟨y,x,hy,hx,by rw [← e,mulVec_mulVec,A.mul_nonsing_inv ha,one_mulVec]⟩

end JaegerSixPlane

namespace JaegerCounting

def allowedPivot (n : ℕ) (r : Rule) : Bool := allowed n r ||
  match r with
  | .zero false i j => decide ((i=3 ∧ j=3) ∨ JaegerPivot.pattern i j)
  | _ => false

def pivotData11 : Certificate := [
  (458940598960081753234, .marg false false 0),
  (536440951872958781250, .marg false true 0),
  (4904315857744993847, .marg false false 1),
  (4895076447548984375, .marg false true 1),
  (125584372898146093750, .zero false 1 1),
  (47370988610509812500, .zero false 1 2),
  (23530310693535515625, .zero false 1 3),
  (47370988610509812500, .zero false 2 1),
  (9113849242652306250, .zero false 2 2),
  (2371387867637600000, .zero false 2 3),
  (-2502340261419232, .marg false false 3),
  (23530310693535515625, .zero false 3 1),
  (2371387867637600000, .zero false 3 2),
  (125257326675468750, .zero false 3 3),
  (-2478279297367124, .marg false false 4),
  (-1732389411751776, .marg false false 5),
  (-866194705875888, .marg false false 6),
  (866194705875888, .marg false false 8),
  (1732389411751776, .marg false false 9),
  (2598584117627664, .marg false false 10),
  (-5996467217902698, .marg false false 11),
  (-9461246041406250, .marg false true 11),
  (9461246041406250, .zero false 11 11),
  (206044554818097187500, .marg true false 0),
  (203412886874897875000, .marg true true 0),
  (2220287276419985128125, .zero true 0 2),
  (49071650322581578125, .zero true 1 2),
  (2213444939767666915625, .zero true 2 0),
  (49071650322581578125, .zero true 2 1),
  (10336361689106250, .marg true false 3),
  (10336361689106250, .marg true true 3),
  (5996467217902698, .moment false 0 0),
  (866194705875888, .moment false 1 0),
  (-9461246041406250, .moment false 1 1),
  (9461246041406250, .moment false 1 2),
  (-9461246041406250, .moment false 1 3),
  (9461246041406250, .moment false 1 4),
  (-9461246041406250, .moment false 1 5),
  (9461246041406250, .moment false 1 6),
  (-9461246041406250, .moment false 1 7),
  (9461246041406250, .moment false 1 8),
  (192737240083390625, .moment false 1 9),
  (9461246041406250, .moment false 2 1),
  (-9461246041406250, .moment false 2 2),
  (9461246041406250, .moment false 2 3),
  (-9461246041406250, .moment false 2 4),
  (9461246041406250, .moment false 2 5),
  (-9461246041406250, .moment false 2 6),
  (9461246041406250, .moment false 2 7),
  (-9461246041406250, .moment false 2 8),
  (2203717852612500, .moment false 2 9),
  (-9461246041406250, .moment false 3 1),
  (9461246041406250, .moment false 3 2),
  (-9461246041406250, .moment false 3 3),
  (9461246041406250, .moment false 3 4),
  (-9461246041406250, .moment false 3 5),
  (9461246041406250, .moment false 3 6),
  (-9461246041406250, .moment false 3 7),
  (9461246041406250, .moment false 3 8),
  (9461246041406250, .moment false 4 1),
  (-9461246041406250, .moment false 4 2),
  (9461246041406250, .moment false 4 3),
  (-9461246041406250, .moment false 4 4),
  (9461246041406250, .moment false 4 5),
  (-9461246041406250, .moment false 4 6),
  (9461246041406250, .moment false 4 7),
  (-9461246041406250, .moment false 5 1),
  (9461246041406250, .moment false 5 2),
  (-9461246041406250, .moment false 5 3),
  (9461246041406250, .moment false 5 4),
  (-9457014005156250, .moment false 5 5),
  (9435853823906250, .moment false 5 6),
  (9461246041406250, .moment false 6 1),
  (-9461246041406250, .moment false 6 2),
  (9461246041406250, .moment false 6 3),
  (-9461246041406250, .moment false 6 4),
  (9435853823906250, .moment false 6 5),
  (-120304820260540, .moment false 7 0),
  (-9461246041406250, .moment false 7 1),
  (9461246041406250, .moment false 7 2),
  (-9461246041406250, .moment false 7 3),
  (9461246041406250, .moment false 7 4),
  (9461246041406250, .moment false 8 1),
  (-9461246041406250, .moment false 8 2),
  (9461246041406250, .moment false 8 3),
  (192737240083390625, .moment false 9 1),
  (2203717852612500, .moment false 9 2),
  (354959327625000, .moment true 1 7),
  (-13176036310106250, .moment true 1 8),
  (105805790996456250, .moment true 1 9),
  (1202061929665734375, .moment true 1 10),
  (-709918655250000, .moment true 2 7),
  (16015710931106250, .moment true 2 8),
  (1064877982875000, .moment true 3 7),
  (72244439741250, .moment true 4 4),
  (-361222198706250, .moment true 4 5),
  (1874474656031250, .moment true 4 6),
  (-361222198706250, .moment true 5 4),
  (1861778547281250, .moment true 5 5),
  (1874474656031250, .moment true 6 4),
  (354959327625000, .moment true 7 1),
  (-709918655250000, .moment true 7 2),
  (1064877982875000, .moment true 7 3),
  (-13176036310106250, .moment true 8 1),
  (16015710931106250, .moment true 8 2),
  (105805790996456250, .moment true 9 1),
  (1202061929665734375, .moment true 10 1),
  (12364443867432781250, .zero false 1 4),
  (12364443867432781250, .zero false 4 1),
  (5027929730394484375, .zero false 1 5),
  (5027929730394484375, .zero false 5 1),
  (768056766594840625, .zero false 2 4),
  (768056766594840625, .zero false 4 2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
theorem checkPivot11 : check 11 pivotData11 &&
    pivotData11.all (fun z => allowedPivot 11 z.2) := by decide +kernel

def pivotData12 : Certificate := [
  (541973362915041878369676, .marg false false 0),
  (582836690907984941332500, .marg false true 0),
  (8907712157118298754514, .marg false false 1),
  (8906630521768970001000, .marg false true 1),
  (133642663144930187677500, .zero false 1 1),
  (50744894060619397963500, .zero false 1 2),
  (26306455922772201129000, .zero false 1 3),
  (50744894060619397963500, .zero false 2 1),
  (8825638622831550192500, .zero false 2 2),
  (2285384762307494514000, .zero false 2 3),
  (-348914628815726940, .marg false false 3),
  (26306455922772201129000, .zero false 3 1),
  (2285384762307494514000, .zero false 3 2),
  (61230029485023000000, .zero false 3 3),
  (-372175604070108736, .marg false false 4),
  (-273316459238986103, .marg false false 5),
  (-139565851526290776, .marg false false 6),
  (139565851526290776, .marg false false 8),
  (279131703052581552, .marg false false 9),
  (418697554578872328, .marg false false 10),
  (558263406105163104, .marg false false 11),
  (-2029262879284896120, .marg false false 12),
  (-2727092136916350000, .marg false true 12),
  (2727092136916350000, .zero false 12 12),
  (242008583384104514475500, .marg true false 0),
  (240990915716725310900500, .marg true true 0),
  (2614213540044733614051000, .zero true 0 2),
  (46917777300511766122500, .zero true 1 2),
  (2610651703208906401538500, .zero true 2 0),
  (46917777300511766122500, .zero true 2 1),
  (8827016364256094000, .marg true false 3),
  (8827016364256094000, .marg true true 3),
  (530042356614697500, .marg true false 4),
  (530042356614697500, .marg true true 4),
  (2029262879284896120, .moment false 0 0),
  (139565851526290776, .moment false 1 0),
  (-2727092136916350000, .moment false 1 1),
  (2727092136916350000, .moment false 1 2),
  (-2727092136916350000, .moment false 1 3),
  (2727092136916350000, .moment false 1 4),
  (-2727092136916350000, .moment false 1 5),
  (2727092136916350000, .moment false 1 6),
  (-2727092136916350000, .moment false 1 7),
  (2727092136916350000, .moment false 1 8),
  (-2727092136916350000, .moment false 1 9),
  (207472627498858196750, .moment false 1 10),
  (2727092136916350000, .moment false 2 1),
  (-2727092136916350000, .moment false 2 2),
  (2727092136916350000, .moment false 2 3),
  (-2727092136916350000, .moment false 2 4),
  (2727092136916350000, .moment false 2 5),
  (-2727092136916350000, .moment false 2 6),
  (2727092136916350000, .moment false 2 7),
  (-2727092136916350000, .moment false 2 8),
  (3279218342820131250, .moment false 2 9),
  (-2727092136916350000, .moment false 3 1),
  (2727092136916350000, .moment false 3 2),
  (-2727092136916350000, .moment false 3 3),
  (2727092136916350000, .moment false 3 4),
  (-2727092136916350000, .moment false 3 5),
  (2727092136916350000, .moment false 3 6),
  (-2722346158591710000, .moment false 3 7),
  (2689124310319230000, .moment false 3 8),
  (2727092136916350000, .moment false 4 1),
  (-2727092136916350000, .moment false 4 2),
  (2727092136916350000, .moment false 4 3),
  (-2727092136916350000, .moment false 4 4),
  (2727092136916350000, .moment false 4 5),
  (-2727092136916350000, .moment false 4 6),
  (2708108223617790000, .moment false 4 7),
  (-2727092136916350000, .moment false 5 1),
  (2727092136916350000, .moment false 5 2),
  (-2727092136916350000, .moment false 5 3),
  (2727092136916350000, .moment false 5 4),
  (-2727092136916350000, .moment false 5 5),
  (2727092136916350000, .moment false 5 6),
  (2727092136916350000, .moment false 6 1),
  (-2727092136916350000, .moment false 6 2),
  (2727092136916350000, .moment false 6 3),
  (-2727092136916350000, .moment false 6 4),
  (2727092136916350000, .moment false 6 5),
  (-5815243813595449, .moment false 7 0),
  (-2727092136916350000, .moment false 7 1),
  (2727092136916350000, .moment false 7 2),
  (-2722346158591710000, .moment false 7 3),
  (2708108223617790000, .moment false 7 4),
  (2727092136916350000, .moment false 8 1),
  (-2727092136916350000, .moment false 8 2),
  (2689124310319230000, .moment false 8 3),
  (-2727092136916350000, .moment false 9 1),
  (3279218342820131250, .moment false 9 2),
  (207472627498858196750, .moment false 10 1),
  (-530042356614697500, .moment true 1 8),
  (-4056635154723816500, .moment true 1 9),
  (64418257594899552500, .moment true 1 10),
  (1938390627636342595250, .moment true 1 11),
  (10477186226010000, .moment true 2 6),
  (-73340303582070000, .moment true 2 7),
  (823403570942977500, .moment true 2 8),
  (3176551511738976500, .moment true 2 9),
  (17800831392723557250, .moment true 2 10),
  (-31431558678030000, .moment true 3 6),
  (220020910746210000, .moment true 3 7),
  (-1071285698718175500, .moment true 3 8),
  (4212615534940653750, .moment true 3 9),
  (1026399574494000, .moment true 4 4),
  (-5131997872470000, .moment true 4 5),
  (78259110973470000, .moment true 4 6),
  (-475965806599710000, .moment true 4 7),
  (2575220830527870000, .moment true 4 8),
  (-5131997872470000, .moment true 5 4),
  (81392529960630000, .moment true 5 5),
  (-516147073936830000, .moment true 5 6),
  (2679632353669950000, .moment true 5 7),
  (10477186226010000, .moment true 6 2),
  (-31431558678030000, .moment true 6 3),
  (78259110973470000, .moment true 6 4),
  (-516147073936830000, .moment true 6 5),
  (2719743965382150000, .moment true 6 6),
  (-73340303582070000, .moment true 7 2),
  (220020910746210000, .moment true 7 3),
  (-475965806599710000, .moment true 7 4),
  (2679632353669950000, .moment true 7 5),
  (-530042356614697500, .moment true 8 1),
  (823403570942977500, .moment true 8 2),
  (-1071285698718175500, .moment true 8 3),
  (2575220830527870000, .moment true 8 4),
  (-4056635154723816500, .moment true 9 1),
  (3176551511738976500, .moment true 9 2),
  (4212615534940653750, .moment true 9 3),
  (64418257594899552500, .moment true 10 1),
  (17800831392723557250, .moment true 10 2),
  (1938390627636342595250, .moment true 11 1),
  (14217406104711597600000, .zero false 1 4),
  (14217406104711597600000, .zero false 4 1),
  (5871227358259038640750, .zero false 1 5),
  (5871227358259038640750, .zero false 5 1),
  (801330492806273824000, .zero false 2 4),
  (801330492806273824000, .zero false 4 2)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
theorem checkPivot12 : check 12 pivotData12 &&
    pivotData12.all (fun z => allowedPivot 12 z.2) := by decide +kernel

end JaegerCounting

namespace JaegerMatrix
open JaegerCounting JaegerMoment JaegerPivot Finset

private theorem pivot_zero {n : ℕ} (dim : 7 ≤ n) (A : Mat n) (ha : IsUnit A.det) (no : ¬ Witness A)
    (smaller : ∀ m < n, Good m) (i j : ℕ) (pat : pattern i j) :
    Valid n (W A) (V A) (.zero false i j) := by
  apply zero_valid
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  have pair := (mem_filter.mp hv).2
  change ((JaegerPivotRank.nzSet v).card,(JaegerPivotRank.nzSet (A.mulVec v)).card) = (i,j) at pair
  obtain ⟨h1,h2⟩ := Prod.mk.inj pair
  exact no (JaegerPivotRank.pivot_transfer A ha v (by rwa [h1,h2]) dim smaller)

theorem pivot_complete {n : ℕ} (dim : 7 ≤ n) (smaller : ∀ m < n, Good m)
    (c : Certificate) (checked : check n c && c.all (fun z => allowedPivot n z.2)) : Good n := by
  intro A ha
  by_contra no
  obtain ⟨good,rows⟩ := Bool.and_eq_true_iff.mp checked
  apply impossible (W A) (V A) c good
  intro z hz
  have ok := List.all_eq_true.mp rows z hz
  rcases Bool.or_eq_true_iff.mp (show allowedPivot n z.2 = true from ok) with old | extra
  · exact valid_of_allowed A ha no smaller z.2 old
  · generalize h : z.2 = r at extra ⊢
    cases r with
    | marg _ _ _ => contradiction
    | moment _ _ _ => contradiction
    | zero d i j =>
      cases d with
      | true => contradiction
      | false =>
        rcases of_decide_eq_true extra with ⟨rfl,rfl⟩ | pat
        · exact rectangle A ha no smaller
        · exact pivot_zero dim A ha no smaller i j pat


/-- In dimensions eleven and twelve, balancing the support on a complementary
pair of coordinate bases supplies the extra vanishing rows in the moment certificate. -/
theorem f5_through_twelve (n : ℕ) (hn : n ≤ 12) : Good n := by
  have eleven : Good 11 := pivot_complete (by decide) (fun m hm => f5_through_ten m (by omega))
    _ checkPivot11
  by_cases h : n ≤ 10
  · exact f5_through_ten n h
  rcases (by omega : n=11 ∨ n=12) with rfl|rfl
  · exact eleven
  · apply pivot_complete (by decide) _ _ checkPivot12
    intro m hm
    by_cases h : m ≤ 10
    · exact f5_through_ten m h
    · simpa only [show m=11 by omega] using eleven

end JaegerMatrix

namespace JaegerGraphRanks
open JaegerMatrix JaegerPivotRank JaegerShortening JaegerSubcode JaegerSixPlane JaegerRankCone
open Module Matrix Finset
variable {n : ℕ}

theorem primal_weight (A : Mat n) (x : Fin n → F) : weight (primal A) x =
    (nzSet x).card+(nzSet (A.mulVec x)).card := by
  have setEq : (univ.filter (fun i => primal A i x≠0)) = (nzSet x).disjSum (nzSet (A.mulVec x)) := by
    ext i
    cases i <;> simp only [inl_mem_disjSum,inr_mem_disjSum,nzSet,mem_filter,mem_univ,true_and] <;> rfl
  rw [weight,setEq,card_disjSum]

theorem dual_weight (A : Mat n) (y : Fin n → F) : weight (dual A) y =
    (nzSet (A.vecMul y)).card+(nzSet y).card := by
  have setEq : (univ.filter (fun i => dual A i y≠0)) = (nzSet (A.transpose.mulVec y)).disjSum (nzSet y) := by
    ext i
    cases i <;> simp only [inl_mem_disjSum,inr_mem_disjSum,nzSet,mem_filter,mem_univ,true_and] <;> rfl
  rw [weight,setEq,card_disjSum,mulVec_transpose]

theorem dual_plane_support (A : Mat n) (ha : IsUnit A.det) (no : ¬ Witness A)
    (dist : ∀ y, y≠0 → 5 ≤ weight (dual A) y) (small : Good (n-2))
    (s : Finset (N n)) (dim : rank (dual A) s=2) : 7 ≤ s.card := by
  classical
  by_contra! few
  let U := space (dual A) s
  let E := (Module.finBasisOfFinrankEq F U dim).equivFun.symm
  let y : U := E (Pi.single 0 1)
  let z : U := E (Pi.single 1 1)
  have lin (l m : F) : line y.val z.val l m = ((l • y + m • z : U) : Fin n → F) := rfl
  have indep (l m : F) (non : l≠0 ∨ m≠0) : line y.val z.val l m ≠ 0 := by
    intro bad
    have eqn : l • y + m • z = (0 : U) := Subtype.ext bad
    have pair : l • (Pi.single (0 : Fin 2) (1 : F)) + m • Pi.single 1 1 = 0 := by
      apply E.injective
      simpa only [map_smul,map_add,map_zero] using eqn
    have p := congrFun pair 0
    have q := congrFun pair 1
    simp at p q
    exact non.elim (fun h => h p) (fun h => h q)
  let a := A.transpose.mulVec y.val
  let b := A.transpose.mulVec z.val
  have mix (l m : F) : A.transpose.mulVec (line y.val z.val l m) = line a b l m := by
    change A.transpose.mulVec (l • y.val + m • z.val)=_
    rw [mulVec_add,mulVec_smul,mulVec_smul]
    rfl
  have rel (x w : Fin n → F) : A.transpose.mulVec w ⬝ᵥ x = w ⬝ᵥ A.mulVec x := by
    rw [mulVec_transpose,dotProduct_mulVec]
  apply no
  apply contract_plane A ha a b y.val z.val (fun x => rel x _) (fun x => rel x _) _ indep _ _ small
  · intro l m non h
    apply indep l m non
    apply mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr
      (by rwa [det_transpose] : IsUnit A.transpose.det))
    rwa [mix,mulVec_zero]
  · intro l m non
    have h := dist _ (indep l m non)
    rwa [dual_weight,← mulVec_transpose,mix] at h
  · have sub : used (Sum.elim a y.val) (Sum.elim b z.val) ⊆ s := by
      intro i hi
      by_contra absent
      have one := y.property i absent
      have two := z.property i absent
      have active_i := in_used.mp hi
      cases i <;> exact active_i.elim (fun h => h one) (fun h => h two)
    have cap := card_le_card sub
    rw [used_card] at cap
    omega

theorem bounds13 (A : Mat 13) (ha : IsUnit A.det) (no : ¬ Witness A) :
    (∀ s, need false (rank (primal A) s) ≤ s.card) ∧
    (∀ s, need true (rank (dual A) s) ≤ s.card) := by
  have lower (m : ℕ) (hm : m < 13) : Good m := f5_through_twelve m (by omega)
  have primal_min (x : Fin 13 → F) (hx : x≠0) : 7 ≤ weight (primal A) x := by
    rw [primal_weight]
    by_contra! few
    exact no (six_direction (by decide) A ha x hx (by omega) lower)
  have dual_min (y : Fin 13 → F) (hy : y≠0) : 5 ≤ weight (dual A) y := by
    rw [dual_weight,add_comm]
    exact dual_min_five (m:=12) A ha (by decide) no (lower 12 (by decide)) y hy
  exact ⟨need_support false _ primal_min (plane_nine _ primal_min),
    need_support true _ dual_min (dual_plane_support A ha no dual_min (lower 11 (by decide)))⟩

end JaegerGraphRanks

namespace JaegerRankModel
open JaegerMatrix JaegerRankCone JaegerGraphRanks JaegerShortening JaegerFlow JaegerLayers
open JaegerRankMoment JaegerSubcode Module Finset

private theorem signs : certificate.all (fun z => ok z.2) = true := by decide +kernel

theorem rows (A : M) (b : Bounds A) (r : R) (allowed : ok r=true) : Valid (data A) r := by
  classical
  unfold Valid
  rw [eval_sem _ _ allowed]
  cases r with
  | cap _ => contradiction
  | mass t =>
    have eqn := by_rank (dimD A) t 13 (rd_le A) (fun _ => 1)
    simp only [mul_one,sum_const,smul_eq_mul,mul_one,layer,card_powersetCard,card_univ,sizeN] at eqn
    simp only [inequality,Bool.false_eq_true,if_false,rhs,sem,data]
    exact_mod_cast eqn.symm
  | moment d t =>
    have ht : t ≤ 26 := of_decide_eq_true allowed
    have h := layer_moment A d t ht
    simp only [inequality,Bool.false_eq_true,if_false,rhs,sem,data]
    apply Eq.symm
    apply sub_eq_zero.mpr
    exact_mod_cast h
  | flow t k =>
    have h := transition (dimD A) (grow A) t k
    rw [sizeN] at h
    simp only [inequality,Bool.false_eq_true,if_false,rhs,sem,data]
    by_cases nz : 0 < k
    · rw [if_pos nz] at h ⊢
      have z : ((t:ℤ)+1)*states (dimD A) (t+1) k+edges (dimD A) t k =
          ((26-t : ℕ) : ℤ)*states (dimD A) t k+edges (dimD A) t (k-1) := by exact_mod_cast h
      linear_combination -z
    · rw [if_neg nz,add_zero] at h
      rw [if_neg nz,sub_zero]
      have z : ((t:ℤ)+1)*states (dimD A) (t+1) k+edges (dimD A) t k =
          ((26-t : ℕ) : ℤ)*states (dimD A) t k := by exact_mod_cast h
      linear_combination -z
  | dualActive t k =>
    obtain ⟨ht,_,hk,_⟩ : 0 < t ∧ t ≤ 26 ∧ 0 < k ∧ k ≤ 13 := of_decide_eq_true allowed
    have h := active_in (dimD A) (fun s => active (coords (dual A) s)) (active_subset _)
      (erase_rank _) (need true) (active_need true _ b.2) (t-1) (k-1)
    rw [show t-1+1=t by omega,show k-1+1=k by omega] at h
    simp only [inequality,if_true,rhs,sem,data,sub_nonneg]
    exact_mod_cast h
  | graphActive t k =>
    have h := active_out (dimD A) (dimC A) (fun s => active (coords (primal A) s)) (active_subset _)
      (erase_rank _) 13 (complementary A) (need false) (active_need false _ b.1) t k
    rw [sizeN] at h
    have z : (need false (13+k-t) : ℤ)*states (dimD A) t k + edges (dimD A) t k ≤
        ((26-t : ℕ) : ℤ)*states (dimD A) t k := by exact_mod_cast h
    simp only [inequality,if_true,rhs,sem,data,sub_mul]
    linarith
  | out t k =>
    simp only [inequality,if_true,rhs,sem,data,sub_nonneg]
    exact_mod_cast edge_cap A t k

theorem witness_of_full_word {n : ℕ} (A : Mat n) (win : 0 < words (primal A) (n+n)) : Witness A := by
  change 0 < (univ.filter (fun x : Fin n → F => weight (primal A) x=n+n)).card at win
  obtain ⟨x,hx⟩ := card_pos.mp win
  have w : weight (primal A) x=n+n := (mem_filter.mp hx).2
  rw [primal_weight] at w
  have all (v : Fin n → F) : (JaegerPivotRank.nzSet v).card ≤ n := by
    simpa only [Fintype.card_fin] using card_le_univ (JaegerPivotRank.nzSet v)
  have full (v : Fin n → F) (h : (JaegerPivotRank.nzSet v).card=n) : ∀ i,v i≠0 := by
    have eqn : JaegerPivotRank.nzSet v=univ := eq_of_subset_of_card_le (subset_univ _) (by simp [h])
    intro i
    exact (mem_filter.mp (show i∈JaegerPivotRank.nzSet v by rw [eqn]; exact mem_univ _)).2
  have l := all x
  have r := all (A.mulVec x)
  exact ⟨x,A.mulVec x,full x (by omega),full _ (by omega),rfl⟩

theorem through_thirteen (n : ℕ) (hn : n ≤ 13) : Good n := by
  by_cases old : n ≤ 12
  · exact f5_through_twelve n old
  have eqn : n=13 := by omega
  subst n
  intro A ha
  by_contra no
  have bounds := bounds13 A ha no
  have win := weight_full (data A) (fun z hz => rows A bounds z.2 (List.all_eq_true.mp signs z hz))
    (fun i _ => bounded A bounds i)
  exact no (witness_of_full_word A win)

end JaegerRankModel

theorem OMA.solution : OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro A ha _ _ _
  exact JaegerRankModel.through_thirteen 13 (by decide) A ha
