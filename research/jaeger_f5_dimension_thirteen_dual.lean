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
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Module
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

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
    (smaller : ∀ m < n, Good m) (i j : ℕ) (pos : 0 < i+j) (low : i+j<5) :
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

theorem four_row_generic {m : ℕ} (A B : Mat (m+1)) (ab : A*B=1) (ba : B*A=1) (no : ¬ Witness A) (r : Fin (m+1)) (hm : 0<m) (small : Good m) :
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
    (no : ¬ Witness A) (hm : 0<m) (small : Good m) (y : Fin (m+1) → F)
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

theorem dual_min_five {m : ℕ} (A : Mat (m+1)) (ha : IsUnit A.det) (hm : 0<m)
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

namespace JaegerCounting
def countAllowed (n : ℕ) (r : Rule) : Bool := allowed n r ||
  match r with
  | .zero false i j => decide (0 < i ∧ i+j ≤ 6)
  | _ => false
def sevenScore (p : ℕ × ℕ) : ℤ := if p.1+p.2 = 7 then 1 else 0
def countCert : Certificate := [
  (-613890735300286391051309916222000162908067182333881, .marg false false 0),
  (-1956151041119192427820132147026926262577549640, .marg false false 1),
  (-1969684779205190927741272650767600460567198619, .marg false true 1),
  (-94486856073112051872659781294949610256544578902548, .zero false 1 0),
  (-28993060600402032079755240226210975815289224653, .zero false 1 1),
  (-12570960620572133404563726499811754866982609750, .zero false 1 2),
  (-6584870737744253721455298837190354900749119047, .zero false 1 3),
  (-5291135463021708627811347154559, .marg false false 2),
  (-5043733072598186671849940236157, .marg false true 2),
  (-7907659650377876567169601011888743930811174354444, .zero false 2 0),
  (-12570960620570283940576559147942983804493182715, .zero false 2 1),
  (-3474236599006271899132796420833870304592485341, .zero false 2 2),
  (-1073023163862290537548054901809783318024639545, .zero false 2 3),
  (-5619991519300958506041757406532, .marg false false 3),
  (-2137503266041952164528776470884, .marg false true 3),
  (-37790899979073146343529156682465612676897309184, .zero false 3 0),
  (-6584870737743210968786469989524416351125555619, .zero false 3 1),
  (-1073023163862719488327473041949238910959735884, .zero false 3 2),
  (-56595445104376836187949069809732211236278164, .zero false 3 3),
  (-1890479176383190508866026670386, .marg false false 4),
  (-246067965196524066153045049624524268615642, .marg false true 4),
  (-39773712698424534004149188845195252830916954290, .zero false 4 0),
  (-18576668927985788334565599728, .marg false false 5),
  (-246067965196451887728198924900141159811063, .marg false true 5),
  (-39788887620831598964007342021919484203519288700, .zero false 5 0),
  (-66390350922798544982865278940, .marg false false 6),
  (-246067965196460835760912468599435074228381, .marg false true 6),
  (-37627277506481557664885796498498025401661408021, .zero false 6 0),
  (-9617420137538952818205143728, .marg false false 7),
  (-246067965196443859253049659544505776865278, .marg false true 7),
  (-32585325062029316892339639902200222907807253644, .zero false 7 0),
  (-2232224211135118494986919319, .marg false false 8),
  (-246067965196437053618814969645098876425158, .marg false true 8),
  (-28121837450616285480031382612837064252211769123, .zero false 8 0),
  (-1108630971440769248943268390, .marg false false 9),
  (-246067965196437116674493056206055104840049, .marg false true 9),
  (-21780975710251811451566459966272030404571858397, .zero false 9 0),
  (-729085786915713520871806065, .marg false false 10),
  (-246067965196437021269659240473871008603723, .marg false true 10),
  (-15158704620237441932677165114664584538490856919, .zero false 10 0),
  (-279358462078587411644756498, .marg false false 11),
  (-246067965196437029356948172766677975559082, .marg false true 11),
  (-8887288204263550720888626309555646533884983878, .zero false 11 0),
  (-243706821704212452283488798, .marg false false 12),
  (-246067965196437018236925890864068395995463, .marg false true 12),
  (-3631155554492495650933771893959237505357472914, .zero false 12 0),
  (246067965196437018236925890864068395995463, .marg false false 13),
  (-121803642772236342824741901662395531065368087, .zero false 13 0),
  (-246067965196437018236925890864068395995463, .zero false 13 13),
  (268016132594807816551075294023576134350133986017769, .marg true false 0),
  (-264210389234006472767373817319277136813297376629853, .zero true 0 1),
  (-269057799350501304520098719268025848214108206422611, .zero true 0 2),
  (-267818082399541434564980439771332259199324158089666, .zero true 0 3),
  (-268104591633128755994895895852634836585164588263706, .zero true 0 4),
  (-268013323460008222727924436087206960348968859271330, .zero true 0 5),
  (-268020479318444091145120800276577626210467163235318, .zero true 0 6),
  (-268006916500570412535425066439091837781958025141023, .zero true 0 7),
  (-268002321990948426712244073927794646951184082400277, .zero true 0 8),
  (-267999184825718425972858560724794186476155866228219, .zero true 0 9),
  (-267999302053936904715668155661226621780782816060865, .zero true 0 10),
  (-268002154147119263391492183188404794293927397872562, .zero true 0 11),
  (-268007808128571032596014803324707294579089310267595, .zero true 0 12),
  (-268016189165869805992635974689619615674002022287973, .zero true 0 13),
  (-74761224858740241835256676158532, .marg true true 1),
  (-13402353563141561756967200414790741846763040907, .zero true 1 2),
  (-16364314832416370338618295276179336584531344, .marg true false 2),
  (-24342285112976402280592899329255884274458274, .marg true true 2),
  (-1039918467370739002842622020537411529395917663600, .zero true 2 0),
  (-13402353563140833067182744248561492932568354231, .zero true 2 1),
  (-1142371251969732388734184762, .marg true false 3),
  (-7252700255041537892696195340089629434686633, .marg true true 3),
  (5802160204045288377167382170811654433966969, .marg true false 4),
  (-11988289026033436369453982, .marg true true 4),
  (-88033365311129169889396729842014166246658369774, .zero true 4 0),
  (4512791269812976823407909062909123705861555, .marg true false 5),
  (-28741373237667159770254553681, .marg true true 5),
  (3384593452359749831538232270773981589628045, .marg true false 6),
  (-4484696556138683324133682911, .marg true true 6),
  (-4505462043816752355427093569917843961142699746, .zero true 6 0),
  (2417566751685536824739896334134615384615380, .marg true false 7),
  (1611711167790357883159930889423076923076920, .marg true false 8),
  (967026700674214653544355327527240648136272, .marg true false 9),
  (483513350337107326772177663763620324068136, .marg true false 10),
  (161171116779035788315993088942307692307692, .marg true false 11),
  (-246067965196437023598798452974199415086866, .moment false 0 10),
  (2460679651964370443022581196437852504925850, .moment false 0 11),
  (246067965196437017452081985022189349112426, .moment false 1 1),
  (-246067965196436961021649061575443786982249, .moment false 1 2),
  (246067965196437095685182174346086605701990, .moment false 1 3),
  (-246067965196437769002847738199300699300699, .moment false 1 4),
  (246067965196439621517059871552059052059052, .moment false 1 5),
  (-246067965196443277699894560522688574446387, .moment false 1 6),
  (246067965196448075034585230913394060366717, .moment false 1 7),
  (-246067965196450132477367130378094771710494, .moment false 1 8),
  (246067965196444408384838489571002998737374, .moment false 1 9),
  (-698546847182930102965153812372184299922490, .moment false 1 10),
  (-48501678426601324168154383664364581341510052, .moment false 1 11),
  (572164021149712690809489383051792780558268229, .moment false 1 12),
  (-246067965196436961021649061575443786982249, .moment false 2 1),
  (246067965196437082993678557567107371794872, .moment false 2 2),
  (-246067965196437682166244044448390151515152, .moment false 2 3),
  (246067965196439635989827153843877476689977, .moment false 2 4),
  (-246067965196444764173700845911539270914271, .moment false 2 5),
  (246067965196456016750262827800364421458171, .moment false 2 6),
  (-246067965196478490459576922313052073794261, .moment false 2 7),
  (246067965196527806494854541964980311843105, .moment false 2 8),
  (-259449216746851602046303277388041391795054, .moment false 2 9),
  (1102018869856189242122157005753828373266545, .moment false 2 10),
  (-6247234241323013483110761285123430487715003, .moment false 2 11),
  (246067965196437095685182174346086605701990, .moment false 3 1),
  (-246067965196437682166244044448390151515152, .moment false 3 2),
  (246067965196439663619655601855530832803560, .moment false 3 3),
  (-246067965196451347089970761068949989404535, .moment false 3 4),
  (246067965196488081604745450848078688987780, .moment false 3 5),
  (-246067965196571291793455400229123484627746, .moment false 3 6),
  (246067965196735207336618994873531588952399, .moment false 3 7),
  (-246067965197063849358998502106414863594817, .moment false 3 8),
  (258679401487396007046747384051477672471547, .moment false 3 9),
  (-1181160849607753671652399706882196706491750, .moment false 3 10),
  (-246067965196437769002847738199300699300699, .moment false 4 1),
  (246067965196439462316619766342056381118881, .moment false 4 2),
  (-246067965196443729151555809284524660945115, .moment false 4 3),
  (246067965196478463793033309648743775164230, .moment false 4 4),
  (-246067965196594094625088238418039110510701, .moment false 4 5),
  (246067965196857540105442092387851554222293, .moment false 4 6),
  (-246067965197360465097446720321457107345779, .moment false 4 7),
  (246067965198301410759998157120912767618395, .moment false 4 8),
  (-216226201057502149517259560835548055358541, .moment false 4 9),
  (246067965196439621517059871552059052059052, .moment false 5 1),
  (-246067965196443316896972616729696807821808, .moment false 5 2),
  (246067965196449136703694920136681500317864, .moment false 5 3),
  (-246067965196518178382162034970484455569683, .moment false 5 4),
  (246067965196756125660713684535197393270310, .moment false 5 5),
  (-246067965197283753508215153103077297413235, .moment false 5 6),
  (246067965198200698616136470962921310821701, .moment false 5 7),
  (-252951940210884292196306122135403544985047, .moment false 5 8),
  (-246067965196443277699894560522688574446387, .moment false 6 1),
  (246067965196449684914576825129803645428645, .moment false 6 2),
  (-246067965196451110262869778111921222716677, .moment false 6 3),
  (246067965196554681003733678937522487771067, .moment false 6 4),
  (-246067965196921321871813229407957877806511, .moment false 6 5),
  (244871994395744302103473394588157013579682, .moment false 6 6),
  (-237696169585173668533064268961392775021925, .moment false 6 7),
  (246067965196448075034585230913394060366717, .moment false 7 1),
  (-246067965196458461183427322028625129211067, .moment false 7 2),
  (246067965196439173460390298587573229130402, .moment false 7 3),
  (-246067965196554458354247155246677455844936, .moment false 7 4),
  (246067965196980938581535393157774368101517, .moment false 7 5),
  (-237696169584215026052701805751358192001503, .moment false 7 6),
  (-246067965196450132477367130378094771710494, .moment false 8 1),
  (246067965196473089419889404091192993475708, .moment false 8 2),
  (-246067965196398195308810402477801277350727, .moment false 8 3),
  (246067965196464615592435739404327637321717, .moment false 8 4),
  (-252951940208053759007524911745353722536747, .moment false 8 5),
  (246067965196444408384838489571002998737374, .moment false 9 1),
  (-259449216747637074743288988138968016439940, .moment false 9 2),
  (258679401487778014736965458116230254305649, .moment false 9 3),
  (-216226201055334509120707636152630125408446, .moment false 9 4),
  (-698546847178181093698509942766252931181367, .moment false 10 1),
  (1102018869858678294857122690041304190397818, .moment false 10 2),
  (-1181160849617999500152651656585080884494392, .moment false 10 3),
  (-48501678426647858920377963559055106067435169, .moment false 11 1),
  (-6247234241272790202512967537020469878936981, .moment false 11 2),
  (572164021150154138257885978628809635455791767, .moment false 12 1),
  (-39155962962950871701314940429187691665566, .moment true 1 9),
  (5212562640254526632924245058239756764231862, .moment true 1 10),
  (-30842325966861097128515154566172953252192144, .moment true 1 11),
  (-161171116779035788315993088942307692307692, .moment true 2 0),
  (-188582096005309129584337103868, .moment true 2 8),
  (78311925927598994254966689058070786719926, .moment true 2 9),
  (-3172425025476002026323164670663743215470510, .moment true 2 10),
  (-407278657600295810066150406320060971183, .moment true 3 7),
  (3258229261368113055346303510926809355085, .moment true 3 8),
  (-132129920567555007301537721176609579028236, .moment true 3 9),
  (-723917764057501751977363924332794062270, .moment true 4 6),
  (6696538978803694999336084841570376238345, .moment true 4 7),
  (-33302614437951003254365276315582686437064, .moment true 4 8),
  (-438209618310605208801633392057095250760, .moment true 5 5),
  (6248846530151139530870649549696180555556, .moment true 5 6),
  (-50776926562124566575215598271628545066045, .moment true 5 7),
  (-723917764043163092923506872292047268743, .moment true 6 4),
  (6248846530079446302521637959535552318527, .moment true 6 5),
  (-37493079180692033546305751455506337365163, .moment true 6 6),
  (-407278657684658518466921897343818683721, .moment true 7 3),
  (6696538979040775403114922079212698109182, .moment true 7 4),
  (-50776926562512650626282912250381465774532, .moment true 7 5),
  (3258229261477268147735375178750549469766, .moment true 8 3),
  (-33302614439117633347791790015700258019365, .moment true 8 4),
  (-39155962963032766858464676420773844804149, .moment true 9 1),
  (78311925926065535925298383952970178718241, .moment true 9 2),
  (-132129920565746051923825950964052747718491, .moment true 9 3),
  (5212562640266271357775024314235140393663953, .moment true 10 1),
  (-3172425025475932241861781549713087341261169, .moment true 10 2),
  (886441142284696822683506466907998308157310, .moment true 11 0),
  (-30842325966983548982921251831771610500095608, .moment true 11 1),
  (-4075583147153584352234459818971753981873307428, .zero false 1 4),
  (-4075583147152728510043067331625038282280877665, .zero false 4 1),
  (-2318620767256873455600107739681016108842350326, .zero false 1 5),
  (-2318620767256598926106949222033361726099214605, .zero false 5 1),
  (-517599161999086879300259331637051188802407816, .zero false 2 4),
  (-517599161999223430569941918674354961876744623, .zero false 4 2)]
def countScale : ℤ := 1000000000000000000000000000000000000000000000
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
theorem checkCount :
    84 * countScale < total 13 countCert ∧ 0 < countScale ∧
    (∀ p ∈ grid 13, combined 13 countCert false p ≤ countScale * sevenScore p ∧
       combined 13 countCert true p ≤ 0) ∧
    countCert.all (fun z => countAllowed 13 z.2) = true := by decide +kernel
end JaegerCounting

namespace JaegerCounting
def dualAllowed (n : ℕ) (r : Rule) : Bool := countAllowed n r ||
  match r with
  | .zero true i j => decide (0 < j ∧ i+j < 5)
  | _ => false
def dualFiveTest (b : Bool) (p : ℕ × ℕ) : Prop :=
  p.1+p.2=5 ∧ (b=false ∨ min p.1 p.2=2)
instance (b p) : Decidable (dualFiveTest b p) := by unfold dualFiveTest; infer_instance
def dualScore (b : Bool) (p : ℕ × ℕ) : ℤ := if dualFiveTest b p then 1 else 0

def dualAllCert : Certificate := [
  (-338817867177940829487669417749740778700116067720, .marg false false 0),
  (-2406485441361590405816829073815964735471285306, .marg false false 1),
  (-2424442167715791744640211566022315102480307288, .marg false true 1),
  (-159097636730117962892972736597666597016889889508, .zero false 1 0),
  (-41040721590620737532324038415938442507355306998, .zero false 1 1),
  (-14906491000421696609101704265754620883436827005, .zero false 1 2),
  (-7142048951639085432504561529730854480530860915, .zero false 1 3),
  (-3651521510805575149333395587492, .marg false true 2),
  (-101339953287661419324161828177940157521267689545, .zero false 2 0),
  (-14906491000432433915393995493603817391350319515, .zero false 2 1),
  (-2692008610048015251097483850842267822430758992, .zero false 2 2),
  (-669005419015370564252009776869163989748242759, .zero false 2 3),
  (-105588139430415951226541021, .marg false false 3),
  (-354716634788298961121682958348, .marg false true 3),
  (-76388421278042584729341961911875243671858501301, .zero false 3 0),
  (-7142048951644946009617273990246907373324644141, .zero false 3 1),
  (-669005419016110896663500144338633794485950261, .zero false 3 2),
  (-19012877400875858823470456940618616934159010, .zero false 3 3),
  (-19087011481337233278277121380, .marg false false 4),
  (-326485933732017645289243441568222086774048, .marg false true 4),
  (-60752017728587081051385151494755682808758243921, .zero false 4 0),
  (-616514991383681536643623314664, .marg false false 5),
  (-326485933731930153002160748023525449410677, .marg false true 5),
  (-48720528268804622689506192821918854788418526640, .zero false 5 0),
  (-57527524256604311798082621771, .marg false false 6),
  (-326485933731886318444118135436417534812805, .marg false true 6),
  (-38975312621142546408009824304306922883508892057, .zero false 6 0),
  (-5604966027159213705223688762, .marg false false 7),
  (-326485933731880706200672145215033905329237, .marg false true 7),
  (-30845330149059445818621453028422351871854563167, .zero false 7 0),
  (-937160349373994018062101962, .marg false false 8),
  (-326485933731877645680773745197056732939166, .marg false true 8),
  (-23914116308500946326680254395324249965294966455, .zero false 8 0),
  (-1418899517159866836808302914, .marg false false 9),
  (-326485933731877599213542257518791710924150, .marg false true 9),
  (-17898439343000573184155608515104197663176635768, .zero false 9 0),
  (-891535357686925642658629745, .marg false false 10),
  (-326485933731877460854238929673524612521792, .marg false true 10),
  (-12619468538309758618972288911732375634598851436, .zero false 10 0),
  (-334184785961242823610186362, .marg false false 11),
  (-326485933731877452766949997380717645566433, .marg false true 11),
  (-7961239660049659355030084778495298446642310443, .zero false 11 0),
  (-264715151115377578130888644, .marg false false 12),
  (-326485933731877497247039124991155963820907, .marg false true 12),
  (-3828580833408179511013989552426138446066260938, .zero false 12 0),
  (326485933731877452766949997380717645566433, .marg false false 13),
  (-161610537197279338472010151005447252641599231, .zero false 13 0),
  (-326485933731877452766949997380717645566433, .zero false 13 13),
  (355896650067297480953824328684300757255159270351628, .marg true false 0),
  (-350731944329411476313834430511932468489008068332755, .zero true 0 1),
  (-357191140071038636170095154615426441994643309541896, .zero true 0 2),
  (-355567015694250087533596238605419571753321129127504, .zero true 0 3),
  (-355966598947840922624402803159142056546652126080403, .zero true 0 4),
  (-355860919279870287462601314245208185698852184381663, .zero true 0 5),
  (-355884920329565580273471635989000204860357377665415, .zero true 0 6),
  (-355877589295034862673104889141191984334680679794627, .zero true 0 7),
  (-355879371906543508254258694518509782253581609049626, .zero true 0 8),
  (-355880347720651819056324140866860695138459224721353, .zero true 0 9),
  (-355882937721416115046507117519078782672326867381850, .zero true 0 10),
  (-355886478216448418585731435047914960346488615450232, .zero true 0 11),
  (-355891077326425554684918234933941257334058962154924, .zero true 0 12),
  (-355896650067297480953824328684300757255159270351628, .zero true 0 13),
  (-133740362526547039378532320095579, .marg true false 1),
  (-164367236440969493889610085020744, .marg true true 1),
  (-20081655542637874741480294122754137758804897309, .zero true 1 2),
  (-1292245412946747381423251446173074961101301452455, .zero true 2 0),
  (-20081655542638855127542082815018907343610764835, .zero true 2 1),
  (-2554389960115208231991579987386239970101080, .marg true false 3),
  (-2554389960116694429021349500396083402359866, .marg true true 3),
  (-159455617629457490870460427565842981883998, .marg true false 4),
  (-159455617629515401800570816198763242055496, .marg true true 4),
  (-69459151642837482402977748292106228520271979151, .zero true 4 0),
  (-5822876795018450265092769281, .marg true false 5),
  (-3693665461221938792845075726, .marg true true 5),
  (-836375316351656167687298804, .marg true false 6),
  (-493227273049866562388111384, .marg true true 6),
  (-1144336679757737107993357, .marg true false 7),
  (-180684738909116385472644, .marg true true 7),
  (-1, .marg true false 8),
  (-2, .marg true true 8),
  (-326485933731877484145631054676808677353225, .moment false 0 10),
  (3264859337318774634421713880072228419475066, .moment false 0 11),
  (326485933731877422897068001109467455621302, .moment false 1 1),
  (-326485933731877357061562923754930966469428, .moment false 1 2),
  (326485933731877528062874812987493275954814, .moment false 1 3),
  (-326485933731878397764859499631228146853147, .moment false 1 4),
  (326485933731880846557083663406905594405594, .moment false 1 5),
  (-326485933731885723879657795749714695027195, .moment false 1 6),
  (326485933731892049254286975968570817203630, .moment false 1 7),
  (-326485933731894803279757546007679522083819, .moment false 1 8),
  (326485933731887241824195020497076809637845, .moment false 1 9),
  (-326485933731890651545979056533399995390352, .moment false 1 10),
  (326485933732072914453154582232301989635388, .moment false 1 11),
  (281773266538931302158324307618805995354285607, .moment false 1 12),
  (-326485933731877357061562923754930966469428, .moment false 2 1),
  (326485933731877523609715649205395299145299, .moment false 2 2),
  (-326485933731878299350041980046862859362859, .moment false 2 3),
  (326485933731880889975385510282360868298368, .moment false 2 4),
  (-326485933731887291762780044030044030044030, .moment false 2 5),
  (326485933731899420243278589621630087938682, .moment false 2 6),
  (-326485933731918870716421178607515124849109, .moment false 2 7),
  (326485933731955072825429478315153745451597, .moment false 2 8),
  (-326485933732050669965973390206960901884303, .moment false 2 9),
  (323145828998090296348850582903591161933905, .moment false 2 10),
  (-18847187619528349577913295243169877912614729, .moment false 2 11),
  (326485933731877528062874812987493275954814, .moment false 3 1),
  (-326485933731878299350041980046862859362859, .moment false 3 2),
  (326485933731880888659679393710377375150102, .moment false 3 3),
  (-326485933731896413991854943115596524687434, .moment false 3 4),
  (326485933731944766191638963508969723458360, .moment false 3 5),
  (-326485933732051017683715379750938278104471, .moment false 3 6),
  (326485933732247793574509161724151819810556, .moment false 3 7),
  (-326485933732607556965759313460559548760898, .moment false 3 8),
  (326485933733314166223433479469880264863175, .moment false 3 9),
  (-316465619531985013158133886901871871921297, .moment false 3 10),
  (-326485933731878397764859499631228146853147, .moment false 4 1),
  (326485933731880672883876275905084498834499, .moment false 4 2),
  (-326485933731886348840063167441873940453486, .moment false 4 3),
  (326485933731932411711204352583969061241789, .moment false 4 4),
  (-326485933732085809887335480139435217560218, .moment false 4 5),
  (326485933732432819152418112210856240508229, .moment false 4 6),
  (-326485933733074471110721806308010836819431, .moment false 4 7),
  (326485933734198144798458366014806845037558, .moment false 4 8),
  (-326485933736272024155575102874329992822119, .moment false 4 9),
  (326485933731880846557083663406905594405594, .moment false 5 1),
  (-326485933731885796243494207208806818181818, .moment false 5 2),
  (326485933731893519438398484751911598502508, .moment false 5 3),
  (-326485933731988579205320810559291560712015, .moment false 5 4),
  (326485933732323314028757589834707754629630, .moment false 5 5),
  (-326485933733088712356801293607018704674955, .moment false 5 6),
  (326485933734467986461974171257999993351556, .moment false 5 7),
  (-326485933736719905932518178370926923885094, .moment false 5 8),
  (-326485933731885723879657795749714695027195, .moment false 6 1),
  (326485933731894219092536515999383736200142, .moment false 6 2),
  (-326485933731896093288489028694620069797627, .moment false 6 3),
  (326485933732054265833190666835186987885852, .moment false 6 4),
  (-326485933732654435114587211633586908245111, .moment false 6 5),
  (326485933734012010837264688976439006956585, .moment false 6 6),
  (-326761568494751810468170552650227347149649, .moment false 6 7),
  (326485933731892049254286975968570817203630, .moment false 7 1),
  (-326485933731905867839565994551899245502761, .moment false 7 2),
  (326485933731880247546631965888956495091083, .moment false 7 3),
  (-326485933732105797166615734487781912098318, .moment false 7 4),
  (326485933733046957777086199465693179072085, .moment false 7 5),
  (-326761568493491988516136512582630341381257, .moment false 7 6),
  (-326485933731894803279757546007679522083819, .moment false 8 1),
  (326485933731925291391638489989014891358641, .moment false 8 2),
  (-326485933731825897577168103680206327467514, .moment false 8 3),
  (326485933732121457657859216060976114610758, .moment false 8 4),
  (-326485933733525342388370426353108740142838, .moment false 8 5),
  (326485933731887241824195020497076809637845, .moment false 9 1),
  (-326485933731978721302939780062265699930495, .moment false 9 2),
  (326485933731711171371996000923830514541241, .moment false 9 3),
  (-326485933732129202723532613978420064483449, .moment false 9 4),
  (-326485933731890651545979056533399995390352, .moment false 10 1),
  (323145828998111441482323474773924389641324, .moment false 10 2),
  (-316465619529376678381365034280586539078055, .moment false 10 3),
  (326485933732072914453154582232301989635388, .moment false 11 1),
  (-18847187619536061202569936330501849834735577, .moment false 11 2),
  (281773266539043212639206523398080697426429162, .moment false 12 1),
  (159455617629464541096240282058715820312500, .moment true 1 9),
  (959833783821272130159480445139057986386172, .moment true 1 10),
  (-29464251739725980849996711711436162739644795, .moment true 1 11),
  (-197491904811834633243865561684821745609, .moment true 2 6),
  (1382443333682842332804650381515115807146, .moment true 2 7),
  (-5529773334731368857996666287898501276454, .moment true 2 8),
  (-142866297625270470329376716215942104194362, .moment true 2 9),
  (-1001307083831757284992949048631767385582083, .moment true 2 10),
  (-47828610480179399935989922543168867881, .moment true 3 5),
  (879447377316580196959517505147526676291, .moment true 3 6),
  (-5151730821132294012182565524246831259216, .moment true 3 7),
  (19267722191084155447793965791108734577695, .moment true 3 8),
  (-61289061065603741220041887529819052275135, .moment true 3 9),
  (191314441920717599743959690172675471526, .moment true 4 5),
  (-2332838080395312807690137741364790758878, .moment true 4 6),
  (12312263282432120876017551034282058070510, .moment true 4 7),
  (-64604606096048104526534197038025712580537, .moment true 4 8),
  (-47828610482431422400021787551008999040, .moment true 5 3),
  (191314441929725689600087150204035996161, .moment true 5 4),
  (-2171896554692185901050407384473775464986, .moment true 5 5),
  (13093153956974202359998075263051287678973, .moment true 5 6),
  (-65100762231471073467311801416220170797808, .moment true 5 7),
  (-197491904815384144787570951051568157529, .moment true 6 2),
  (879447377340740878420474123902565730513, .moment true 6 3),
  (-2332838080470658825641209698417239449510, .moment true 6 4),
  (13093153957099782001075236673368687643285, .moment true 6 5),
  (-66068964071246165997246873695996720937212, .moment true 6 6),
  (1382443333707689008254975154714733081013, .moment true 7 2),
  (-5151730821254127150418426858451234366762, .moment true 7 3),
  (12312263282770370450887084441446202062505, .moment true 7 4),
  (-65100762232195048344802561697069105211195, .moment true 7 5),
  (-5529773334830755717538610460084291022630, .moment true 8 2),
  (19267722191508431894869858225529501275240, .moment true 8 3),
  (-64604606097349109931987713811922607946930, .moment true 8 4),
  (159455617629426839820141147853981735359909, .moment true 9 1),
  (-142866297624934577399744668855348481813326, .moment true 9 2),
  (-61289061066960131516991573729096239061269, .moment true 9 3),
  (959833783819927763428101055584587417282425, .moment true 10 1),
  (-1001307083831158154474808519710471857955684, .moment true 10 2),
  (-29464251739714121908299643372669642343943491, .moment true 11 1),
  (-3587485079391573581655885278495709069841194366, .zero false 1 4),
  (-3587485079393463007975664391354343063274922930, .zero false 4 1),
  (-1375706815694784072127574756272178766278311279, .zero false 1 5),
  (-1375706815695054412107251944033788220990069002, .zero false 5 1),
  (-221611476859094203472255308658633136257083557, .zero false 2 4),
  (-221611476859332914914888831250814370877886169, .zero false 4 2)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
theorem checkDualAll :
    438 * countScale < total 13 dualAllCert ∧ 0 < countScale ∧
    (∀ p ∈ grid 13, combined 13 dualAllCert false p ≤ 0 ∧
       combined 13 dualAllCert true p ≤ countScale * dualScore false p) ∧
    dualAllCert.all (fun z => dualAllowed 13 z.2) = true := by decide +kernel

def dualBalancedCert : Certificate := [
  (-376373422733496744262052496467056969101829121061, .marg false false 0),
  (-3184263219139396028367627877742052078247070312, .marg false false 1),
  (-3202219945493556556531315430860803693503287806, .marg false true 1),
  (-177097636730117697805875164560289560482066985341, .zero false 1 0),
  (-42151832701731859180115889217424104784283548431, .zero false 1 1),
  (-15350935444866156964845017867998099365022989864, .zero false 1 2),
  (-7475382284972430699312046731413463341720483059, .zero false 1 3),
  (-3651521510805575149333395587492, .marg false true 2),
  (-117228842176550043338508664273926424452165720127, .zero false 2 0),
  (-15350935444876870859665118025879633196149717300, .zero false 2 1),
  (-2692008610048015251097483850842267822430758992, .zero false 2 2),
  (-669005419015370564252009776869163989748242759, .zero false 2 3),
  (-105588139430415951226541021, .marg false false 3),
  (-354716634788298961121682958348, .marg false true 3),
  (-90832865722486788378748176544590031790856710921, .zero false 3 0),
  (-7475382284978273695046810256117224807977901852, .zero false 3 1),
  (-669005419016110896663500144338633794485950261, .zero false 3 2),
  (-19012877400875858823470456940618616934159010, .zero false 3 3),
  (-19087011481337233278277121380, .marg false false 4),
  (-326485933732017645289243441568222086774048, .marg false true 4),
  (-73752017728586864335850744664198992115856632579, .zero false 4 0),
  (-616514991383681536643623314664, .marg false false 5),
  (-326485933731930153002160748023525449410677, .marg false true 5),
  (-60276083824359985609031164528090685283617094336, .zero false 5 0),
  (-57527524256604311798082621771, .marg false false 6),
  (-326485933731886318444118135436417534812805, .marg false true 6),
  (-49086423732253488962594174547207274566807638791, .zero false 6 0),
  (-5604966027159213705223688762, .marg false false 7),
  (-326485933731880706200672145215033905329237, .marg false true 7),
  (-39511996815725968008265181808051224743253488939, .zero false 7 0),
  (-937160349373994018062101962, .marg false false 8),
  (-326485933731877645680773745197056732939166, .marg false true 8),
  (-31136338530723048151383361711681644024794071265, .zero false 8 0),
  (-1418899517159866836808302914, .marg false false 9),
  (-326485933731877599213542257518791710924150, .marg false true 9),
  (-23676217120778254643918094368190112910775919616, .zero false 9 0),
  (-891535357686925642658629745, .marg false false 10),
  (-326485933731877460854238929673524612521792, .marg false true 10),
  (-16952801871643019713794153301546812070298314322, .zero false 10 0),
  (-334184785961242823610186362, .marg false false 11),
  (-326485933731877452766949997380717645566433, .marg false true 11),
  (-10850128548938500084911327705038256070441952367, .zero false 11 0),
  (-264715151115377578130888644, .marg false false 12),
  (-326485933731877497247039124991155963820907, .marg false true 12),
  (-5273025277852599875954611015697617257966081900, .zero false 12 0),
  (326485933731877452766949997380717645566433, .marg false false 13),
  (-161610537197279338472010151005447252641599231, .zero false 13 0),
  (-326485933731877452766949997380717645566433, .zero false 13 13),
  (355934205622853036868598711763018073445560983404969, .marg true false 0),
  (-350750722107189254723873782819488283455185397371692, .zero true 0 1),
  (-357212806737705303460855190858047771918114124564655, .zero true 0 2),
  (-355590126805361199244721215469504173155603843971225, .zero true 0 3),
  (-355991154503396478755892720644689929427746740745086, .zero true 0 4),
  (-355887919279870288014456172352219330058758698867308, .zero true 0 5),
  (-355912364774010025245691434717474620699075791972022, .zero true 0 6),
  (-355906478183923752065689628491129671652210993922196, .zero true 0 7),
  (-355909705239876842067208374489910741049923822998157, .zero true 0 8),
  (-355912125498429597289638761459724925413613338490846, .zero true 0 9),
  (-355916159943638337700186678733406284426292880972305, .zero true 0 10),
  (-355921144883115085659775936883705733579266528861649, .zero true 0 11),
  (-355927188437536666179327677391195302045648775387303, .zero true 0 12),
  (-355934205622853036868598711763018073445560983404969, .zero true 0 13),
  (-150410788250149389893201004834913, .marg true false 1),
  (-128566813985364446063026516154309, .marg true true 1),
  (-18859433320415672894222845192293655687197356495, .zero true 1 2),
  (-1276356524057857923705427984892870605384596130210, .zero true 2 0),
  (-18859433320416589149247970408849341519248816970, .zero true 2 1),
  (-2554389960115208231991579987386239970101080, .marg true false 3),
  (-2554389960116694429021349500396083402359866, .marg true true 3),
  (-159455617629457490870460427565842981883998, .marg true false 4),
  (-159455617629515401800570816198763242055496, .marg true true 4),
  (-56459151642837016997485825426484482933876715496, .zero true 4 0),
  (-5822876795018450265092769281, .marg true false 5),
  (-3693665461221938792845075726, .marg true true 5),
  (-836375316351656167687298804, .marg true false 6),
  (-493227273049866562388111384, .marg true true 6),
  (-1144336679757737107993357, .marg true false 7),
  (-180684738909116385472644, .marg true true 7),
  (-1, .marg true false 8),
  (-2, .marg true true 8),
  (-326485933731877484145631054676808677353225, .moment false 0 10),
  (3264859337318774634421713880072228419475066, .moment false 0 11),
  (326485933731877422897068001109467455621302, .moment false 1 1),
  (-326485933731877357061562923754930966469428, .moment false 1 2),
  (326485933731877528062874812987493275954814, .moment false 1 3),
  (-326485933731878397764859499631228146853147, .moment false 1 4),
  (326485933731880846557083663406905594405594, .moment false 1 5),
  (-326485933731885723879657795749714695027195, .moment false 1 6),
  (326485933731892049254286975968570817203630, .moment false 1 7),
  (-326485933731894803279757546007679522083819, .moment false 1 8),
  (326485933731887241824195020497076809637845, .moment false 1 9),
  (-326485933731890651545979056533399995390352, .moment false 1 10),
  (326485933732072914453154582232301989635388, .moment false 1 11),
  (392884377650040560999910574024304365500425681, .moment false 1 12),
  (-326485933731877357061562923754930966469428, .moment false 2 1),
  (326485933731877523609715649205395299145299, .moment false 2 2),
  (-326485933731878299350041980046862859362859, .moment false 2 3),
  (326485933731880889975385510282360868298368, .moment false 2 4),
  (-326485933731887291762780044030044030044030, .moment false 2 5),
  (326485933731899420243278589621630087938682, .moment false 2 6),
  (-326485933731918870716421178607515124849109, .moment false 2 7),
  (326485933731955072825429478315153745451597, .moment false 2 8),
  (-326485933732050669965973390206960901884303, .moment false 2 9),
  (323145828998090296348850582903591161933905, .moment false 2 10),
  (-18847187619528349577913295243169877912614729, .moment false 2 11),
  (326485933731877528062874812987493275954814, .moment false 3 1),
  (-326485933731878299350041980046862859362859, .moment false 3 2),
  (326485933731880888659679393710377375150102, .moment false 3 3),
  (-326485933731896413991854943115596524687434, .moment false 3 4),
  (326485933731944766191638963508969723458360, .moment false 3 5),
  (-326485933732051017683715379750938278104471, .moment false 3 6),
  (326485933732247793574509161724151819810556, .moment false 3 7),
  (-326485933732607556965759313460559548760898, .moment false 3 8),
  (326485933733314166223433479469880264863175, .moment false 3 9),
  (-316465619531985013158133886901871871921297, .moment false 3 10),
  (-326485933731878397764859499631228146853147, .moment false 4 1),
  (326485933731880672883876275905084498834499, .moment false 4 2),
  (-326485933731886348840063167441873940453486, .moment false 4 3),
  (326485933731932411711204352583969061241789, .moment false 4 4),
  (-326485933732085809887335480139435217560218, .moment false 4 5),
  (326485933732432819152418112210856240508229, .moment false 4 6),
  (-326485933733074471110721806308010836819431, .moment false 4 7),
  (326485933734198144798458366014806845037558, .moment false 4 8),
  (-326485933736272024155575102874329992822119, .moment false 4 9),
  (326485933731880846557083663406905594405594, .moment false 5 1),
  (-326485933731885796243494207208806818181818, .moment false 5 2),
  (326485933731893519438398484751911598502508, .moment false 5 3),
  (-326485933731988579205320810559291560712015, .moment false 5 4),
  (326485933732323314028757589834707754629630, .moment false 5 5),
  (-326485933733088712356801293607018704674955, .moment false 5 6),
  (326485933734467986461974171257999993351556, .moment false 5 7),
  (-326485933736719905932518178370926923885094, .moment false 5 8),
  (-326485933731885723879657795749714695027195, .moment false 6 1),
  (326485933731894219092536515999383736200142, .moment false 6 2),
  (-326485933731896093288489028694620069797627, .moment false 6 3),
  (326485933732054265833190666835186987885852, .moment false 6 4),
  (-326485933732654435114587211633586908245111, .moment false 6 5),
  (326485933734012010837264688976439006956585, .moment false 6 6),
  (-326761568494751810468170552650227347149649, .moment false 6 7),
  (326485933731892049254286975968570817203630, .moment false 7 1),
  (-326485933731905867839565994551899245502761, .moment false 7 2),
  (326485933731880247546631965888956495091083, .moment false 7 3),
  (-326485933732105797166615734487781912098318, .moment false 7 4),
  (326485933733046957777086199465693179072085, .moment false 7 5),
  (-326761568493491988516136512582630341381257, .moment false 7 6),
  (-326485933731894803279757546007679522083819, .moment false 8 1),
  (326485933731925291391638489989014891358641, .moment false 8 2),
  (-326485933731825897577168103680206327467514, .moment false 8 3),
  (326485933732121457657859216060976114610758, .moment false 8 4),
  (-326485933733525342388370426353108740142838, .moment false 8 5),
  (326485933731887241824195020497076809637845, .moment false 9 1),
  (-326485933731978721302939780062265699930495, .moment false 9 2),
  (326485933731711171371996000923830514541241, .moment false 9 3),
  (-326485933732129202723532613978420064483449, .moment false 9 4),
  (-326485933731890651545979056533399995390352, .moment false 10 1),
  (323145828998111441482323474773924389641324, .moment false 10 2),
  (-316465619529376678381365034280586539078055, .moment false 10 3),
  (326485933732072914453154582232301989635388, .moment false 11 1),
  (-18847187619536061202569936330501849834735577, .moment false 11 2),
  (392884377650158301575034923958950317822969877, .moment false 12 1),
  (159455617629464541096240282058715820312500, .moment true 1 9),
  (959833783821272130159480445139057986386172, .moment true 1 10),
  (-29464251739725980849996711711436162739644795, .moment true 1 11),
  (-197491904811834633243865561684821745609, .moment true 2 6),
  (1382443333682842332804650381515115807146, .moment true 2 7),
  (-5529773334731368857996666287898501276454, .moment true 2 8),
  (-142866297625270470329376716215942104194362, .moment true 2 9),
  (-1001307083831757284992949048631767385582083, .moment true 2 10),
  (-47828610480179399935989922543168867881, .moment true 3 5),
  (879447377316580196959517505147526676291, .moment true 3 6),
  (-5151730821132294012182565524246831259216, .moment true 3 7),
  (19267722191084155447793965791108734577695, .moment true 3 8),
  (-61289061065603741220041887529819052275135, .moment true 3 9),
  (191314441920717599743959690172675471526, .moment true 4 5),
  (-2332838080395312807690137741364790758878, .moment true 4 6),
  (12312263282432120876017551034282058070510, .moment true 4 7),
  (-64604606096048104526534197038025712580537, .moment true 4 8),
  (-47828610482431422400021787551008999040, .moment true 5 3),
  (191314441929725689600087150204035996161, .moment true 5 4),
  (-2171896554692185901050407384473775464986, .moment true 5 5),
  (13093153956974202359998075263051287678973, .moment true 5 6),
  (-65100762231471073467311801416220170797808, .moment true 5 7),
  (-197491904815384144787570951051568157529, .moment true 6 2),
  (879447377340740878420474123902565730513, .moment true 6 3),
  (-2332838080470658825641209698417239449510, .moment true 6 4),
  (13093153957099782001075236673368687643285, .moment true 6 5),
  (-66068964071246165997246873695996720937212, .moment true 6 6),
  (1382443333707689008254975154714733081013, .moment true 7 2),
  (-5151730821254127150418426858451234366762, .moment true 7 3),
  (12312263282770370450887084441446202062505, .moment true 7 4),
  (-65100762232195048344802561697069105211195, .moment true 7 5),
  (-5529773334830755717538610460084291022630, .moment true 8 2),
  (19267722191508431894869858225529501275240, .moment true 8 3),
  (-64604606097349109931987713811922607946930, .moment true 8 4),
  (159455617629426839820141147853981735359909, .moment true 9 1),
  (-142866297624934577399744668855348481813326, .moment true 9 2),
  (-61289061066960131516991573729096239061269, .moment true 9 3),
  (959833783819927763428101055584587417282425, .moment true 10 1),
  (-1001307083831158154474808519710471857955684, .moment true 10 2),
  (-29464251739714121908299643372669642343943491, .moment true 11 1),
  (-3809707301613803759527542079617448310634275795, .zero false 1 4),
  (-3809707301615681434563614390819162127782040567, .zero false 4 1),
  (-1486817926805899161063403156833048386674851993, .zero false 1 5),
  (-1486817926806163579853615677093108915351046565, .zero false 5 1),
  (-221611476859094203472255308658633136257083557, .zero false 2 4),
  (-221611476859332914914888831250814370877886169, .zero false 4 2)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 40000000 in
theorem checkDualBalanced :
    358 * countScale < total 13 dualBalancedCert ∧ 0 < countScale ∧
    (∀ p ∈ grid 13, combined 13 dualBalancedCert false p ≤ 0 ∧
       combined 13 dualBalancedCert true p ≤ countScale * dualScore true p) ∧
    dualBalancedCert.all (fun z => dualAllowed 13 z.2) = true := by decide +kernel
end JaegerCounting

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

namespace JaegerMatrix
open JaegerCounting JaegerMoment JaegerPivotRank Finset

def dualFiveWords {n : ℕ} (A : Mat n) (balanced : Bool) :=
  univ.filter (fun y : Fin n → F => dualFiveTest balanced (blockWeights (dualWord A y)))

private theorem dual_five_count {n : ℕ} (A : Mat n) (b : Bool) :
    ∑ p ∈ grid n, dualScore b p * (V A p : ℤ) = ((dualFiveWords A b).card : ℤ) := by
  let wt (v : Fin n → F) := blockWeights (dualWord A v)
  let f (p : ℕ × ℕ) : ℕ := if dualFiveTest b p then 1 else 0
  have hm : ∀ x ∈ (univ : Finset (Fin n → F)), wt x ∈ grid n := by
    intro x _
    simp only [grid,wt,blockWeights,mem_product,mem_range,Nat.lt_succ_iff]
    exact ⟨(card_le_univ _).trans_eq (Fintype.card_fin _),
      (card_le_univ _).trans_eq (Fintype.card_fin _)⟩
  have counts := Finset.sum_fiberwise_of_maps_to' hm f
  have eqn : (∑ p ∈ grid n, V A p * f p) = (dualFiveWords A b).card := by
    calc
      _ = ∑ v : Fin n → F, f (wt v) := by simpa [wt,weightTable] using counts
      _ = _ := by rw [dualFiveWords,Finset.card_filter]
  have h := congrArg (fun z : ℕ => (z : ℤ)) eqn
  push_cast at h
  simpa only [f,dualScore,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_comm] using h

private theorem dual_rows {m : ℕ} (dim : 7 ≤ m+1) (A : Mat (m+1)) (ha : IsUnit A.det)
    (no : ¬ Witness A) (smaller : ∀ k < m+1, Good k) (r : Rule)
    (ok : dualAllowed (m+1) r = true) : Valid (m+1) (W A) (V A) r := by
  rcases Bool.or_eq_true_iff.mp ok with old | extra
  · rcases Bool.or_eq_true_iff.mp old with base | short
    · exact valid_of_allowed A ha no smaller r base
    · cases r with
      | marg _ _ _ | moment _ _ _ => contradiction
      | zero d i j =>
        cases d with
        | true => contradiction
        | false =>
          obtain ⟨pos,low⟩ := of_decide_eq_true short
          apply zero_valid
          apply card_eq_zero.mpr
          apply eq_empty_iff_forall_notMem.mpr
          intro v hv
          have pair := (mem_filter.mp hv).2
          change ((nzSet v).card,(nzSet (A.mulVec v)).card) = (i,j) at pair
          obtain ⟨hi,hj⟩ := Prod.mk.inj pair
          have ne : v ≠ 0 := by rintro rfl; simp [nzSet] at hi; omega
          exact no (six_direction dim A ha v ne (by omega) smaller)
  · cases r with
    | marg _ _ _ | moment _ _ _ => contradiction
    | zero d i j =>
      cases d with
      | false => contradiction
      | true =>
        obtain ⟨pos,low⟩ := of_decide_eq_true extra
        apply zero_valid
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        have pair := (mem_filter.mp hy).2
        change ((nzSet (-(A.vecMul y))).card,(nzSet y).card) = (i,j) at pair
        have same : nzSet (-(A.vecMul y)) = nzSet (A.vecMul y) := by ext k; simp [nzSet]
        rw [same] at pair
        obtain ⟨hi,hj⟩ := Prod.mk.inj pair
        have ne : y ≠ 0 := by rintro rfl; simp [nzSet] at hj; omega
        have bound := dual_min_five A ha (by omega) no (smaller m (by omega)) y ne
        omega

private theorem certificate_bound (b : Bool) (k : ℕ) (c : Certificate)
    (target : (k : ℤ)*countScale < total 13 c) (scale : 0 < countScale)
    (coeff : ∀ p ∈ grid 13, combined 13 c false p ≤ 0 ∧
      combined 13 c true p ≤ countScale * dualScore b p)
    (rows : c.all (fun z => dualAllowed 13 z.2) = true)
    (A : Mat 13) (ha : IsUnit A.det) (no : ¬ Witness A) : k < (dualFiveWords A b).card := by
  have valid := sum_valid (W A) (V A) c fun z hz =>
    dual_rows (m:=12) (by decide) A ha no (fun m hm => f5_through_twelve m (by omega)) z.2
      (List.all_eq_true.mp rows z hz)
  have primal := sum_le_sum (s := grid 13) fun p hp =>
    mul_le_mul_of_nonneg_right (coeff p hp).1 (Int.natCast_nonneg (W A p))
  have dual := sum_le_sum (s := grid 13) fun p hp =>
    mul_le_mul_of_nonneg_right (coeff p hp).2 (Int.natCast_nonneg (V A p))
  simp only [zero_mul,Finset.sum_const_zero] at primal
  simp only [mul_assoc,← Finset.mul_sum,dual_five_count] at dual
  unfold eval at valid
  have h : (k : ℤ)*countScale < countScale*((dualFiveWords A b).card : ℤ) := by linarith
  rw [mul_comm (k : ℤ)] at h
  exact_mod_cast lt_of_mul_lt_mul_left h (le_of_lt scale)

/-- A counterexample of order thirteen needs at least 439 dual words of weight
five, including at least 359 meeting the two coordinate bases in two and three places. -/
theorem thirteen_dual_five (A : Mat 13) (ha : IsUnit A.det) (no : ¬ Witness A) :
    439 ≤ (dualFiveWords A false).card ∧ 359 ≤ (dualFiveWords A true).card := by
  obtain ⟨t,s,c,r⟩ := checkDualAll
  obtain ⟨t',s',c',r'⟩ := checkDualBalanced
  exact ⟨certificate_bound false 438 _ t s c r A ha no,
    certificate_bound true 358 _ t' s' c' r' A ha no⟩

end JaegerMatrix

namespace JaegerSubcode
open Finset Module JaegerMatrix
variable {I U : Type*} [Fintype I] [AddCommGroup U] [Module F U]
    [Fintype U] [FiniteDimensional F U]

noncomputable def active (c : I → Module.Dual F U) : Finset I := by
  classical exact univ.filter (fun i => c i ≠ 0)

def weight (c : I → Module.Dual F U) (x : U) : ℕ := (univ.filter (fun i => c i x ≠ 0)).card

omit [Fintype U] [FiniteDimensional F U] in
theorem weight_le (c : I → Module.Dual F U) (x : U) : weight c x ≤ (active c).card := by
  classical
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, fun h => (mem_filter.mp hi).2 (by simp [h])⟩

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
  have nz : c i ≠ 0 := (mem_filter.mp hi).2
  let K := (c i).ker
  let e (j : I) := (c j).comp K.subtype
  have kd : finrank F K = 2 := by
    change finrank F (c i).ker = 2
    have h := (c i).finrank_ker_add_one_of_ne_zero nz
    omega
  have used : active e ⊆ (active c).erase i := by
    intro j hj
    have hj' : e j ≠ 0 := (mem_filter.mp hj).2
    apply mem_erase.mpr
    constructor
    · rintro rfl
      exact hj' (LinearMap.ext fun x => x.property)
    · exact mem_filter.mpr ⟨mem_univ _,fun hz => hj' (by simp [e,hz])⟩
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

namespace JaegerMatrix
open JaegerCounting JaegerSubcode JaegerPivotRank JaegerMoment Finset Module Matrix

private def sideForms {n : ℕ} (A : Mat n) (U : Submodule F (Fin n → F)) (d : Bool) :
    Fin n → Module.Dual F U := fun i =>
  if d then (LinearMap.proj i).comp U.subtype
  else ((LinearMap.proj i).comp A.transpose.mulVecLin).comp U.subtype

private theorem used_four {n : ℕ} (A : Mat n) (ha : IsUnit A.det)
    (U : Submodule F (Fin n → F)) (four : finrank F U=4) (b : Bool) :
    4 ≤ (active (sideForms A U b)).card := by
  classical
  let c := sideForms A U b
  let eval (u : U) (i : active c) := c i.val u
  have inj : Function.Injective eval := by
    intro x y h
    have all (i : Fin n) : c i x = c i y := by
      by_cases z : c i=0
      · simp [z]
      · exact congrFun h (⟨i,mem_filter.mpr ⟨mem_univ _,z⟩⟩ : active c)
    cases b with
    | true => exact Subtype.ext (funext all)
    | false =>
      apply Subtype.ext
      apply (mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr
        (by rwa [det_transpose] : IsUnit A.transpose.det)))
      exact funext all
  have cap := Fintype.card_le_of_injective eval inj
  rw [Module.card_eq_pow_finrank (K:=F),four,ZMod.card,Fintype.card_fun,ZMod.card,
    Fintype.card_coe] at cap
  change 4 ≤ (active c).card
  by_contra! few
  have small := Nat.pow_le_pow_right (n:=5) (by decide) (show (active c).card ≤ 3 by omega)
  omega

set_option maxHeartbeats 1600000 in
/-- At least five independent balanced relations of weight five are needed
in dimension thirteen. -/
theorem thirteen_dual_rank (A : Mat 13) (ha : IsUnit A.det)
    (U : Submodule F (Fin 13 → F)) (dim : finrank F U ≤ 4)
    (cover : ∀ y ∈ dualFiveWords A true, y ∈ U) : Witness A := by
  classical
  by_contra no
  have many := (thirteen_dual_five A ha no).2
  let incl (y : dualFiveWords A true) : U := ⟨y.val,cover _ y.property⟩
  have inj : Function.Injective incl := fun _ _ h => Subtype.ext (congrArg (fun u : U => u.val) h)
  have cap := Fintype.card_le_of_injective incl inj
  rw [Fintype.card_coe,Module.card_eq_pow_finrank (K:=F),ZMod.card] at cap
  have four : finrank F U = 4 := by
    by_contra z
    have small := Nat.pow_le_pow_right (n:=5) (by decide) (show finrank F U ≤ 3 by omega)
    omega
  let c : (Fin 13 ⊕ Fin 13) → Module.Dual F U := Sum.elim (sideForms A U false) (sideForms A U true)
  let s := (active c).card
  have both : active c = (active (sideForms A U false)).disjSum (active (sideForms A U true)) := by
    ext i
    cases i <;> simp [active,c]
  have size : 8 ≤ s := by
    have one := used_four A ha U four false
    have two := used_four A ha U four true
    dsimp [s]
    rw [both,card_disjSum]
    omega
  obtain ⟨t,ht,ct⟩ := exists_subset_card_eq many
  let T : Finset U := t.attach.image (fun y => (⟨y.val,cover _ (ht y.property)⟩ : U))
  have cardT : T.card = 359 := by
    rw [Finset.card_image_of_injective _ (show Function.Injective
      (fun y : t => (⟨y.val,cover _ (ht y.property)⟩ : U)) from
      fun _ _ h => Subtype.ext (congrArg (fun u : U => u.val) h)),card_attach,ct]
  have wt (y : U) : weight c y =
      (blockWeights (dualWord A y.val)).1 + (blockWeights (dualWord A y.val)).2 := by
    have eqn : (univ.filter (fun i => c i y ≠ 0)) =
        (nzSet (-(A.vecMul y.val))).disjSum (nzSet y.val) := by
      ext i
      cases i with
      | inl i =>
        simp only [mem_filter,mem_univ,true_and,inl_mem_disjSum,nzSet,Pi.neg_apply,neg_ne_zero]
        change A.transpose.mulVec y.val i ≠ 0 ↔ A.vecMul y.val i ≠ 0
        rw [mulVec_transpose]
      | inr i =>
        simp only [mem_filter,mem_univ,true_and,inr_mem_disjSum,nzSet]
        rfl
    rw [weight,eqn,card_disjSum]
    rfl
  have inT : ∑ y ∈ T, weight c y = 359*5 := by
    calc
      _ = ∑ _y ∈ T, 5 := by
        apply sum_congr rfl
        intro y hy
        obtain ⟨z,_,rfl⟩ := mem_image.mp hy
        exact (wt _).trans (mem_filter.mp (ht z.property)).2.1
      _ = _ := by rw [sum_const,cardT]; rfl
  have cu : Fintype.card U = 625 := by
    rw [Module.card_eq_pow_finrank (K:=F),four,ZMod.card]
    decide
  have rest : (univ \ T).card = 266 := by rw [card_sdiff_of_subset (subset_univ _),card_univ,cu,cardT]
  have rem := sum_le_sum (s := univ \ T) fun y _ => weight_le c y
  rw [sum_const,rest,smul_eq_mul] at rem
  have part := sum_sdiff (f := weight c) (subset_univ T)
  rw [sum_weight c 3 four,inT] at part
  dsimp [s] at size
  omega

end JaegerMatrix

#print axioms JaegerMatrix.thirteen_dual_five
#print axioms JaegerMatrix.thirteen_dual_rank
