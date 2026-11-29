import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Finset.Sum
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.ZMod

-- Credit: @menelikbaye-digitalmethod

namespace JaegerSieve
open Finset

def partialSum (k d : ℕ) : ℤ :=
  ∑ j ∈ range (k+1), (-1 : ℤ)^j * d.choose j

private theorem partial_zero (k : ℕ) : partialSum k 0 = 1 := by
  unfold partialSum
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
    simp
  · simp

private theorem partial_succ (k d : ℕ) (odd : Odd k) :
    partialSum k (d+1) = -(d.choose k : ℤ) := by
  rw [partialSum,Int.alternating_sum_range_choose_eq_choose,odd.neg_one_pow,neg_one_mul]

private theorem remainder (k d : ℕ) (odd : Odd k) :
    (if d=0 then 1 else 0 : ℤ) ≤ partialSum k d + d.choose (k+1) := by
  cases d with
  | zero => simp [partial_zero]
  | succ d =>
    rw [partial_succ _ _ odd,Nat.choose_succ_succ d k]
    push_cast
    simp

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Matching low-order binomial moments transfers existence of a zero
from the comparison distribution when its first omitted moment is sufficiently small. -/
theorem transfer (a : X → ℕ) (b : Y → ℕ) (k copies : ℕ) (odd : Odd k)
    (mom : ∀ j ≤ k, copies * (∑ x, (a x).choose j) = ∑ y, (b y).choose j)
    (gap : (∑ y, (b y).choose (k+1)) < (univ.filter fun y => b y = 0).card) :
    ∃ x, a x = 0 := by
  classical
  have eqn : (copies : ℤ) * (∑ x, partialSum k (a x)) = ∑ y, partialSum k (b y) := by
    unfold partialSum
    rw [sum_comm (s := univ),sum_comm (s := univ) (t := range (k+1)) (f := fun y j => (-1 : ℤ)^j * (b y).choose j)]
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have h : (copies : ℤ) * ∑ x, ((a x).choose j : ℤ) = ∑ y, ((b y).choose j : ℤ) := by
      exact_mod_cast mom j (by simpa using mem_range.mp hj)
    rw [← mul_sum,← mul_sum,← h]
    ring
  by_contra! nozero
  have neg (x : X) : partialSum k (a x) ≤ 0 := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero (nozero x)
    rw [hd,partial_succ _ _ odd]
    simp
  have total : (∑ y, partialSum k (b y)) ≤ 0 := by
    rw [← eqn]
    exact mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (sum_nonpos fun x _ => neg x)
  have bound := sum_le_sum (s := (univ : Finset Y)) (fun y _ => remainder k (b y) odd)
  rw [sum_add_distrib] at bound
  have count : (∑ y, (if b y = 0 then 1 else 0 : ℤ)) =
      ((univ.filter fun y => b y = 0).card : ℤ) := by
    exact_mod_cast (Finset.card_filter (s := (univ : Finset Y)) (p := fun y => b y = 0)).symm
  rw [count] at bound
  have g : (∑ y, ((b y).choose (k+1) : ℤ)) < ((univ.filter fun y => b y = 0).card : ℤ) := by
    exact_mod_cast gap
  omega

end JaegerSieve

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

namespace JaegerTorus
open Finset

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]

theorem incidence_sum (blocks : X → Finset I) (k : ℕ) :
    (∑ x, (blocks x).card.choose k) = ∑ t ∈ (univ : Finset I).powersetCard k,
      (univ.filter fun x => t ⊆ blocks x).card := by
  classical
  have count (b : Finset I) : (∑ t ∈ (univ : Finset I).powersetCard k,
      if t ⊆ b then 1 else 0) = b.card.choose k := by
    rw [← card_filter,← card_powersetCard]
    congr 1
    ext t
    simp only [mem_filter,mem_powersetCard,subset_univ,true_and]
    exact and_comm
  simp_rw [← count,card_filter]
  exact Finset.sum_comm

/-- Third-order inclusion–exclusion, written as a necessary inequality for a cover. -/
theorem cover_third (blocks : X → Finset I) (covers : ∀ x, (blocks x).Nonempty) :
    Fintype.card X + (∑ t ∈ (univ : Finset I).powersetCard 2,
      (univ.filter fun x => t ⊆ blocks x).card) ≤
    (∑ t ∈ (univ : Finset I).powersetCard 1, (univ.filter fun x => t ⊆ blocks x).card) +
    (∑ t ∈ (univ : Finset I).powersetCard 3, (univ.filter fun x => t ⊆ blocks x).card) := by
  classical
  simp_rw [← incidence_sum]
  have point (x : X) : 1 + (blocks x).card.choose 2 ≤
      (blocks x).card.choose 1 + (blocks x).card.choose 3 := by
    have pos := card_pos.mpr (covers x)
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    rw [hk,Nat.choose_one_right,Nat.choose_succ_succ k 1,Nat.choose_succ_succ k 2,Nat.choose_one_right]
    change 1 + (k + k.choose 2) ≤ k.succ + (k.choose 2 + k.choose 3)
    omega
  simpa [sum_add_distrib] using sum_le_sum (s := univ) (fun x _ => point x)

/-- Uniform bounds for one, two, and three simultaneous bad coordinates rule out a cover. -/
theorem third_witness (blocks : X → Finset I) (single pair triple : ℕ)
    (h1 : ∀ t : Finset I, t.card = 1 → (univ.filter fun x => t ⊆ blocks x).card ≤ single)
    (h2 : ∀ t : Finset I, t.card = 2 → pair ≤ (univ.filter fun x => t ⊆ blocks x).card)
    (h3 : ∀ t : Finset I, t.card = 3 → (univ.filter fun x => t ⊆ blocks x).card ≤ triple)
    (strict : Fintype.card I * single + (Fintype.card I).choose 3 * triple <
      Fintype.card X + (Fintype.card I).choose 2 * pair) :
    ∃ x, blocks x = ∅ := by
  classical
  by_contra! h
  have cover := cover_third blocks h
  let count (t : Finset I) := (univ.filter fun x => t ⊆ blocks x).card
  have upper (k b : ℕ) (bound : ∀ t : Finset I, t.card = k → count t ≤ b) :
      (∑ t ∈ (univ : Finset I).powersetCard k, count t) ≤ (Fintype.card I).choose k * b := by
    exact (sum_le_sum fun t ht => bound t (mem_powersetCard.mp ht).2).trans_eq (by simp)
  have lower : (Fintype.card I).choose 2 * pair ≤ ∑ t ∈ (univ : Finset I).powersetCard 2, count t := by
    have z := sum_le_sum (s := (univ : Finset I).powersetCard 2)
      (fun t ht => h2 t (mem_powersetCard.mp ht).2)
    simpa [count] using z
  have one := upper 1 single h1
  rw [Nat.choose_one_right] at one
  exact (not_le_of_gt strict) ((Nat.add_le_add_left lower _).trans
    (cover.trans (Nat.add_le_add one (upper 3 triple h3))))

end JaegerTorus

namespace JaegerSieve
open Finset Module

variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]

def zeros (x : I → F) := univ.filter fun i => x i = 0
def support (x : I → F) := univ.filter fun i => x i ≠ 0

def noShort (C : Submodule F (I → F)) (k : ℕ) : Prop :=
  ∀ w : I → F, (∀ x : C, dotProduct w x.val = 0) → (support w).card ≤ k → w = 0

theorem moment (C : Submodule F (I → F)) [Fintype C] (k j : ℕ) (short : noShort C k)
    (hj : j ≤ k) (rank : j ≤ finrank F C) :
    (∑ x : C, (zeros x.val).card.choose j) =
      (Fintype.card I).choose j * (Fintype.card F) ^ (finrank F C - j) := by
  classical
  have per (s : Finset I) (hs : s.card = j) :
      (univ.filter fun x : C => s ⊆ zeros x.val).card =
        Fintype.card F ^ (finrank F C - j) := by
    have h := JaegerMoment.card_vanishing_eq_pow_mul_card_supported_dual C s (hs ▸ rank)
    have dual : Nat.card {w : I → F // (∀ i ∉ s, w i = 0) ∧ ∀ x : C, dotProduct w x.val = 0} = 1 := by
      apply Nat.card_eq_one_iff_exists.mpr
      refine ⟨⟨0,by simp⟩,?_⟩
      intro y
      apply Subtype.ext
      apply short y.val y.property.2
      have sub : support y.val ⊆ s := by
        intro i hi
        by_contra hn
        exact (mem_filter.mp hi).2 (y.property.1 i hn)
      exact (card_le_card sub).trans (hs ▸ hj)
    rw [dual,mul_one,hs] at h
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at h
    convert h using 1
    congr 1
    ext x
    simp only [mem_filter,mem_univ,true_and]
    exact forall_congr' fun i => forall_congr' fun _ => by simp [zeros]
  rw [JaegerTorus.incidence_sum]
  calc
    _ = ∑ _s ∈ (univ : Finset I).powersetCard j, Fintype.card F ^ (finrank F C - j) :=
      sum_congr rfl fun s hs => per s (mem_powersetCard.mp hs).2
    _ = _ := by simp

theorem top_noShort (k : ℕ) : noShort (⊤ : Submodule F (I → F)) k := by
  intro w orth _
  funext i
  have h := orth ⟨Pi.single i 1, Submodule.mem_top⟩
  simpa using h

end JaegerSieve

namespace JaegerTorus
open Finset Module

abbrev Nonzero (F : Type*) [Zero F] := {x : F // x ≠ 0}

theorem card_nonzero (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Fintype.card (Nonzero F) = Fintype.card F - 1 := by
  simpa [Nonzero] using Fintype.card_subtype_compl (fun x : F => x = 0)

/-- On a coordinate torus any proper linear hyperplane takes at most one point of
each line parallel to a coordinate where its defining functional is nonzero. -/
theorem hyperplane_bound {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]
    (f : Dual F (I → F)) (hf : f ≠ 0) :
    (univ.filter fun x : I → Nonzero F => f (fun i => (x i).val) = 0).card ≤
      (Fintype.card F - 1) ^ (Fintype.card I - 1) := by
  classical
  let b := Pi.basisFun F I
  obtain ⟨j,hj⟩ : ∃ j, f (b j) ≠ 0 := by
    by_contra! h
    exact hf (b.ext fun i => by simpa using h i)
  let J := {k : I // k ≠ j}
  let S := univ.filter fun x : I → Nonzero F => f (fun i => (x i).val) = 0
  let proj (x : I → Nonzero F) (k : J) := x k.val
  have inj : Set.InjOn proj ↑S := by
    intro x hx y hy hxy
    let u (i : I) := (x i).val
    let v (i : I) := (y i).val
    have hu : f u = 0 := (mem_filter.mp hx).2
    have hv : f v = 0 := (mem_filter.mp hy).2
    have diff : u - v = (u j - v j) • b j := by
      funext k
      by_cases hk : k = j
      · subst k
        simp [b,Pi.basisFun_apply]
      · have he : x k = y k := congrFun hxy ⟨k,hk⟩
        simp [u,v,b,Pi.basisFun_apply,Pi.single_apply,hk,he]
    have key := congrArg f diff
    rw [map_sub,hu,hv,sub_zero,map_smul] at key
    have he : u j = v j := sub_eq_zero.mp ((mul_eq_zero.mp key.symm).resolve_right hj)
    funext k
    by_cases hk : k = j
    · subst k
      exact Subtype.ext he
    · exact congrFun hxy ⟨k,hk⟩
  have bound := card_le_card_of_injOn (t := (univ : Finset (J → Nonzero F))) proj
    (fun _ _ => mem_univ _) inj
  simpa [J,Fintype.card_fun,card_nonzero,Fintype.card_subtype_compl] using bound

end JaegerTorus

namespace JaegerSieve
open Finset Module

variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]

private theorem top_full_card [Fintype (⊤ : Submodule F (I → F))] :
    (univ.filter fun y : (⊤ : Submodule F (I → F)) => (zeros y.val).card = 0).card =
      (Fintype.card F - 1)^Fintype.card I := by
  classical
  let S := univ.filter fun y : (⊤ : Submodule F (I → F)) => (zeros y.val).card = 0
  have good (y : S) (i : I) : y.val.val i ≠ 0 := by
    intro hz
    have hm : i ∈ zeros y.val.val := mem_filter.mpr ⟨mem_univ _,hz⟩
    have he := card_eq_zero.mp (mem_filter.mp y.property).2
    simpa [he] using hm
  let e : S ≃ (I → JaegerTorus.Nonzero F) := {
    toFun := fun y i => ⟨y.val.val i,good y i⟩
    invFun := fun x => ⟨⟨fun i => (x i).val, Submodule.mem_top⟩,
      mem_filter.mpr ⟨mem_univ _,by simp [zeros,fun i => (x i).property]⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe,Fintype.card_fun,JaegerTorus.card_nonzero] using Fintype.card_congr e

/-- A finite linear code has a full-support word if it matches the unrestricted
coordinate moments far enough for the next binomial term to be smaller than
the full-support count of the unrestricted space. -/
theorem exists_full (C : Submodule F (I → F)) (k : ℕ) (odd : Odd k)
    (short : noShort C k) (rank : k ≤ finrank F C) (range : k+1 ≤ Fintype.card I)
    (gap : (Fintype.card I).choose (k+1) * Fintype.card F ^ (Fintype.card I - (k+1)) <
      (Fintype.card F-1)^Fintype.card I) :
    ∃ x : C, ∀ i, x.val i ≠ 0 := by
  classical
  let T : Submodule F (I → F) := ⊤
  letI : Fintype C := Fintype.ofFinite _
  letI : Fintype T := Fintype.ofFinite _
  let r := finrank F C
  let m := Fintype.card I
  let q := Fintype.card F
  have topRank : finrank F T = m := by simp [T,m,finrank_fintype_fun_eq_card]
  have rle : r ≤ m := by
    have h := Submodule.finrank_le C
    simpa only [finrank_fintype_fun_eq_card] using h
  have matching (j : ℕ) (hj : j ≤ k) :
      q^(m-r) * (∑ x : C, (zeros x.val).card.choose j) = ∑ y : T, (zeros y.val).card.choose j := by
    rw [moment C k j short hj (hj.trans rank),
      moment T k j (top_noShort k) hj (by rw [topRank]; omega),topRank]
    change q^(m-r)*(m.choose j*q^(r-j)) = m.choose j*q^(m-j)
    rw [mul_left_comm,← pow_add,show m-r+(r-j)=m-j by dsimp [r] at *; omega]
  have bound : (∑ y : T, (zeros y.val).card.choose (k+1)) <
      (univ.filter fun y : T => (zeros y.val).card = 0).card := by
    rw [moment T (k+1) (k+1) (top_noShort _) le_rfl (topRank ▸ range),topRank,top_full_card]
    exact gap
  obtain ⟨x,hx⟩ := transfer (fun x : C => (zeros x.val).card)
    (fun y : T => (zeros y.val).card) k (q^(m-r)) odd matching bound
  refine ⟨x,fun i hz => ?_⟩
  have hm : i ∈ zeros x.val := mem_filter.mpr ⟨mem_univ _,hz⟩
  simpa [card_eq_zero.mp hx] using hm

end JaegerSieve

namespace JaegerSieve
open Finset

/-- A single nonnegative term of the binomial expansion bounds the first
omitted moment in the sieve. -/
theorem choose_gap (q s m h : ℕ) (hh : h ≤ m)
    (gap : (q+s)^m < s^h*(q-1)^m) :
    m.choose h*q^(m-h) < (q-1)^m := by
  have term : s^h*q^(m-h)*m.choose h ≤ (s+q)^m := by
    rw [add_pow]
    exact single_le_sum (fun i _ => Nat.zero_le (s^i*q^(m-i)*m.choose i)) (mem_range.mpr (by omega))
  have scaled : s^h*(m.choose h*q^(m-h)) < s^h*(q-1)^m := by
    calc
      _ = s^h*q^(m-h)*m.choose h := by ring
      _ ≤ (s+q)^m := term
      _ < _ := by simpa [Nat.add_comm] using gap
  exact Nat.lt_of_mul_lt_mul_left scaled

/-- A fixed scalar inequality gives the binomial gap for every ambient dimension
bounded by t times the order of the omitted moment. -/
theorem linear_gap (q s m h t : ℕ) (hq : 2 ≤ q) (hh : 0 < h) (hm : m ≤ t*h)
    (cert : (q+s)^t < s*(q-1)^t) : (q+s)^m < s^h*(q-1)^m := by
  let a := q-1
  let b := q+s
  let d := t*h-m
  have extra : m+d = t*h := by dsimp [d]; omega
  have ab : a ≤ b := by dsimp [a,b]; omega
  have upper : b^(t*h) < s^h*a^(t*h) := by
    calc
      _ = (b^t)^h := pow_mul _ _ _
      _ < (s*a^t)^h := Nat.pow_lt_pow_left cert (by omega)
      _ = _ := by rw [mul_pow,pow_mul]
  have lifted : b^m*a^d < (s^h*a^m)*a^d := by
    calc
      _ ≤ b^m*b^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ab _)
      _ = b^(t*h) := by rw [← pow_add,extra]
      _ < _ := upper
      _ = (s^h*a^m)*a^d := by rw [← extra,pow_add]; ring
  exact Nat.lt_of_mul_lt_mul_right lifted

end JaegerSieve

namespace JaegerSieve
open Finset Module Matrix JaegerMoment
variable {F I J : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- A short dependency is a nonzero linear combination of output coordinates
whose input coefficients and output coefficients together have small support. -/
def noShortRelation (A : Matrix J I F) (k : ℕ) : Prop :=
  ∀ y : J → F, (support (dualWord A y)).card ≤ k → y = 0

theorem matrix_full (A : Matrix J I F) (k : ℕ) (odd : Odd k) (hk : k ≤ Fintype.card I)
    (range : k+1 ≤ Fintype.card I + Fintype.card J)
    (short : noShortRelation A k)
    (gap : (Fintype.card I + Fintype.card J).choose (k+1) *
      Fintype.card F ^ (Fintype.card I + Fintype.card J - (k+1)) <
      (Fintype.card F-1)^(Fintype.card I + Fintype.card J)) :
    ∃ x : I → F, (∀ i, x i ≠ 0) ∧ (∀ j, A.mulVec x j ≠ 0) := by
  classical
  let G : (I → F) →ₗ[F] (I ⊕ J → F) := {
    toFun := graphWord A
    map_add' := fun x y => by funext z; cases z <;> simp [graphWord, Matrix.mulVec_add]
    map_smul' := fun c x => by funext z; cases z <;> simp [graphWord, Matrix.mulVec_smul] }
  let e := LinearEquiv.ofInjective G (fun u v h => funext fun i => congrFun h (.inl i))
  have dim : finrank F G.range = Fintype.card I := by
    rw [← e.finrank_eq, finrank_fintype_fun_eq_card]
  have good : noShort G.range k := by
    intro w orth weight
    let y := w ∘ Sum.inr
    have repr : w = dualWord A y := by
      funext j
      cases j with
      | inr j => rfl
      | inl i =>
        have h := orth (e (Pi.single i 1))
        change dotProduct w (graphWord A (Pi.single i 1)) = 0 at h
        conv at h => lhs; arg 1; rw [← Sum.elim_comp_inl_inr w]
        rw [graphWord,sumElim_dotProduct_sumElim,Matrix.dotProduct_mulVec,
          dotProduct_single_one,dotProduct_single_one] at h
        exact eq_neg_of_add_eq_zero_left h
    have yz := short y (repr ▸ weight)
    rw [repr,yz]
    funext j
    cases j <;> simp [dualWord]
  obtain ⟨w,hw⟩ := exists_full G.range k odd good (dim ▸ hk)
    (by simpa only [Fintype.card_sum] using range) (by simpa only [Fintype.card_sum] using gap)
  obtain ⟨x,hx⟩ := w.property
  refine ⟨x,fun i => ?_,fun j => ?_⟩
  · have h := hw (.inl i); rwa [← hx] at h
  · have h := hw (.inr j); rwa [← hx] at h

/-- A dimension-independent sufficient condition in terms of relative dependency length. -/
theorem matrix_full_linear (A : Matrix J I F) (k s t : ℕ) (odd : Odd k)
    (hk : k ≤ Fintype.card I) (range : k+1 ≤ Fintype.card I + Fintype.card J)
    (cover : Fintype.card I + Fintype.card J ≤ t*(k+1))
    (cert : (Fintype.card F+s)^t < s*(Fintype.card F-1)^t) (short : noShortRelation A k) :
    ∃ x : I → F, (∀ i, x i ≠ 0) ∧ (∀ j, A.mulVec x j ≠ 0) :=
  matrix_full A k odd hk range short (choose_gap _ _ _ _ range
    (linear_gap _ _ _ _ _ Fintype.one_lt_card (by omega) cover cert))

end JaegerSieve

namespace JaegerSieve
open Finset Matrix JaegerMoment

set_option maxRecDepth 12000 in
private theorem small_prime_certificate : ∀ p : Fin 80, (p.val).Prime →
    7 ≤ p.val → (p.val ≤ 61 ∨ p.val = 79) →
    (p.val+4)^(2*p.val/7) < 4*(p.val-1)^(2*p.val/7) := by decide +kernel

/-- In any dimension over an exceptional prime field, a counterexample must
have a nonzero row combination with sparse coefficients and sparse result. -/
theorem exceptional_sieve (p n : ℕ) [hp : Fact p.Prime] (hp7 : 7 ≤ p)
    (special : p ≤ 61 ∨ p = 79) (hn : 0 < n) (A : Matrix (Fin n) (Fin n) (ZMod p))
    (short : noShortRelation A (2*((n-1)/(2*p/7))+1)) :
    ∃ x : Fin n → ZMod p, (∀ i, x i ≠ 0) ∧ ∀ j, A.mulVec x j ≠ 0 := by
  let t := 2*p/7
  let d := (n-1)/t
  have ht : 2 ≤ t := by dsimp [t]; omega
  have prod : d*t ≤ n-1 := Nat.div_mul_le_self _ _
  have dl : 2*d ≤ n-1 := calc
    _ ≤ t*d := Nat.mul_le_mul_right _ ht
    _ = d*t := Nat.mul_comm _ _
    _ ≤ _ := prod
  have up : n-1 < (d+1)*t := by
    have decomp : (n-1)%t+t*d=n-1 := Nat.mod_add_div _ _
    have rem := Nat.mod_lt (n-1) (by omega : 0<t)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm d t]
    omega
  have span : n+n ≤ t*((2*d+1)+1) := by
    have h : (d+1)*t*2 = t*((2*d+1)+1) := by ring
    omega
  have cert := small_prime_certificate ⟨p,by omega⟩ hp.out hp7 special
  apply matrix_full_linear A (2*d+1) 4 t (by exact ⟨d,rfl⟩)
  · rw [Fintype.card_fin]; omega
  · rw [Fintype.card_fin]; omega
  · simpa only [Fintype.card_fin] using span
  · simpa only [ZMod.card] using cert
  · exact short

private theorem support_member {F K : Type*} [Field F] [DecidableEq F] [Fintype K]
    (v : K → F) (i : K) : i ∈ JaegerSieve.support v ↔ v i ≠ 0 := by
  exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

theorem dual_support_card {F I J : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix J I F) (y : J → F) : (support (dualWord A y)).card =
      (univ.filter fun j => y j ≠ 0).card + (univ.filter fun i => vecMul y A i ≠ 0).card := by
  classical
  have h : support (dualWord A y) = (support (vecMul y A)).disjSum (support y) := by
    apply Finset.ext
    intro i
    cases i with
    | inl i =>
      rw [inl_mem_disjSum]
      rw [support_member (dualWord A y) (.inl i),support_member (vecMul y A) i]
      exact neg_ne_zero
    | inr j =>
      rw [inr_mem_disjSum]
      rw [support_member (dualWord A y) (.inr j),support_member y j]
      rfl
  rw [h,card_disjSum,Nat.add_comm]
  rfl

end JaegerSieve

#print axioms JaegerSieve.exceptional_sieve
