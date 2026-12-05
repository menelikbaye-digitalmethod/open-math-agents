import OMAReductions.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1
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
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Module
import Mathlib.Data.Finset.Sort

-- Credit: @menelikbaye-digitalmethod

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

namespace JaegerPairs
open Finset JaegerMoment Matrix
variable {n : ℕ}

theorem card_inside (s : Finset (Fin n)) :
    (univ.filter (fun p : Pair n => p.val.1 ∈ s ∧ p.val.2 ∈ s)).card = s.card.choose 2 := by
  classical
  let X := {p : Pair n // p.val.1 ∈ s ∧ p.val.2 ∈ s}
  let Y := {t : Finset (Fin n) // t ∈ s.powersetCard 2}
  let f (p : X) : Y := ⟨{p.val.val.1,p.val.val.2},mem_powersetCard.mpr
    ⟨by simpa [insert_subset_iff] using p.property,card_pair p.val.property.ne⟩⟩
  have inj : Function.Injective f := by
    rintro ⟨⟨⟨i,j⟩,hij⟩,x⟩ ⟨⟨⟨k,l⟩,hkl⟩,y⟩ e
    have h : ({i,j} : Finset (Fin n)) = {k,l} := congrArg Subtype.val e
    have hi : i = k ∨ i = l := by
      have : i ∈ ({k,l} : Finset (Fin n)) := h ▸ mem_insert_self i _
      simpa using this
    have hj : j = k ∨ j = l := by
      have : j ∈ ({k,l} : Finset (Fin n)) := h ▸ (show j ∈ ({i,j} : Finset (Fin n)) by simp)
      simpa using this
    obtain ⟨rfl,rfl⟩ : i=k ∧ j=l := by grind
    rfl
  have sur : Function.Surjective f := by
    rintro ⟨t,ht⟩
    obtain ⟨sub,card⟩ := mem_powersetCard.mp ht
    obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp card
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact ⟨⟨⟨(i,j),lt⟩,by simpa [insert_subset_iff] using sub⟩,rfl⟩
    · refine ⟨⟨⟨(j,i),lt⟩,?_⟩,Subtype.ext (pair_comm _ _)⟩
      have h : i ∈ s ∧ j ∈ s := by simpa [insert_subset_iff] using sub
      exact h.symm
  have h := Fintype.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)
  rw [← Fintype.card_subtype]
  exact h.trans ((Fintype.card_coe (s.powersetCard 2)).trans (card_powersetCard 2 s))

theorem card_pairs (n : ℕ) : Fintype.card (Pair n) = n.choose 2 := by
  simpa using card_inside (n:=n) univ

theorem card_incident (i : Fin n) :
    (univ.filter (fun p : Pair n => i=p.val.1 ∨ i=p.val.2)).card = n-1 := by
  classical
  have outside := card_inside (univ.erase i)
  simp only [mem_erase,mem_univ,true_and,and_true,card_erase_of_mem (mem_univ i),card_univ,
    Fintype.card_fin] at outside
  have parts := Finset.card_filter_add_card_filter_not (s:=univ)
    (fun p : Pair n => i=p.val.1 ∨ i=p.val.2)
  simp only [not_or,card_univ,card_pairs] at parts
  have out : (univ.filter (fun p : Pair n => ¬ i=p.val.1 ∧ ¬ i=p.val.2)).card = (n-1).choose 2 := by
    simpa [eq_comm] using outside
  rw [out] at parts
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    have e : (m+1).choose 2 = m + m.choose 2 := by
      simpa only [Nat.choose_one_right] using Nat.choose_succ_succ m 1
    rw [e] at parts
    simp only [Nat.add_one_sub_one] at parts ⊢
    omega

theorem endpoints (f : Fin n → ℤ) :
    (∑ p : Pair n, (f p.val.1 + f p.val.2)) = (↑(n-1) : ℤ) * ∑ i, f i := by
  classical
  have per (p : Pair n) : f p.val.1 + f p.val.2 =
      ∑ i, (if i=p.val.1 ∨ i=p.val.2 then f i else 0) := by
    rw [← Finset.sum_filter]
    have eqn : univ.filter (fun i => i=p.val.1 ∨ i=p.val.2) = {p.val.1,p.val.2} := by
      ext i; simp
    rw [eqn,sum_pair p.property.ne]
  simp_rw [per]
  rw [sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_filter,Finset.sum_const,card_incident,nsmul_eq_mul]

theorem overlap_total {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (A : Matrix (Fin n) (Fin n) F) :
    (∑ p : Pair n, (supportPositions (A.col p.val.1) ∩ supportPositions (A.col p.val.2)).card) =
      ∑ i, (supportPositions (A i)).card.choose 2 := by
  classical
  have per (p : Pair n) :
      (supportPositions (A.col p.val.1) ∩ supportPositions (A.col p.val.2)).card =
        ∑ i, if p.val.1 ∈ supportPositions (A i) ∧ p.val.2 ∈ supportPositions (A i) then 1 else 0 := by
    rw [← sum_filter]
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
    congr 1
    ext i
    simp only [mem_inter,mem_filter,mem_univ,true_and]
    change (i ∈ supportPositions (A.col p.val.1) ∧ i ∈ supportPositions (A.col p.val.2)) ↔
      (p.val.1 ∈ supportPositions (A i) ∧ p.val.2 ∈ supportPositions (A i))
    have mem (v : Fin n → F) (k : Fin n) : k ∈ supportPositions v ↔ v k ≠ 0 :=
      ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    rw [mem,mem,mem,mem]
    rfl
  simp_rw [per]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter]
  simp [card_inside]

end JaegerPairs

namespace JaegerPairs
open JaegerMoment JaegerMatrix Finset Matrix

theorem histogram {T : Type*} [Fintype T] (n : ℕ) (v : T → ℕ) (bound : ∀ i, v i ≤ n) (f : ℕ → ℤ) :
    ∑ i, f (v i) = ∑ k ∈ range (n+1), f k * ↑((univ.filter (fun i => v i = k)).card) := by
  classical
  have maps : Set.MapsTo v (↑(univ : Finset T)) (↑(range (n+1))) :=
    fun i _ => mem_range.mpr (Nat.lt_succ_of_le (bound i))
  rw [← sum_fiberwise_of_maps_to maps]
  apply sum_congr rfl
  intro k _
  calc
    _ = ∑ _i ∈ univ.filter (fun i => v i=k), f k := by
      apply sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]
    _ = _ := by simp [mul_comm]

private theorem bound {n} (v : Fin n → F) : (supportPositions v).card ≤ n := by
  simpa using (supportPositions v).card_le_univ

theorem col_hist {n} (A : Mat n) (f : ℕ → ℤ) :
    4 * ∑ i, f (supportPositions (A.col i)).card =
      ∑ k ∈ range (n+1), f k * ↑(W A (1,k)) := by
  rw [histogram n _ (fun i => bound (A.col i)) f,Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  rw [show W A (1,k) = _ from weight_one_columns A k]
  simp only [ZMod.card,Nat.cast_mul]
  norm_num
  ring

theorem sum_hist {n} (A : Mat n) (f : ℕ → ℤ) :
    4 * ∑ p : Pair n, ∑ c : UnitVal F,
      f (supportPositions (A.col p.val.1 + c.val • A.col p.val.2)).card =
      ∑ k ∈ range (n+1), f k * ↑(W A (2,k)) := by
  have one (p : Pair n) : (∑ c : UnitVal F,
      f (supportPositions (A.col p.val.1 + c.val • A.col p.val.2)).card) =
      ∑ k ∈ range (n+1), f k * ↑(ratioCount A p k) :=
    histogram (T:=UnitVal F) n
      (fun c => (supportPositions (A.col p.val.1 + c.val • A.col p.val.2)).card)
      (fun c => bound (A.col p.val.1 + c.val • A.col p.val.2)) f
  simp_rw [one]
  rw [sum_comm,Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  rw [show W A (2,k) = _ from weight_two A k]
  simp only [ZMod.card,Nat.cast_mul,Nat.cast_sum,← Finset.mul_sum]
  norm_num
  ring

theorem overlap_hist {n} (A : Mat n) :
    4 * ∑ p : Pair n, (↑(supportPositions (A.col p.val.1) ∩ supportPositions (A.col p.val.2)).card : ℤ) =
    ∑ k ∈ range (n+1), (↑(k.choose 2) : ℤ) * ↑(W A.transpose (1,k)) := by
  rw [← Nat.cast_sum,overlap_total,Nat.cast_sum]
  exact col_hist A.transpose (fun k => ↑(k.choose 2))

def pairScore {n} (A : Mat n) (p : Pair n) (c ov : ℤ) (f g : ℕ → ℤ) : ℤ :=
  c + 4*(f (supportPositions (A.col p.val.1)).card + f (supportPositions (A.col p.val.2)).card +
    (∑ r : UnitVal F, g (supportPositions (A.col p.val.1 + r.val • A.col p.val.2)).card) +
    ov * ↑(supportPositions (A.col p.val.1) ∩ supportPositions (A.col p.val.2)).card)

theorem score_total {n} (A : Mat n) (c ov : ℤ) (f g : ℕ → ℤ) :
    (∑ p : Pair n, pairScore A p c ov f g) =
      ↑(n.choose 2)*c + ↑(n-1)*(∑ k ∈ range (n+1), f k * ↑(W A (1,k))) +
      (∑ k ∈ range (n+1), g k * ↑(W A (2,k))) +
      ov*(∑ k ∈ range (n+1), (↑(k.choose 2) : ℤ) * ↑(W A.transpose (1,k))) := by
  simp only [pairScore,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,card_pairs,nsmul_eq_mul,Nat.cast_ofNat]
  rw [← col_hist,← sum_hist,← overlap_hist]
  have h := endpoints (fun i => f (supportPositions (A.col i)).card)
  simp only [sum_add_distrib] at h
  linear_combination 4*h

end JaegerPairs

namespace JaegerPairs
open JaegerMatrix JaegerMoment Finset Matrix

def lost {n} (u v : Fin n → F) (c : F) :=
  (univ.filter fun i => v i ≠ 0 ∧ -u i / v i = c).card

private theorem four_elems : (univ.filter (fun c : F => c ≠ 0)) = {1,2,3,4} := by
  decide +kernel

theorem sum_lost {n} (u v : Fin n → F) :
    lost u v 1 + lost u v 2 + lost u v 3 + lost u v 4 =
    (supportPositions u ∩ supportPositions v).card := by
  classical
  let s := univ.filter (fun i => v i ≠ 0)
  let t := univ.filter (fun c : F => c ≠ 0)
  let ratio := fun i => -u i / v i
  have per (c : F) : (s.filter (fun i => ratio i = c)).card = lost u v c := by
    congr 1
    ext i
    simp [s,ratio,lost]
  have all := sum_card_fiberwise_eq_card_filter s t ratio
  have last : s.filter (fun i => ratio i ∈ t) = supportPositions u ∩ supportPositions v := by
    ext i
    simp [s,t,ratio,supportPositions,div_ne_zero_iff,and_comm,and_left_comm]
  rw [last] at all
  simp_rw [per] at all
  change (∑ c ∈ univ.filter (fun c : F => c ≠ 0), lost u v c) = _ at all
  rw [four_elems] at all
  have h12 : (1:F) ≠ 2 := by decide
  have h13 : (1:F) ≠ 3 := by decide
  have h14 : (1:F) ≠ 4 := by decide
  have h23 : (2:F) ≠ 3 := by decide
  have h24 : (2:F) ≠ 4 := by decide
  have h34 : (3:F) ≠ 4 := by decide
  simpa [h12,h13,h14,h23,h24,h34,add_assoc] using all

structure Shape where
  unused : ℕ
  firstOnly : ℕ
  secondOnly : ℕ
  one : ℕ
  two : ℕ
  three : ℕ
  four : ℕ
  deriving DecidableEq, Repr

def Shape.overlap (s : Shape) := s.one + s.two + s.three + s.four
def Shape.unionSize (s : Shape) := s.firstOnly + s.secondOnly + s.overlap
def Shape.total (s : Shape) := s.unused + s.unionSize
def Shape.left (s : Shape) := s.firstOnly + s.overlap
def Shape.right (s : Shape) := s.secondOnly + s.overlap

def shapeOf {n} (u v : Fin n → F) : Shape :=
  let a := supportPositions u
  let b := supportPositions v
  ⟨n-(a ∪ b).card,a.card-(a ∩ b).card,b.card-(a ∩ b).card,
    lost u v 1,lost u v 2,lost u v 3,lost u v 4⟩

theorem shape_spec {n} (u v : Fin n → F) :
    let s := shapeOf u v
    s.total = n ∧ s.left = (supportPositions u).card ∧ s.right = (supportPositions v).card ∧
      s.overlap = (supportPositions u ∩ supportPositions v).card ∧
      s.unionSize = (supportPositions u ∪ supportPositions v).card := by
  let a := supportPositions u
  let b := supportPositions v
  have ha : (a ∩ b).card ≤ a.card := card_le_card inter_subset_left
  have hb : (a ∩ b).card ≤ b.card := card_le_card inter_subset_right
  have hu : (a ∪ b).card ≤ n := by simpa using (a ∪ b).card_le_univ
  have both := card_union_add_card_inter a b
  have h : (shapeOf u v).overlap = (a ∩ b).card := sum_lost u v
  change n-(a ∪ b).card + ((a.card-(a ∩ b).card) + (b.card-(a ∩ b).card) + (shapeOf u v).overlap) = n ∧
    a.card-(a ∩ b).card + (shapeOf u v).overlap = a.card ∧
    b.card-(a ∩ b).card + (shapeOf u v).overlap = b.card ∧
    (shapeOf u v).overlap = (a ∩ b).card ∧
    a.card-(a ∩ b).card + (b.card-(a ∩ b).card) + (shapeOf u v).overlap = (a ∪ b).card
  rw [h]
  omega

theorem ratio_weight {n} (u v : Fin n → F) (c : F) :
    (supportPositions (u + c • v)).card = (shapeOf u v).unionSize - lost u v c := by
  have h := column_cancellations u v c
  change (supportPositions (u + c • v)).card + lost u v c = _ at h
  rw [(shape_spec u v).2.2.2.2]
  omega

end JaegerPairs

namespace JaegerPairs
open JaegerMatrix JaegerMoment Finset

structure Score where
  const : ℤ
  overlap : ℤ
  columns : List ℤ
  sums : List ℤ
  deriving Inhabited, Repr

def Score.col (q : Score) (k : ℕ) := q.columns[k]?.getD 0
def Score.summand (q : Score) (k : ℕ) := q.sums[k]?.getD 0
def shapeScore (q : Score) (s : Shape) : ℤ :=
  q.const + 4*(q.col s.left + q.col s.right +
    (q.summand (s.unionSize-s.one) + q.summand (s.unionSize-s.two) +
      q.summand (s.unionSize-s.three) + q.summand (s.unionSize-s.four)) +
    q.overlap * ↑s.overlap)

def splits (n : ℕ) (f : ℕ → ℕ → Bool) : Bool := (List.range (n+1)).all fun x => f x (n-x)
def everyShape (n : ℕ) (f : Shape → Bool) : Bool :=
  splits n fun a n => splits n fun b n => splits n fun c n =>
    splits n fun d n => splits n fun e n => splits n fun k l => f ⟨a,b,c,d,e,k,l⟩
def passes (q : Score) : Bool := everyShape 11 fun s =>
  decide (s.left < 4 ∨ s.right < 4 ∨ 0 ≤ shapeScore q s)

private theorem split_sound (f : ℕ → ℕ → Bool) (a b : ℕ) (h : splits (a+b) f = true) :
    f a b = true := by
  have g := List.all_eq_true.mp h a (List.mem_range.mpr (by omega))
  simpa using g
theorem every_shape_sound (f : Shape → Bool) (s : Shape) (h : everyShape s.total f = true) :
    f s = true := by
  obtain ⟨a,b,c,d,e,k,l⟩ := s
  change splits (a+(b+c+(d+e+k+l))) _ = true at h
  rw [show a+(b+c+(d+e+k+l)) = a+(b+(c+(d+(e+(k+l))))) by omega] at h
  have h1 := split_sound _ a (b+(c+(d+(e+(k+l))))) h
  have h2 := split_sound _ b (c+(d+(e+(k+l)))) h1
  have h3 := split_sound _ c (d+(e+(k+l))) h2
  have h4 := split_sound _ d (e+(k+l)) h3
  have h5 := split_sound _ e (k+l) h4
  exact split_sound _ k l h5

private def u1 : UnitVal F := ⟨1,by decide⟩
private def u2 : UnitVal F := ⟨2,by decide⟩
private def u3 : UnitVal F := ⟨3,by decide⟩
private def u4 : UnitVal F := ⟨4,by decide⟩
private theorem four_units (f : F → ℤ) :
    (∑ r : UnitVal F, f r.val) = f 1 + f 2 + f 3 + f 4 := by
  have all : (univ : Finset (UnitVal F)) = {u1,u2,u3,u4} := by decide +kernel
  rw [all]
  have h12 : u1 ≠ u2 := by decide
  have h13 : u1 ≠ u3 := by decide
  have h14 : u1 ≠ u4 := by decide
  have h23 : u2 ≠ u3 := by decide
  have h24 : u2 ≠ u4 := by decide
  have h34 : u3 ≠ u4 := by decide
  rw [sum_insert (by simp [h12,h13,h14]),sum_insert (by simp [h23,h24]),sum_pair h34]
  change f 1 + (f 2 + (f 3 + f 4)) = _
  ring

theorem actual_score {n} (A : Mat n) (p : Pair n) (q : Score) :
    pairScore A p q.const q.overlap q.col q.summand =
      shapeScore q (shapeOf (A.col p.val.1) (A.col p.val.2)) := by
  let u := A.col p.val.1
  let v := A.col p.val.2
  let s := shapeOf u v
  have spec := shape_spec u v
  unfold pairScore shapeScore
  rw [spec.2.1,spec.2.2.1,spec.2.2.2.1]
  have sums := four_units (fun c => q.summand (supportPositions (u+c • v)).card)
  simp only [ratio_weight] at sums
  change q.const+4*(q.col _ + q.col _ + (∑ r : UnitVal F, q.summand (supportPositions (u+r.val • v)).card) + _) = _
  simp_rw [ratio_weight]
  rw [sums]
  rfl

theorem nonnegative_pairs (q : Score) (hq : passes q = true) (A : Mat 11)
    (dense : ∀ i, 4 ≤ (supportPositions (A.col i)).card) (p : Pair 11) :
    0 ≤ pairScore A p q.const q.overlap q.col q.summand := by
  let s := shapeOf (A.col p.val.1) (A.col p.val.2)
  have h := shape_spec (A.col p.val.1) (A.col p.val.2)
  have checked := every_shape_sound
    (fun t => decide (t.left < 4 ∨ t.right < 4 ∨ 0 ≤ shapeScore q t)) s
    (by rw [show s.total = 11 from h.1]; exact hq)
  rcases of_decide_eq_true checked with left|right|ok
  · exact False.elim ((not_lt_of_ge (h.2.1 ▸ dense p.val.1)) left)
  · exact False.elim ((not_lt_of_ge (h.2.2.1 ▸ dense p.val.2)) right)
  · rw [actual_score]; exact ok

end JaegerPairs

namespace JaegerPairs

/-- The two arrays give lower bounds on the sum of two or four cancellation
scores when the union has size k and exactly t entries cancel in total. -/
structure Bounds where
  pair : Array ℤ
  four : Array ℤ

def Bounds.twoAt (b : Bounds) (k t : ℕ) : ℤ := b.pair[k*(k+1)/2+t]?.getD 0
def Bounds.fourAt (b : Bounds) (k t : ℕ) : ℤ := b.four[k*(k+1)/2+t]?.getD 0
def through (n : ℕ) (f : ℕ → Bool) := (List.range (n+1)).all f

def fastCheck (q : Score) (b : Bounds) : Bool :=
  through 11 fun k =>
    through k fun t =>
      (through t fun i => decide (
        b.twoAt k t ≤ q.summand (k-i) + q.summand (k-(t-i)) ∧
        b.fourAt k t ≤ b.twoAt k i + b.twoAt k (t-i))) &&
      (through (k-t) fun a =>
        let x := a+t
        let y := (k-t-a)+t
        decide (x < 4 ∨ y < 4 ∨ 0 ≤ q.const + 4*(q.col x + q.col y + b.fourAt k t + q.overlap*↑t)))

private theorem extract {n} {f : ℕ → Bool} (h : through n f = true) {i} (hi : i ≤ n) : f i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr (Nat.lt_succ_of_le hi))

theorem fast_sound (q : Score) (b : Bounds) (h : fastCheck q b = true) (s : Shape)
    (size : s.total = 11) (left : 4 ≤ s.left) (right : 4 ≤ s.right) :
    0 ≤ shapeScore q s := by
  let k := s.unionSize
  let t := s.overlap
  have hk : k ≤ 11 := by change s.unused+k=11 at size; omega
  have ht : t ≤ k := by change t ≤ s.firstOnly+s.secondOnly+t; omega
  have table (j : ℕ) (hj : j ≤ k) := Bool.and_eq_true_iff.mp (extract (extract h hk) hj)
  have split (j i : ℕ) (hj : j ≤ k) (hi : i ≤ j) :
      b.twoAt k j ≤ q.summand (k-i)+q.summand (k-(j-i)) ∧
      b.fourAt k j ≤ b.twoAt k i + b.twoAt k (j-i) := of_decide_eq_true (extract (table j hj).1 hi)
  have decomp : t = (s.one+s.two)+(s.three+s.four) := by simp [t,Shape.overlap,Nat.add_assoc]
  have c12 := (split (s.one+s.two) s.one (by omega) (by omega)).1
  have c34 := (split (s.three+s.four) s.three (by omega) (by omega)).1
  have c4 := (split t (s.one+s.two) ht (by omega)).2
  rw [Nat.add_sub_cancel_left] at c12 c34
  rw [show t-(s.one+s.two) = s.three+s.four by omega] at c4
  have kl : k = s.firstOnly+s.secondOnly+t := rfl
  have idx := extract (table t ht).2 (show s.firstOnly ≤ k-t by omega)
  have good : 0 ≤ q.const + 4*(q.col s.left + q.col s.right + b.fourAt k t + q.overlap*↑t) := by
    have g : s.left < 4 ∨ s.right < 4 ∨ 0 ≤ q.const + 4*(q.col s.left + q.col s.right +
        b.fourAt k t + q.overlap*↑t) := by
      have eqn : k-t-s.firstOnly = s.secondOnly := by omega
      simpa only [eqn,Shape.left,Shape.right] using of_decide_eq_true idx
    omega
  change 0 ≤ q.const+4*(q.col s.left+q.col s.right+
    (q.summand (k-s.one)+q.summand (k-s.two)+q.summand (k-s.three)+q.summand (k-s.four))+q.overlap*↑t)
  linarith only [good,c12,c34,c4]

theorem passes_of_fast (q : Score) (b : Bounds) (h : fastCheck q b = true) : passes q = true := by
  simp only [passes,everyShape,splits,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  intro a ha z hz c hc d hd e he i hi
  let s : Shape := ⟨a,z,c,d,e,i,11-a-z-c-d-e-i⟩
  change s.left < 4 ∨ s.right < 4 ∨ 0 ≤ shapeScore q s
  by_cases l : s.left < 4
  · exact Or.inl l
  by_cases r : s.right < 4
  · exact Or.inr (Or.inl r)
  refine Or.inr (Or.inr (fast_sound q b h s ?_ (by omega) (by omega)))
  change a + (z+c+(d+e+i+(11-a-z-c-d-e-i))) = 11
  omega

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
private theorem all_smaller (m : ℕ) (hm : m < 11) : Good m := f5_through_ten m (by omega)

theorem four_col_generic {m : ℕ} (A : Mat (m+1)) (ha : IsUnit A.det) (no : ¬ Witness A) (i : Fin (m+1)) (smallDim : Good m) :
    4 ≤ (supportPositions (A.col i)).card := by
  classical
  by_contra! small
  apply no
  let v : Fin (m+1) → F := Pi.single i 1
  have nz : v ≠ 0 := by
    intro z
    have h := congrFun z i
    simpa [v] using h
  have one : supportPositions v = {i} := by
    ext j
    by_cases h : j=i
    · subst j; simp [supportPositions,v]
    · simp [supportPositions,v,Pi.single_apply,h,Ne.symm h]
  apply JaegerPrimal.transfer_sparse_direction A ha v nz _ smallDim
  change (supportPositions v).card + (supportPositions (A.mulVec v)).card < Fintype.card F
  rw [one,card_singleton,show A.mulVec v = A.col i from Matrix.mulVec_single_one A i,ZMod.card]
  omega

end JaegerMatrix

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

namespace JaegerMatrix
open JaegerMoment Matrix

private theorem all_dense_of_smaller {m : ℕ} (hm : 0 < m) (small : Good m)
    (A : Mat (m+1)) (ha : IsUnit A.det) (no : ¬ Witness A) (o : Ori) (i : Fin (m+1)) :
    4 ≤ (supportPositions ((matrixOf A o).col i)).card := by
  have ab := A.mul_nonsing_inv ha
  have ba := A.nonsing_inv_mul ha
  have hi := A.isUnit_nonsing_inv_det ha
  have invNo : ¬ Witness A⁻¹ := by
    rintro ⟨x,y,hx,hy,hxy⟩
    apply no
    refine ⟨y,x,hy,hx,?_⟩
    rw [← hxy,Matrix.mulVec_mulVec,ab,Matrix.one_mulVec]
  cases o with
  | direct => exact four_col_generic A ha no i small
  | inverse => exact four_col_generic A⁻¹ hi invNo i small
  | trans => exact four_row_generic A A⁻¹ ab ba no i hm small
  | invTrans => exact four_row_generic A⁻¹ A ba ab invNo i hm small

theorem all_dense (A : Mat 11) (ha : IsUnit A.det) (no : ¬ Witness A) (o : Ori) (i : Fin 11) :
    4 ≤ (supportPositions ((matrixOf A o).col i)).card :=
  all_dense_of_smaller (m:=10) (by decide) (f5_through_ten 10 (by decide)) A ha no o i

end JaegerMatrix

namespace JaegerLP
open JaegerCounting JaegerMatrix JaegerPairs Finset
abbrev Coefs := Bool → ℕ × ℕ → ℤ
def line (o : Ori) (i : ℕ) (f : ℕ → ℤ) (b : Bool) (p : ℕ × ℕ) : ℤ :=
  match o with
  | .direct => if b=false ∧ p.1=i then f p.2 else 0
  | .inverse => if b=false ∧ p.2=i then f p.1 else 0
  | .trans => if b=true ∧ p.2=i then f p.1 else 0
  | .invTrans => if b=true ∧ p.1=i then f p.2 else 0

private theorem horizontal (T : Table) (n i : ℕ) (hi : i ≤ n) (f : ℕ → ℤ) :
    (∑ p ∈ grid n, (if p.1=i then f p.2 else 0) * ↑(T p)) =
      ∑ j ∈ range (n+1), f j * ↑(T (i,j)) := by
  rw [grid,Finset.sum_product]
  rw [sum_eq_single i]
  · simp
  · intro b _ hbi; simp [hbi]
  · simp [Nat.lt_succ_of_le hi]
private theorem vertical (T : Table) (n i : ℕ) (hi : i ≤ n) (f : ℕ → ℤ) :
    (∑ p ∈ grid n, (if p.2=i then f p.1 else 0) * ↑(T p)) =
      ∑ j ∈ range (n+1), f j * ↑(T (j,i)) := by
  rw [grid,Finset.sum_product,sum_comm,sum_eq_single i]
  · simp
  · intro b _ hbi; simp [hbi]
  · simp [Nat.lt_succ_of_le hi]

theorem eval_line (W V : Table) (o : Ori) {n i : ℕ} (hi : i ≤ n) (f : ℕ → ℤ) :
    eval n (line o i f) W V = ∑ k ∈ range (n+1), f k * ↑(cellOf W V o i k) := by
  cases o <;>
    simp only [eval,line,cellOf,Bool.false_eq_true,Bool.true_eq_false,true_and,false_and,
      and_true,and_false,if_true,if_false,zero_mul,sum_const_zero,zero_add,add_zero] <;>
    first | apply horizontal _ _ _ hi | apply vertical _ _ _ hi

def add (f g : Coefs) : Coefs := fun b p => f b p + g b p
def scale (a : ℤ) (f : Coefs) : Coefs := fun b p => a*f b p
def zero : Coefs := fun _ _ => 0

theorem eval_add (n : ℕ) (W V : Table) (f g : Coefs) :
    eval n (add f g) W V = eval n f W V + eval n g W V := by
  simp only [eval,add,add_mul,Finset.sum_add_distrib]
  ring
theorem eval_scale (n : ℕ) (W V : Table) (a : ℤ) (f : Coefs) :
    eval n (scale a f) W V = a * eval n f W V := by
  simp only [eval,scale,mul_assoc,← Finset.mul_sum,mul_add]
theorem eval_zero (n : ℕ) (W V : Table) : eval n zero W V = 0 := by simp [eval,zero]

def profile (n : ℕ) (o : Ori) (ov : ℤ) (f g : ℕ → ℤ) : Coefs :=
  add (add (scale (↑(n-1)) (line o 1 f)) (line o 2 g))
    (scale ov (line o.transpose 1 (fun k => ↑(k.choose 2))))

theorem eval_profile (A : Mat 11) (ha : IsUnit A.det) (o : Ori) (c ov : ℤ) (f g : ℕ → ℤ) :
    eval 11 (profile 11 o ov f g) (W A) (V A) + 55*c =
      ∑ p : Pair 11, pairScore (matrixOf A o) p c ov f g := by
  rw [score_total,oriented_transpose]
  simp only [profile,eval_add,eval_scale]
  rw [eval_line (W A) (V A) o (by decide : 1 ≤ 11),
    eval_line (W A) (V A) o (by decide : 2 ≤ 11),
    eval_line (W A) (V A) o.transpose (by decide : 1 ≤ 11)]
  simp only [oriented_cell A ha]
  rw [show Nat.choose 11 2 = 55 by decide]
  norm_num
  ring

end JaegerLP

namespace JaegerLP
open JaegerCounting JaegerMatrix JaegerPairs Finset

abbrev Scores := List (Ori × Score)
def profiles : Scores → Coefs
  | [] => zero
  | (o,q)::l => add (profile 11 o q.overlap q.col q.summand) (profiles l)
def constants : Scores → ℤ
  | [] => 0
  | (_,q)::l => 55*q.const + constants l

def Dense (A : Mat 11) := ∀ o i, 4 ≤ (JaegerMoment.supportPositions ((matrixOf A o).col i)).card

theorem profile_positive (A : Mat 11) (ha : IsUnit A.det) (dense : Dense A) (s : Scores)
    (h : ∀ z ∈ s, passes z.2 = true) :
    0 ≤ eval 11 (profiles s) (W A) (V A) + constants s := by
  induction s with
  | nil => simp [profiles,constants,eval_zero]
  | cons z s ih =>
    obtain ⟨o,q⟩ := z
    have hq := h (o,q) (List.mem_cons_self ..)
    have h1 := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have h2 := Finset.sum_nonneg (s:=univ) (fun p _ =>
      nonnegative_pairs q hq (matrixOf A o) (dense o) p)
    rw [← eval_profile A ha] at h2
    simp only [profiles,constants,eval_add]
    linarith only [h1,h2]

structure Cut where
  o : Ori
  k : ℕ
  upper : Bool
  limit : ℕ
  mult : ℤ
def Cut.holds (W V : Table) (b : Cut) : Prop :=
  if b.upper then cellOf W V b.o 1 b.k ≤ 4*b.limit else 4*b.limit ≤ cellOf W V b.o 1 b.k
def Cut.ok (b : Cut) : Bool :=
  decide (b.k ≤ 11) && (if b.upper then decide (0 ≤ b.mult) else decide (b.mult ≤ 0))
def Cut.cf (b : Cut) : Coefs := line b.o 1 (fun k => if k=b.k then b.mult else 0)
def Cut.cost (b : Cut) : ℤ := b.mult*(4*↑b.limit)
def cuts : List Cut → Coefs
  | [] => zero
  | b::l => add b.cf (cuts l)
def costs : List Cut → ℤ
  | [] => 0
  | b::l => b.cost + costs l

theorem one_cut (W V : Table) (b : Cut) (ok : b.ok = true) (holds : b.holds W V) :
    eval 11 b.cf W V ≤ b.cost := by
  obtain ⟨hk,hm⟩ := Bool.and_eq_true_iff.mp ok
  have range : b.k ≤ 11 := of_decide_eq_true hk
  rw [Cut.cf,eval_line _ _ _ (by decide : 1 ≤ 11)]
  rw [sum_eq_single b.k]
  · simp only [if_true]
    unfold Cut.cost
    cases hu : b.upper
    · simp [Cut.holds,hu] at holds
      simp [hu] at hm
      apply mul_le_mul_of_nonpos_left _ hm
      exact_mod_cast holds
    · simp [Cut.holds,hu] at holds
      simp [hu] at hm
      apply mul_le_mul_of_nonneg_left _ hm
      exact_mod_cast holds
  · intro k _ h; simp [h]
  · simp [Nat.lt_succ_of_le range]

theorem cuts_upper (W V : Table) (l : List Cut) (hok : ∀ b ∈ l, b.ok = true)
    (hh : ∀ b ∈ l, b.holds W V) : eval 11 (cuts l) W V ≤ costs l := by
  induction l with
  | nil => simp [cuts,costs,eval_zero]
  | cons b l ih =>
    exact (eval_add _ _ _ _ _).le.trans (add_le_add
      (one_cut W V b (hok b (List.mem_cons_self ..)) (hh b (List.mem_cons_self ..)))
      (ih (fun c hc => hok c (List.mem_cons_of_mem _ hc)) (fun c hc => hh c (List.mem_cons_of_mem _ hc))))

structure Leaf where
  base : Certificate
  scores : Scores
  limits : List Cut
def Leaf.mixed (l : Leaf) := add (add (scale 4 (combined 11 l.base)) (scale (-4) (profiles l.scores))) (cuts l.limits)
def Leaf.rhs (l : Leaf) := 4*total 11 l.base + 4*constants l.scores + costs l.limits
def allowed11 (r : Rule) : Bool := allowed 11 r || decide (r = .zero false 3 3)
def Leaf.checked (l : Leaf) : Bool :=
  decide (l.rhs < 0) && l.base.all (fun z => allowed11 z.2) && l.limits.all Cut.ok &&
    decide (∀ p ∈ grid 11, 0 ≤ l.mixed false p ∧ 0 ≤ l.mixed true p)

theorem leaf_impossible (A : Mat 11) (ha : IsUnit A.det) (no : ¬ Witness A) (dense : Dense A) (l : Leaf)
    (checked : l.checked = true) (scores : ∀ z ∈ l.scores, passes z.2 = true)
    (bounds : ∀ b ∈ l.limits, b.holds (W A) (V A)) : False := by
  obtain ⟨pre,pos⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨pre,cok⟩ := Bool.and_eq_true_iff.mp pre
  obtain ⟨neg,base⟩ := Bool.and_eq_true_iff.mp pre
  have small (m) (hm : m < 11) : Good m := f5_through_ten m (by omega)
  have valid (z) (hz : z ∈ l.base) : Valid 11 (W A) (V A) z.2 := by
    have ok := List.all_eq_true.mp base z hz
    rcases Bool.or_eq_true_iff.mp (show allowed11 z.2 = true from ok) with h|h
    · exact valid_of_allowed A ha no small _ h
    · rw [show z.2 = .zero false 3 3 from of_decide_eq_true h]
      exact rectangle A ha no small
  have allpos : ∀ p ∈ grid 11, 0 ≤ l.mixed false p ∧ 0 ≤ l.mixed true p := of_decide_eq_true pos
  have h0 : 0 ≤ eval 11 l.mixed (W A) (V A) := add_nonneg
    (sum_nonneg fun p hp => mul_nonneg (allpos p hp).1 (Int.natCast_nonneg _))
    (sum_nonneg fun p hp => mul_nonneg (allpos p hp).2 (Int.natCast_nonneg _))
  simp only [Leaf.mixed,eval_add,eval_scale,sum_valid _ _ _ valid] at h0
  have h1 := profile_positive A ha dense l.scores scores
  have h2 := cuts_upper (W A) (V A) l.limits (List.all_eq_true.mp cok) bounds
  have h3 : l.rhs < 0 := of_decide_eq_true neg
  unfold Leaf.rhs at h3
  linarith only [h0,h1,h2,h3]

end JaegerLP

namespace JaegerLP
open JaegerPairs
def q0 : Score := ⟨-1271759944369733702520, 571284079992775982900, [0, 0, 0, 0, 370404496994095876845, 303510003922177570995, 14429982170255854635, -52464510901662451215, -314572305790914149775, -626478441873894558105, -967901739027714524805, -1345148534576327054475], [0, 0, 0, 0, -639738335288236656360, -217506242009376307680, 0, 0, 0, 0, 0, 0]⟩
def q1 : Score := ⟨-1458387584003036706864, 555034529605691518490, [0, 0, 0, 0, 369088256079634786896, 315193403317384052574, 39113021875129907742, -14781830887120826580, -263889985466704953612, -562796481240017790414, -891220138084170185586, -1255467293323115143728], [0, 0, 0, 0, -614416347044257102086, -195434163842813646288, 0, 0, 0, 0, 0, 2572617702061304100]⟩
def q2 : Score := ⟨0, 244572460832059464450, [0, 0, 0, 0, 202705843738942202100, 365232633593713278300, 224181320429008677300, 14871687888125363100, 0, 0, 0, 0], [0, 0, 0, -345925382701530565500, 0, 0, 0, 0, -101352921869471101050, -141984619333163870100, -106721791041987719850, 0]⟩
def q3 : Score := ⟨0, 228322910444975000040, [0, 0, 0, 0, 183206383274440844808, 358732813438879492536, 230681140583842463064, 34371148352626720392, 0, 0, 0, 0], [0, 0, 0, -319926102082195422444, 0, 0, 0, 0, -91603191637220422404, -135484799178330084336, -103471880964570826968, 0]⟩
def q4 : Score := ⟨-31525972067004638203504266156578712, 11027044402772378725332819809501510, [0, 0, 0, 0, 7884206462378710088980378154154951, 6726469804666364797251750129635343, 1155023212084794753624316409509335, -2713445627550538104311615010273, -4992668757224836775181956514285081, -10938789336106738843438245078427089, -17484426995797519433702634105170697, -24752351049592256647035410800954305], [0, 0, 0, 0, -12369857657357366361841067190582114, -3858480144251297717559947625923412, 0, 0, 0, 0, 0, 0]⟩
def q5 : Score := ⟨-4604050867880376421016940376205160, 8390292010717179102160853789430010, [0, 0, 0, 0, 4119930713234124809963005127164057, 3389585368832138864414594047396049, 0, -3166262268020205701933359065547967, -8401879417188124563533771367523975, -14789521243911299442423344941435983, -21967680481816561501185754628563991, -30057987156382159972603322763883999], [0, 0, 0, 0, -9979917851991221494441694809557214, -2319971185676028337829252099895212, 0, 0, 0, 0, 0, 49336067939043749306147258108800]⟩
def q6 : Score := ⟨0, 4500427463562228481279165600173510, [0, 0, 0, 0, 3863236092244343631637358158365012, 7413831570345508415422931107602204, 4791544370405364801227455825824996, 946688706828172223497159046095788, 0, 0, 0, 0], [0, 0, 0, -6432045509684400297097844679356016, 0, 0, 0, 0, -1931618046122171815818679079182506, -2819266915647463011765072316491804, -2163695115662427108216203496047502, 0]⟩
def q7 : Score := ⟨0, 5466164997188153676821829169974010, [0, 0, 0, 0, 1686830407879452951100930105600812, 5983724199530915895146538432213604, 4836720366052424063691449498666396, 0, -5522107711584637374224664374508020, 0, 0, 0], [0, 0, 0, -6309580201127880152372294222774416, 0, 0, 0, 0, -843415203939726475550465052800406, -1917638651852592211561867134453604, -1630887693482969253698094901066802, 0]⟩
def q8 : Score := ⟨-1094572197568985781204203838433912, 2458888728936900701645011795229670, [0, 0, 0, 0, 1196750167121455516600254772155243, 963293485076543478302548695363507, 0, -980284164217900355349979739755965, -2519446251821607572973461627683701, -4392484943103208832161165189723437, -6494629202638626480293737703635173, -8861129507785786535227152483210909], [0, 0, 0, 0, -2930488879638338839045449922207238, -705056832746350175698144203769304, 0, 0, 0, 0, 0, 14294261622172821012693981802300]⟩
def q9 : Score := ⟨-5071084824717254766153500445516800, 3149368590697044691128708876821500, [0, 0, 0, 0, 1979612976089988494514555376595200, 1267771206179313691538375111379200, 0, -711841769910674802976180265216000, -2330931380565705457959080651175400, -4245976541248033300000693955487300, -6353614461621348038453682592116500, -8689425804285528705218025359795800], [0, 0, 0, 0, -3644271834719541814757347720970300, -1206745013933171926604819109364800, 0, 0, 0, 0, 0, 0]⟩
def q10 : Score := ⟨0, 1611426330760081322499759229277670, [0, 0, 0, 0, 521557543776737816293537697277204, 1745081394635044646781565704319068, 1390869902440022547555292416640932, 0, -1654877012982629047831089398075340, 0, 0, 0], [0, 0, 0, -1872205102648450230646528077916272, 0, 0, 0, 0, -260778771888368908146768848638602, -566659734602945615768775850399068, -478106861554190090962207528479534, 0]⟩
def q11 : Score := ⟨0, 1579895600779187037312368247235600, [0, 0, 0, 0, 1148867337704825654390612869986720, 2108154785980836085112648585751040, 1328680803575509724306026117444160, 0, -1441373406780201169915399142873600, 0, 0, 0], [0, 0, 0, -2154329269631599864507674682228960, 0, 0, 0, 0, -574433668852412827195306434993360, -814255530921415434875815363934440, -619387035320083844674159746857720, 0]⟩
def q12 : Score := ⟨0, 53446501328310863542394737065138671875, [0, 0, 0, 0, 34341508961324327157097222212932031250, 20030738848801585382575878398086718750, -4082960356018155617643819626524218750, -35439187351735448341300015139963281250, -74175633017840734236865291828480468750, -119695599124816879288665640162075781250, -169575345074967582625023733666374218750, -224477690927875988836646876103875781250], [0, 0, 0, 0, -67039563280842341677313012217893359375, -27903832065054219909439618967600000000, -2638045857474260801832007151349609375, 0, 0, 0, 0, 274419597602780296050698231757812500]⟩
def q13 : Score := ⟨0, 69940746510062551208497903808349609375, [0, 0, 0, 0, 34933420830453903759368948278710937500, 9316494041166256203046365884179687500, -5094427424381287202784285540087890625, -34933420830453903759368948278710937500, -70729063882853878140011352948339843750, -111906977289638719329883740754248046875, -156058684848531924473382661950732421875, -203843870432894790304259919863378906250], [0, 0, 0, 0, -81003225227967591199101732349072265625, -36679405507192687546926410935253906250, -7886700794596948663022664392138671875, 0, 0, 0, 0, 0]⟩
def q14 : Score := ⟨0, 45257992910952697147147505801505859375, [0, 0, 0, 0, 19923745195330587795849135940904057982, 31551467528155909017483815665324370482, 17147952524754196950080448147322807982, -5457142244476991366013294152553754518, -35850157633838771039222708676883442018, -91890072873533100035088233723400629518, 0, 0], [0, 0, 0, -55219865508617991045072073771957888366, 0, 0, 0, -1906673106102918431069826731866482116, -9961872597665293897924567970452028991, -12868803180871624203333237901557107116, -9267924430021196186482396022056716491, -6904641830244841045560888200857116]⟩
def q15 : Score := ⟨0, 37062521896889961873501803611523437500, [0, 0, 0, 0, 33083633082720526349633849993203125000, 40154757208491698287091393733281250000, 16948204735763048089646207372578125000, -14312679042944751234494299648769531250, 0, 0, 0, 0], [0, 0, 0, -53604338438250225048318728608125000000, 0, 0, 0, -8660191609527703648268077122421875000, -16541816541360263174816924996601562500, -18309597572803056159181310931621093750, -12507959454620893609820014341445312500, 0]⟩
def q16 : Score := ⟨0, 3944932294749944815139605389838221718750000, [0, 0, 0, 0, 1779683122325296140769327940342638328125000, 1357278935079149210607458756909498843750000, 0, -1832889199911174327067203664727359812500000, -4338474621566081782608780713166241093750000, -7385434948372443274902659285219037609375000, -10800450675339204243433332734404702484375000, -14640091841864782015697859862094440796875000], [0, 0, 0, 0, -4729172809101056152983802064151256011718750, -1206644701597258268006065857746173777343750, 0, 0, 0, 0, 0, 13301519396469546574468931096180371093750]⟩
def q17 : Score := ⟨0, 4152704954248274065252985489319683593750000, [0, 0, 0, 0, 1967746815495451530676766040288043750000000, 1414429145212699010772015730579183203125000, 0, -2006493929470976016664498991593516015625000, -4614357807302620912701822056839257812500000, -7762323591355174670647374678402341015625000, -11278482518791435153011444486975045312500000, -15219735399728247379266784143559908203125000], [0, 0, 0, 0, -4998248944425311700615180932036490332031250, -1398861660459790155266945752425667285156250, 0, 0, 0, 0, 0, 9686778493881121496933237826368066406250]⟩
def q18 : Score := ⟨0, 2662125095307701520233962933422905898437500, [0, 0, 0, 0, 849390889765835005300254340001745083153712, 2756550758128591409271631921540007864403712, 2164023241024483173405020101690822989403712, 0, -953183431673927069492950625626949690283788, -4666655094616160513722316263276838276221288, 0, 0], [0, 0, 0, -3086820540190619022884090103423778440014356, 0, 0, 0, 0, -424695444882917502650127170000872541576856, -901485411973606603642971565385438236889356, -753353532697579544676318610423142018139356, -139460184959221346613361362217283764356]⟩
def q19 : Score := ⟨0, 2774143052526101666519107558015426562500000, [0, 0, 0, 0, 1062525238788045642140140028762817321103728, 2883818852909961450342731266691744821103728, 2142020920815506888136791674963455914853728, 0, -3035366218189469163798453645203252757021272, 0, 0, 0], [0, 0, 0, -3305405671920124487589177572396835223051864, 0, 0, 0, 0, -531262619394022821070070014381408660551864, -986586022924501773120717823863640535551864, -801136539900888132569232925931568308989364, -55177741263337430520338547807605864364]⟩
def q20 : Score := ⟨0, 177580728485040450480161816420235351562500, [0, 0, 0, 0, 83343404501883713210200278981167285156250, 61189487951152668004314994739529199218750, 0, -83343404501883713210200278981167285156250, -194473731615755766831275721927158496093750, -328994298762816786912943783453821972656250, -479460238261140696634783849142319433593750, -648335758422874327548765522421894628906250], [0, 0, 0, 0, -213713951598299545783790634850409472656250, -58287139663990140509514102671812207031250, 0, 0, 0, 0, 0, 0]⟩
def q21 : Score := ⟨0, 173104349227480839615580308267705429687500, [0, 0, 0, 0, 78946868395865201694945523329610285156250, 58845113951250207724717364954862542968750, 0, -82929093227264530022275032906744660156250, -193247357823440019186112587010087519531250, -327010992327749344587254537805371589843750, -476714033925619277226997841547354683593750, -644806366213044268296160005382033871093750], [0, 0, 0, 0, -207552344814259691970496030338823636718750, -54549750031393846325143880445865949218750, 0, 0, 0, 0, 0, 995556207849832081832377394283593750000]⟩
def q22 : Score := ⟨0, 117879228804158968645230094985799023437500, [0, 0, 0, 0, 43304758055970931920291022367097468706476, 123988338073945995411967773653080124956476, 93671890499873523177290827591703015581476, 0, -126928343321408177995830889349206476606024, 0, 0, 0], [0, 0, 0, -139531607832144434605375606169347757790738, 0, 0, 0, 0, -21652379027985465960145511183548734353238, -41823274032479231833064699005044398415738, -34244162138961113774395462489700121071988, -3827133253536265098255171329964821988]⟩
def q23 : Score := ⟨0, 117549706731950618182658784564679941406250, [0, 0, 0, 0, 39494759322346733913741804626643422816484, 120279637207251175673693624262468219691484, 92810336981385888936724643050805125941484, 0, -45804121830156225808127563324542448277266, -208432420497830084560806355543322631871016, 0, 0], [0, 0, 0, -137297086393123985139529686878001652814492, 0, 0, 0, 0, -19747379661173366956870902313321711408242, -39943599132399477396858857222277910626992, -33076274075933155712616611919362137189492, -4602068275787146509897186978199689492]⟩
def q24 : Score := ⟨0, 67001349897176365839305267608593750, [0, 0, 0, 0, 46826891627881582349568443093203125, 25834620974080183431887785986796875, -6386604924290908071738970822734375, -46826891627881582349568443093203125, -95775092056994872356989468902734375, -152572775187483623128212100016953125, -214392669997526029420606646459296875, -281995815961212981445886258190703125], [0, 0, 0, 0, -85166728047666807284669324878593750, -39157648804291840363044714376406250, -9226961280798651853742900069531250, 0, 0, 0, 0, 0]⟩
def q25 : Score := ⟨0, 58761542498107216644492931207031250, [0, 0, 0, 0, 36306001755893293699765855723828125, 21905577021347214137935067738671875, -3723802957768558009841819949609375, -37572243742103912931821423098828125, -79928598251961883583392579787109375, -130134435463195314998765341780078125, -185362484353982401935310019101171875, -246373784398414034604739761711328125], [0, 0, 0, 0, -73314437192417343603918162072656250, -28953319428856206521256018850781250, -670593385176847850916671824218750, 0, 0, 0, 0, 316560496552654808013891843750000]⟩
def q26 : Score := ⟨0, 57713893701953300313573508167187500, [0, 0, 0, 0, 29398348248339473624424096373460964, 38324979749661488261147929652210964, 17333468332162121705597865493460964, -13258442997503579664599501241460911, -52783352633154338691365063937320286, -121454696084479458719755298162476536, 0, 0], [0, 0, 0, -72413067826123037125785556353917982, 0, 0, 0, -6578451316930535930015013652199232, -14699174124169736812212048186730482, -16930831999500240471393006506417982, -11682954145125398832505490466730482, -2765638757908933402416805949232]⟩
def q27 : Score := ⟨0, 49474086302884151118761171765625000, [0, 0, 0, 0, 19537368574106061442319003629687500, 35055845994683395434892706029687500, 20656180496439348235192510992187500, -3343884913971033779154986621484375, -36276948630366473450070680196093750, -98356446162436274122611045300000000, 0, 0], [0, 0, 0, -59242770589937181839920673580468750, 0, 0, 0, 0, -9768684287053030721159501814843750, -13648303642197364219302927414843750, -10048387267636352419377878655468750, -16160241082692359237272275000000]⟩
def q28 : Score := ⟨0, 58907613919826938155605257004150390625, [0, 0, 0, 0, 27772392984154609999023355190625000000, 9588624110332690675198384668750000000, -2616927526044478258560755729736328125, -27772392984154609999023355190625000000, -58995663776679008354212639749902343750, -95732363406683414526828247238818359375, -135657891007287585220993106319873046875, -179408956919425391452646137374316406250], [0, 0, 0, 0, -68247868193448763324160691968994140625, -27524023147443744492380405486718750000, -1578023460135826810718790214892578125, 0, 0, 0, 0, 0]⟩
def q29 : Score := ⟨0, 57458105919076447086773845291919921875, [0, 0, 0, 0, 45543874482040084913328012504678906250, 24557657713018688480873416016142968750, -6981456263372750966602456412392968750, -46602232282274109485869645770928906250, -94437566129627737542015212339464843750, -149911539629331103277603034838000781250, -210684819102615796930710070526536718750, -277397141858754888593117216605072656250], [0, 0, 0, 0, -74983488967841140435324202422125390625, -38511599817786089781004953618741406250, -14503544750305606441798002000357421875, 1227075350233496903287597983026562500, 986453875189749213249550566410546875, 745832400146001523211503149794531250, 505210925102253833173455733178515625, 264589450058506143135408316562500000]⟩
def q30 : Score := ⟨0, 32619810348986434809572024977148437500, [0, 0, 0, 0, 23051543017090082570232396223359375000, 34946791407966021231240622428750000000, 18468375559910973280957525967343750000, -5824161301059430484214583963740234375, -38532037214034372363044975756250000000, 0, 0, 0], [0, 0, 0, -44145581857531476094688223088828125000, 0, 0, 0, -2863428100622212257252016340507812500, -11525771508545041285116198111679687500, -14499583606264025950368254663027343750, -10379979644250263962797480547675781250, 0]⟩
def q31 : Score := ⟨0, 61641432555059142070627275196919921875, [0, 0, 0, 0, 28025405519567905073663150886009589266, 21880272391358052228095431610973651766, 6033921800584659360923923633437714266, -24527496245430021037069691214098223234, -61997198768274183554442310959134160734, -103365942129376859512651340851670098234, -187391900564216574772478265886706035734, 0], [0, 0, 0, -75654135314843094607458850639924716508, 0, 0, 0, -5637533377371174646120780908013779008, -11079921878585521168774762283629794633, -12476419477731489325439645624245810258, -8514831830038141108646768629861825883, -13307130414333187126404700477841508]⟩
def q32 : Score := ⟨0, 86937211115189999642284268231036111218359375, [0, 0, 0, 0, 65851517984438672302087982203890533188593750, 52512226327401543648073062290971486792031250, -6615517554336954356711789654058838452187500, -65851517984438672302087982203890533188593750, -138972262275134313015438880616714839483593750, -225199621352572459050887121508478033618437500, -320473627058952856682061465883069740155625000, -426180812628741271564077366058610629126406250], [0, 0, 0, 0, -116528147193150053629824529354751616213515625, -42930227734997182641555181036634551391718750, -2818209181404878824795597189386321765234375, 12580450183542600692852310930575651064375000, 9435337637656950519639233197931738298281250, 6290225091771300346426155465287825532187500, 3145112545885650173213077732643912766093750, 0]⟩
def q33 : Score := ⟨0, 95801892025984343314007491102163437798828125, [0, 0, 0, 0, 74653778017014298457297253752970614514843750, 41257055415225367258634304265799703775781250, -10360646419210475017938766816866332088281250, -76533329933211773629000208113543545077343750, -157203798484832963353133046242311473878906250, -250935706218892842305839879437937270117968750, -353505760984063971168409383138680803357031250, -467257687457912861490524593560161413596093750], [0, 0, 0, 0, -124779600384044259742990380606856017371484375, -62374430959848847627645838991863490311718750, -19481781488571563302316749479460877033203125, 7986677399813083398420159628107349964062500, 6107480044622154747046554368616320633203125, 4228282689431226095672949109125291302343750, 2349085334240297444299343849634261971484375, 469887979049368792925738590143232640625000]⟩
def q34 : Score := ⟨0, 88058169209246284288494065876460362698828125, [0, 0, 0, 0, 30430314628047287059350788978133849090468750, 56567463989891559320300090018884378400156250, 35389163203927588009168719393586399303593750, 0, -49065145766469161530282758961406909311406250, -173606007584325125086587837185634402626718750, 0, 0], [0, 0, 0, -103273326523269927818169460365527287244062500, 0, 0, 0, -258285158543186495287128819379166038125000, -15215157314023643529675394489066924545234375, -21749444654484711594912719749254556872656250, -16454869457993718767129877092930062098515625, -15453273113646507745664679780023832187500]⟩
def q35 : Score := ⟨0, 102398289228847762998081359073945985236328125, [0, 0, 0, 0, 43997444015704590265904224090208787283530942, 40354314692627129175140646769346940531968442, 15541815955296459374162170658106288217905942, -32701815271395878108210245699672157721156558, -93256091483712070074512910172010019597719058, -160920742117838665785612220436783606786781558, -306530177353451332286908044636745094350844058, 0], [0, 0, 0, -124397011236700058131033471119050378878093596, 0, 0, 0, -7031095243767135657941976915269386767156096, -17644930711491969838794778723969882501140471, -21087939677082929860261217714888931953874846, -14884814992750262410016598687078768875359221, -7689370545759743190460614065342015593596]⟩
def q36 : Score := ⟨0, 127608755545362728327699988431683593750, [0, 0, 0, 0, 61276049062571061420191972738606250000, 26688560802271249573537849812009375000, -5634189232114547123219638030310156250, -63774428327641891422073858078293750000, -137019356372566754183997923889656250000, -224060246600132636807835335833342968750, -319409371097385999246533178678494531250, -424569823647088032600619471329993750000], [0, 0, 0, 0, -149599908011573306076132444069337500000, -56578640726510389595086578564250781250, 0, 0, 0, 0, 0, 624594816267707500470471334921875000]⟩
def q37 : Score := ⟨0, 138482602406862647085923008464843750000, [0, 0, 0, 0, 112173739546324160814440379915234375000, 60359034490089643852522787039765625000, -16368088604229290782377927186328125000, -112173739546324160814440379915234375000, -227371647856139822453433725385703125000, -360602232929709317192333803327734375000, -506342986834770461232796489628203125000, -666104149173774749158132413774609375000], [0, 0, 0, 0, -181615795915966098252663800203593750000, -94947898565337968128658384614218750000, -37703602991629335465311861756250000000, 0, 0, 0, 0, 0]⟩
def q38 : Score := ⟨0, 78887670819253448059334046572894531250, [0, 0, 0, 0, 44209109598021141509261180381042849916, 77027728451019091399510962673508474916, 44944943141080639245476393311677224916, -5683440831547404228668266177253634459, -75550234797088757534201509299387618834, -157389345830078424747345521901746212584, 0, 0], [0, 0, 0, -100992225618264018813964636763415956208, 0, 0, 0, -991086246881892594221754541623768708, -22104554799010570754630590190521424958, -30309209512260058227193035763637831208, -22288513184775445188684393423180018708, -9039518449361251607482389362831208]⟩
def q39 : Score := ⟨0, 148358258342625035449132050363750000000, [0, 0, 0, 0, 69560111714706596051566197936779396364, 52781025079909847509701145129295021364, 13100096405283513837236760161420021364, -61318961969645454331178149722392478636, -152046534246575753066144307345814353636, -251978643761149316565425083591658103636, -452612423478218314183208250739142478636, 0], [0, 0, 0, -183138314199978333474915149332139698182, 0, 0, 0, -15576679378174445604694380901549854432, -27856586227089994956744414872393604432, -30585284198654110890316835766518604432, -20665052029997527472200739524549854432, -27307174370805799151879715237354432]⟩
def q40 : Score := ⟨0, 148358258342625035449132050363750000000, [0, 0, 0, 0, 69560111714706596051566197936779396364, 52781025079909847509701145129295021364, 13100096405283513837236760161420021364, -61318961969645454331178149722392478636, -152046534246575753066144307345814353636, -251978643761149316565425083591658103636, -361262533080218816740544929166173728636, -580332936965216627959291441293579978636], [0, 0, 0, -183138314199978333474915149332139698182, 0, 0, 0, -15576679378174445604694380901549854432, -27856586227089994956744414872393604432, -30585284198654110890316835766518604432, -20665052029997527472200739524549854432, -27307174370805799151879715237354432]⟩
def q41 : Score := ⟨0, 1908735180637514640748792628906250000, [0, 0, 0, 0, 1544166977449641934822419536279296875, 830254376782815536060069234501953125, -226676619505028626066832205322265625, -1544166977449641934822419536279296875, -3130130108383510536030275806728515625, -4966527643427828098071492081591796875, -6975903697696187126149986166376953125, -9179107699999700497817590051904296875], [0, 0, 0, 0, -2502340519195629008469414821601562500, -1307517939224940766482972494472656250, -523245213871177862184449507226562500, 0, 0, 0, 0, 0]⟩
def q42 : Score := ⟨0, 1784711686040896961219631934640625000, [0, 0, 0, 0, 1204521558744631914608163395973046875, 670102779113101319155129013670703125, -171944331196672114424548098866015625, -1239160738220439769395002694723046875, -2539459853290687791579817822259765625, -4054803307528609849360084546398046875, -5707735216047798447939720672645703125, -7519105007659366464870558191823046875], [0, 0, 0, 0, -2253367770505330269660455037051562500, -1003074864095963903893857484713281250, -193265395107908287318671488273437500, 0, 0, 0, 0, 8659794868951963696709824687500000]⟩
def q43 : Score := ⟨0, 2046238022404766488166547878144531250, [0, 0, 0, 0, 950158776147606985925460904923716832, 725333745161900097244957972408091832, 181018311455576613564003854579966832, -846788440980977410172285587398548793, -2099593860885218223605915280197376918, -3478268588736963346477935103357533168, -6240060541137474183991584709252064418, 0], [0, 0, 0, -2521317410478569981129278330606389666, 0, 0, 0, -209676287185509767249422591899358416, -379976295435771572789431290352483416, -418873130327376770792604719332952166, -282794271900795899872366189875920916, -429486522044566816421260477483416]⟩
def q44 : Score := ⟨0, 1530272641325186788188983440910156250, [0, 0, 0, 0, 744415185195796418013057026713001808, 1029654310083681568104535029922376808, 495256330481280796488396335319251808, -302154096361170841575481052184263817, -1344292843601079262500689440508091942, -3184926961483404912976037125716685692, 0, 0], [0, 0, 0, -1902480233923084997195511954266657154, 0, 0, 0, -139561055212884902443331527065875904, -372207592597898209006528513356500904, -443517373819869496529398014158844654, -309917878919269303625363340508063404, -98874262113237082130050900250904]⟩
def q45 : Score := ⟨0, 214967505943023405858082678125000, [0, 0, 0, 0, 177321867281236338345082075078125, 93200433444503763181758428671875, -27984036115731541680598295859375, -177321867281236338345082075078125, -355668101795120961314511174609375, -561073699259891479565772797578125, -785169574328556267513120623671875, -1030208501589025954821798520078125], [0, 0, 0, 0, -282598081124458431239792804062500, -151752009018167600545033772343750, -65265726713813597261179045312500, -6983389464304006955614267500000, 0, 0, 0, 0]⟩
def q46 : Score := ⟨0, 210909853099869497226785625000000, [0, 0, 0, 0, 170584050274561207962237298828125, 89708738712351759703951294921875, -28229608573360418253367787109375, -174321317464342088012813923828125, -349421429703703584077205380859375, -551580904893950975423429361328125, -772430657688092636465739544921875, -1014223462674039196869379798828125], [0, 0, 0, 0, -275983050346597739143332773437500, -145948508808937690174833152343750, -60273757073214468617237835937500, -2802950392335660037932468750000, 0, 0, 0, 934316797445220012644156250000]⟩
def q47 : Score := ⟨0, 229824647138836679485068658593750, [0, 0, 0, 0, 113098284764749297046926808671536, 81822617506203594934045881796536, 16026107166013744252774767421536, -102011496499970870345874555937839, -244360139330481340125219746484714, -400308923484331011356578997578464, -705703112775810689572447139297214, 0], [0, 0, 0, -286373789521211328008532062929518, 0, 0, 0, -29618263558467535652609233710768, -46273281481452777083884888710768, -48730225567738222995243172617018, -32281097982690760324925394023268, -25819457376364954909463085768]⟩
def q48 : Score := ⟨0, 225766994295682770853771605468750, [0, 0, 0, 0, 108242134356218846038713934599552, 80212589372196270830870650224552, 17662201306529547054637178349552, -97129280084931940638974502509823, -236231800640919283513282050556698, -388934462520245827839603659150448, -691082529537202379150434158369198, 0], [0, 0, 0, -279888061473792193873128572768526, 0, 0, 0, -26378657785571528422243386049776, -43845206277187551579778451674776, -47113680932103779217396146206026, -31476083915687098273337778237276, -32335959003484629581257924776]⟩
def q49 : Score := ⟨0, 3093574036689650957453472656250000, [0, 0, 0, 0, 2502701746271704918674910107421875, 1345631080685276395559269423828125, -367385120753693073041867431640625, -2502701746271704918674910107421875, -5073144422015414158882132587890625, -8049477542022411828316842919921875, -11306164826087823543192846298828125, -14876997893030308748488800732421875], [0, 0, 0, 0, -4055657243428896286012017539062500, -2119153872325673851674185566406250, -848047348251503828499918164062500, 0, 0, 0, 0, 0]⟩
def q50 : Score := ⟨0, 3294586348953742588819551890625000, [0, 0, 0, 0, 2715887017065258275934880501171875, 1398006501667556447726376430078125, -475819549582686325967623812890625, -2771946024911971476693529876171875, -5503198550466954021993615744140625, -8640341520285224996521189463671875, -12057838654161910016490056230078125, -15789481570915668526878874051171875], [0, 0, 0, 0, -4323059728636946269734866123437500, -2346353895080905509123818303906250, -1035044908553917159676335054687500, -146795097849595004903201043750000, 0, 0, 0, 14014751961678300189662343750000]⟩
def q51 : Score := ⟨0, 3316431154626850061858262363281250, [0, 0, 0, 0, 1539774743901072417016419223490016, 1175390576987446989657419332865016, 293193763849159333772566629740016, -1372619449176049780872959208150609, -3403098249669146723228923053853734, -5637579170012331687365097807759984, -10113741167419966756268905921041234, 0], [0, 0, 0, -4086318526577386270366471975026258, 0, 0, 0, -339736479100789489361843549245008, -615749458436708136914531877370008, -678791330222129851668459639088758, -458242126937557937697246463307508, -600659548982033230561002370008]⟩
def q52 : Score := ⟨0, 3517443466890941693224341597656250, [0, 0, 0, 0, 1780331542913449729268191925576304, 1255137526188550996816328647451304, 212130863238990035838612556826304, -1614492199597492383899776668564321, -3805780849901862631348603901767446, -6201071620056320900577642043173696, -8804572904248527496615485575204946, -13857643004324776737058753833798696], [0, 0, 0, -4407609238347666557858437560444402, 0, 0, 0, -500217341059796471760945747163152, -736027857942896793040418228413152, -758867267275500181521130143256902, -498115601538109941276701120600652, -271671696715710536799812788152]⟩
def q53 : Score := ⟨0, 243991619111443065486079291614843750000, [0, 0, 0, 0, 211030966991066897529103757164453125000, 111879580900390062254024807148046875000, -32176874928691450189136446629609375000, -211030966991066897529103757164453125000, -425226243443796341527876925070234375000, -672407179911007411188585103076953125000, -943005824325396093987341632008984375000, 0], [0, 0, 0, 0, -324719256084307305431861432692968750000, -177332646665672578574595628429218750000, -79521412174575296035828576753125000000, -14163041856555597476451017441250000000, 0, 14806332732111904031831072177343750000, 7403166366055952015915536088671875000, 0]⟩
def q54 : Score := ⟨0, 222102996303817546838502046950304687500, [0, 0, 0, 0, 141209621944995030214548270070385156250, 77866373963988806966701061005258593750, -18976108250558463665766610299760546875, -145533840229777555981962841551166406250, -300725659497219789595336089755062500000, -482284147856820279851777951159300390625, -680701610928855862569979542915833203125, -898582215052700294663874386527200000000], [0, 0, 0, 0, -276871995281063506133814379719215625000, -118112246958252182543159541834037500000, -17249999323556714814534340408429687500, 0, 0, 0, 0, 1081054571195631441853642870195312500]⟩
def q55 : Score := ⟨0, 282520878472159095321095445177187500000, [0, 0, 0, 0, 128975782908255716661430403615346750972, 79072399050009032423514414424924875972, 9491440446564884445686490341299875972, -128755014822999811678736074311700124028, -294243263098929332157189512894621999028, -474665398436038103779414393946528249028, -670276524102477718136624326298668874028, -1120592073442071496838695290367450124028], [0, 0, 0, -347008769926286953651810646984860875486, 0, 0, 0, -30631561055899548982378208540474156736, -48894657814766554784972052444880406736, -52012045489566187271236204510067906736, -34616805838705150276779223489161656736, -55192021313976245673582325911656736]⟩
def q56 : Score := ⟨0, 179817528661580980355286510675158203125, [0, 0, 0, 0, 88916643651431438936266143299369934318, 130979965116699474770108280697915246818, 67171563123094851341271106813648059318, -29079406022213919321655062774330065682, -156678592292840217985187209280179284432, -303037217242440059536775381866350768807, -468392993690283754961484728965705846932, -652098551523229070079874935886984753182], [0, 0, 0, -224275850487296699823419582324843170284, 0, 0, 0, -13220585655395992185953960822997857784, -44458321825715719468133071649684967159, -54974152192032728426593605999321295284, -39022051693631572569384312528254498409, -9183008651070275481218610996295284]⟩
def q57 : Score := ⟨0, 1813333837659799092521415773344312866595703125, [0, 0, 0, 0, 1074827959323265607017412448974733274533984375, 681490052414516870362160130655683112800390625, -69877635384270238943484188449055659431250000, -1074827959323265607017412448974733274533984375, -2330878923886725153512319627907732920154296875, -3814102808593885797736593023804909658157421875, -5446716113361767562252965675548851765447656250, -8891129716285591830651620372335316589046484375], [0, 0, 0, 0, -2252413340594244711866308918251916963429296875, -832417409843194356000145463226654258567187500, 0, 562966406323129853548544829983331848129687500, 182876142798514497244519454997164773304296875, 281483203161564926774272414991665924064843750, 380090263524615356304025374986167074825390625, 0]⟩
def q58 : Score := ⟨0, 1780977343881914495493845362398265950468750000, [0, 0, 0, 0, 1041635786611751562541540955461470529087890625, 638345798994329399574273797769111370099609375, -99773054740020435145135493980241414943359375, -1079020378411696562367932328373757946119140625, -2307574577514514623822714042914985476474609375, -3763129130258803003541297890454323369173828125, -5368033260592057577673978038312679176990234375, -7144795681691974980051592222252937002267578125], [0, 0, 0, 0, -2200972740283434736022799050705911425265625000, -823285384018942403496220846000004633785156250, 0, 0, 0, 0, 0, 9346147949986249956597843228071854257812500]⟩
def q59 : Score := ⟨0, 1418696763955196322983087733360892501117187500, [0, 0, 0, 0, 627526516163942170392564422341974585016569144, 1132632109937170577109528058797886457169694144, 686030801665770710434499413842733094166569144, -19715654123125956655488426065711301209602731, -1005265022527986117382939694226160552396321481, -2163284074669273868408099075739460973407258981, -3494801067491166575467144102045330468929915231, -4988756254155014581497851519600836910302180856], [0, 0, 0, -1732460022037167408179369944531879793625472072, 0, 0, 0, -596857753097774510511509903444567048128322, -313763258081971085196282211170987292508284572, -440039656525278186875523120284965260546565822, -328389329457428220206765959046176919795784572, -45650137501146124186852145366166252034572]⟩
def q60 : Score := ⟨0, 1392852735589476687638386624046574882480468750, [0, 0, 0, 0, 602335620831654910317518414615113144945312500, 1123451626197879384948014015613590903648437500, 692383308571302628187365306294201001414062500, 0, -970770178308358981001552625949089526453125000, -2109354885781943081467308679776073593082031250, -3415485614243085595776931599652567512679687500, -4879027633786604122366181189892098528507812500], [0, 0, 0, -1694020546005304142797145831354131454953125000, 0, 0, 0, 0, -301167810415827455158759207307556572472656250, -431446811757383573816383107557176012148437500, -323679732350739384626220930227328536589843750, -58125667640990064392921937459403218750000]⟩
end JaegerLP

namespace JaegerLP
open JaegerPairs
private def bounds0 : Bounds :=
  let v0 : ℤ := -639738335288236656360
  let v1 : ℤ := -217506242009376307680
  let v2 : ℤ := -1279476670576473312720
  let v3 : ℤ := -857244577297612964040
  let v4 : ℤ := -1919215005864709969080
  ⟨#[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v2,v0,v0,v0,v0,
    -435012484018752615360,v3,v2,v0,v0,v0,
    0,v1,v0,v3,v2,v0,v0,
    0,0,v1,v0,v0,v3,v2,v0,
    0,0,0,v1,v0,v0,v0,v3,v2,
    0,0,0,0,v1,v0,v0,v0,v0,v3,
    0,0,0,0,0,v1,v0,v0,v0,v0,v0,
    0,0,0,0,0,0,v1,v0,v0,v0,v0,v0],
   #[0,
    0,0,
    0,0,0,
    0,0,0,0,
    -2558953341152946625440,v4,v4,v4,v4,
    -870024968037505230720,-1292257061316365579400,-1714489154595225928080,-2136721247874086276760,-2558953341152946625440,v4,
    0,v1,v0,v3,v2,-1496982912585849620400,v4,
    0,0,v1,v0,v0,v3,v2,v2,
    0,0,0,v1,v0,v0,v0,v3,v2,
    0,0,0,0,v1,v0,v0,v0,v0,v3,
    0,0,0,0,0,v1,v0,v0,v0,v0,v0,
    0,0,0,0,0,0,v1,v0,v0,v0,v0,v0]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score0_ok : passes q0 = true := passes_of_fast _ bounds0 (by decide +kernel)
private def bounds1 : Bounds :=
  let v0 : ℤ := -614416347044257102086
  let v1 : ℤ := -195434163842813646288
  let v2 : ℤ := -1228832694088514204172
  let v3 : ℤ := -809850510887070748374
  let v4 : ℤ := -1843249041132771306258
  ⟨#[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v2,v0,v0,v0,v0,
    -390868327685627292576,v3,v2,v0,v0,v0,
    0,v1,v0,v3,v2,v0,v0,
    0,0,v1,v0,v0,v3,v2,v0,
    0,0,0,v1,v0,v0,v0,v3,v2,
    0,0,0,0,v1,v0,v0,v0,v0,v3,
    0,0,0,0,0,v1,v0,v0,v0,v0,v0,
    5145235404122608200,2572617702061304100,0,0,0,0,-192861546140752342188,-611843729342195797986,v0,v0,v0,v0],
   #[0,
    0,0,
    0,0,0,
    0,0,0,0,
    -2457665388177028408344,v4,v4,v4,v4,
    -781736655371254585152,-1200718838572698040950,-1619701021774141496748,-2038683204975584952546,-2457665388177028408344,v4,
    0,v1,v0,v3,v2,-1424266857931327850460,v4,
    0,0,v1,v0,v0,v3,v2,v2,
    0,0,0,v1,v0,v0,v0,v3,v2,
    0,0,0,0,v1,v0,v0,v0,v0,v3,
    0,0,0,0,0,v1,v0,v0,v0,v0,v0,
    10290470808245216400,7717853106183912300,5145235404122608200,2572617702061304100,0,0,-187716310736629733988,-606698493938073189786,-609271111640134493886,-611843729342195797986,v0,v0]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score1_ok : passes q1 = true := passes_of_fast _ bounds1 (by decide +kernel)
private def bounds2 : Bounds :=
  let v0 : ℤ := -345925382701530565500
  let v1 : ℤ := -691850765403061131000
  let v2 : ℤ := -141984619333163870100
  let v3 : ℤ := -202705843738942202100
  let v4 : ℤ := -101352921869471101050
  let v5 : ℤ := -447278304571001666550
  let v6 : ℤ := -1037776148104591696500
  let v7 : ℤ := -304058765608413303150
  let v8 : ℤ := -283969238666327740200
  let v9 : ℤ := -243337541202634971150
  let v10 : ℤ := -487910002034694435600
  let v11 : ℤ := -213443582083975439700
  let v12 : ℤ := -548631226440472767600
  let v13 : ℤ := -567938477332655480400
  let v14 : ℤ := -527306779868962711350
  ⟨#[0,
    0,0,
    0,0,0,
    v1,v0,v0,v0,
    0,v0,v1,v0,v0,
    0,0,v0,v0,v1,v0,
    0,0,0,v0,v0,v0,v1,
    0,0,0,0,v0,v0,v0,v0,
    v3,v4,v4,v4,v4,v5,v0,v0,v0,
    v8,v9,v3,v2,v2,v2,v10,v5,v0,v0,
    v11,-248706410375151589950,v8,v9,v3,v2,v2,-452647173743518285350,v10,v5,v0,
    0,-106721791041987719850,v11,-248706410375151589950,v8,v9,v3,v2,v0,-452647173743518285350,v10,v5],
   #[0,
    0,0,
    0,0,0,
    -1383701530806122262000,v6,v6,v6,
    0,v0,v1,v6,-1383701530806122262000,
    0,0,v0,v0,v1,v1,
    0,0,0,v0,v0,v0,v1,
    0,0,0,0,v0,v0,v0,v0,
    -405411687477884404200,v7,v7,v7,v7,-649984148309943868650,v12,v12,v12,
    v13,v14,-486675082405269942300,-446043384941577173250,-425953857999491610300,-425953857999491610300,-771879240701022175800,-731247543237329406750,-690615845773636637700,-649984148309943868650,
    -426887164167950879400,-462149992459127029650,-497412820750303179900,-532675649041479330150,v13,v14,-486675082405269942300,-666090755827493725050,-701353584118669875300,-736616412409846025550,-771879240701022175800,
    0,-106721791041987719850,v11,-320165373125963159550,-426887164167950879400,-462149992459127029650,-497412820750303179900,-532675649041479330150,v13,v14,-559368964785506005200,-666090755827493725050]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score2_ok : passes q2 = true := passes_of_fast _ bounds2 (by decide +kernel)
private def bounds3 : Bounds :=
  let v0 : ℤ := -319926102082195422444
  let v1 : ℤ := -639852204164390844888
  let v2 : ℤ := -135484799178330084336
  let v3 : ℤ := -183206383274440844808
  let v4 : ℤ := -91603191637220422404
  let v5 : ℤ := -411529293719415844848
  let v6 : ℤ := -959778306246586267332
  let v7 : ℤ := -274809574911661267212
  let v8 : ℤ := -270969598356660168672
  let v9 : ℤ := -227087990815550506740
  let v10 : ℤ := -455410901260525506780
  let v11 : ℤ := -206943761929141653936
  let v12 : ℤ := -503132485356636267252
  let v13 : ℤ := -541939196713320337344
  let v14 : ℤ := -498057589172210675412
  ⟨#[0,
    0,0,
    0,0,0,
    v1,v0,v0,v0,
    0,v0,v1,v0,v0,
    0,0,v0,v0,v1,v0,
    0,0,0,v0,v0,v0,v1,
    0,0,0,0,v0,v0,v0,v0,
    v3,v4,v4,v4,v4,v5,v0,v0,v0,
    v8,v9,v3,v2,v2,v2,v10,v5,v0,v0,
    v11,-238956680142900911304,v8,v9,v3,v2,v2,-423397983046766249412,v10,v5,v0,
    0,-103471880964570826968,v11,-238956680142900911304,v8,v9,v3,v2,v0,-423397983046766249412,v10,v5],
   #[0,
    0,0,
    0,0,0,
    -1279704408328781689776,v6,v6,v6,
    0,v0,v1,v6,-1279704408328781689776,
    0,0,v0,v0,v1,v1,
    0,0,0,v0,v0,v0,v1,
    0,0,0,0,v0,v0,v0,v0,
    -366412766548881689616,v7,v7,v7,v7,-594735676993856689656,v12,v12,v12,
    v13,v14,-454175981631101013480,-410294374089991351548,-406454397534990253008,-406454397534990253008,-726380499617185675452,-682498892076076013520,-638617284534966351588,-594735676993856689656,
    -413887523858283307872,-445900442072042565240,-477913360285801822608,-509926278499561079976,v13,v14,-454175981631101013480,-630341744975907903348,-662354663189667160716,-694367581403426418084,-726380499617185675452,
    0,-103471880964570826968,v11,-310415642893712480904,-413887523858283307872,-445900442072042565240,-477913360285801822608,-509926278499561079976,v13,v14,-526869864011337076380,-630341744975907903348]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score3_ok : passes q3 = true := passes_of_fast _ bounds3 (by decide +kernel)
private def bounds4 : Bounds :=
  let v0 : ℤ := -12369857657357366361841067190582114
  let v1 : ℤ := -3858480144251297717559947625923412
  let v2 : ℤ := -24739715314714732723682134381164228
  let v3 : ℤ := -16228337801608664079401014816505526
  let v4 : ℤ := -37109572972072099085523201571746342
  let v5 : ℤ := -49479430629429465447364268762328456
  ⟨#[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v2,v0,v0,v0,v0,
    -7716960288502595435119895251846824,v3,v2,v0,v0,v0,
    0,v1,v0,v3,v2,v0,v0,
    0,0,v1,v0,v0,v3,v2,v0,
    0,0,0,v1,v0,v0,v0,v3,v2,
    0,0,0,0,v1,v0,v0,v0,v0,v3,
    0,0,0,0,0,v1,v0,v0,v0,v0,v0,
    0,0,0,0,0,0,v1,v0,v0,v0,v0,v0],
   #[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v5,v4,v4,v4,v4,
    -15433920577005190870239790503693648,-23945298090111259514520910068352350,-32456675603217328158802029633011052,-40968053116323396803083149197669754,v5,v4,
    0,v1,v0,v3,v2,-28598195458966030441242082007087640,v4,
    0,0,v1,v0,v0,v3,v2,v2,
    0,0,0,v1,v0,v0,v0,v3,v2,
    0,0,0,0,v1,v0,v0,v0,v0,v3,
    0,0,0,0,0,v1,v0,v0,v0,v0,v0,
    0,0,0,0,0,0,v1,v0,v0,v0,v0,v0]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score4_ok : passes q4 = true := passes_of_fast _ bounds4 (by decide +kernel)
private def bounds5 : Bounds :=
  let v0 : ℤ := -9979917851991221494441694809557214
  let v1 : ℤ := -2319971185676028337829252099895212
  let v2 : ℤ := -19959835703982442988883389619114428
  let v3 : ℤ := -12299889037667249832270946909452426
  let v4 : ℤ := -29939753555973664483325084428671642
  let v5 : ℤ := 98672135878087498612294516217600
  let v6 : ℤ := 49336067939043749306147258108800
  let v7 : ℤ := -9930581784052177745135547551448414
  let v8 : ℤ := -39919671407964885977766779238228856
  ⟨#[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v2,v0,v0,v0,v0,
    -4639942371352056675658504199790424,v3,v2,v0,v0,v0,
    0,v1,v0,v3,v2,v0,v0,
    0,0,v1,v0,v0,v3,v2,v0,
    0,0,0,v1,v0,v0,v0,v3,v2,
    0,0,0,0,v1,v0,v0,v0,v0,v3,
    0,0,0,0,0,v1,v0,v0,v0,v0,v0,
    v5,v6,0,0,0,0,-2270635117736984588523104841786412,v7,v0,v0,v0,v0],
   #[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v8,v4,v4,v4,v4,
    -9279884742704113351317008399580848,-16939831409019306507929451109242850,-24599778075334499664541893818904852,-32259724741649692821154336528566854,v8,v4,
    0,v1,v0,v3,v2,-22279806889658471326712641719009640,v4,
    0,0,v1,v0,v0,v3,v2,v2,
    0,0,0,v1,v0,v0,v0,v3,v2,
    0,0,0,0,v1,v0,v0,v0,v0,v3,
    0,0,0,0,0,v1,v0,v0,v0,v0,v0,
    197344271756174997224589032435200,148008203817131247918441774326400,v5,v6,0,0,-2171962981858897089910810325568812,-9831909648174090246523253035230814,-9881245716113133995829400293339614,v7,v0,v0]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score5_ok : passes q5 = true := passes_of_fast _ bounds5 (by decide +kernel)
private def bounds6 : Bounds :=
  let v0 : ℤ := -6432045509684400297097844679356016
  let v1 : ℤ := -12864091019368800594195689358712032
  let v2 : ℤ := -2819266915647463011765072316491804
  let v3 : ℤ := -3863236092244343631637358158365012
  let v4 : ℤ := -1931618046122171815818679079182506
  let v5 : ℤ := -8363663555806572112916523758538522
  let v6 : ℤ := -19296136529053200891293534038068048
  let v7 : ℤ := -5794854138366515447456037237547518
  let v8 : ℤ := -5638533831294926023530144632983608
  let v9 : ℤ := -4750884961769634827583751395674310
  let v10 : ℤ := -9251312425331863308862916995847820
  let v11 : ℤ := -4327390231324854216432406992095004
  let v12 : ℤ := -10295281601928743928735202837721028
  let v13 : ℤ := -11277067662589852047060289265967216
  let v14 : ℤ := -10389418793064560851113896028657918
  let v15 : ℤ := -4982962031309890119981275812539306
  let v16 : ℤ := -8595740625346827405314048175403518
  let v17 : ℤ := -2163695115662427108216203496047502
  let v18 : ℤ := -25728182038737601188391378717424064
  let v19 : ℤ := -12226899648050915744553881916903534
  let v20 : ℤ := -9501769923539269655167502791348620
  let v21 : ℤ := -8457800746942389035295216949475412
  let v22 : ℤ := -14889846256626789332393061628831428
  let v23 : ℤ := -8654780462649708432864813984190008
  let v24 : ℤ := -9310352262634744336413682804634310
  let v25 : ℤ := -9965924062619780239962551625078612
  let v26 : ℤ := -10621495862604816143511420445522914
  let v27 : ℤ := -12923130856671681621746455167498522
  ⟨#[0,
    0,0,
    0,0,0,
    v1,v0,v0,v0,
    0,v0,v1,v0,v0,
    0,0,v0,v0,v1,v0,
    0,0,0,v0,v0,v0,v1,
    0,0,0,0,v0,v0,v0,v0,
    v3,v4,v4,v4,v4,v5,v0,v0,v0,
    v8,v9,v3,v2,v2,v2,v10,v5,v0,v0,
    v11,v15,v8,v9,v3,v2,v2,v16,v10,v5,v0,
    0,v17,v11,v15,v8,v9,v3,v2,v0,v16,v10,v5],
   #[0,
    0,0,
    0,0,0,
    v18,v6,v6,v6,
    0,v0,v1,v6,v18,
    0,0,v0,v0,v1,v1,
    0,0,0,v0,v0,v0,v1,
    0,0,0,0,v0,v0,v0,v0,
    -7726472184488687263274716316730024,v7,v7,v7,v7,v19,v12,v12,v12,
    v13,v14,v20,-8614121054013978459221109554039322,v21,v21,v22,-14002197387101498136446668391522130,-13114548517576206940500275154212832,v19,
    v23,v24,v25,v26,v13,v14,v20,v27,-13578702656656717525295323987942824,-14234274456641753428844192808387126,v22,
    0,v17,v11,-6491085346987281324648610488142506,v23,v24,v25,v26,v13,v14,-10759435741009254513530251671451020,v27]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score6_ok : passes q6 = true := passes_of_fast _ bounds6 (by decide +kernel)
private def bounds7 : Bounds :=
  let v0 : ℤ := -6309580201127880152372294222774416
  let v1 : ℤ := -1917638651852592211561867134453604
  let v2 : ℤ := -12619160402255760304744588445548832
  let v3 : ℤ := -5752915955557776634685601403360812
  let v4 : ℤ := -843415203939726475550465052800406
  let v5 : ℤ := -7152995405067606627922759275574822
  let v6 : ℤ := -18928740603383640457116882668323248
  let v7 : ℤ := -2530245611819179426651395158401218
  let v8 : ℤ := -3835277303705184423123734268907208
  let v9 : ℤ := -2761053855792318687112332187254010
  let v10 : ℤ := -8227218852980472363934161357228020
  let v11 : ℤ := -3261775386965938507396189802133604
  let v12 : ℤ := -7940467894610849406070389123841218
  let v13 : ℤ := -7996410609007333103473224328375228
  let v14 : ℤ := -7670554607410368846247468537814416
  let v15 : ℤ := -3548526345335561465259962035520406
  let v16 : ℤ := -1630887693482969253698094901066802
  let v17 : ℤ := -25238320804511520609489176891097664
  let v18 : ℤ := -6596331159497503110236066456161218
  let v19 : ℤ := -12062496156685656787057895626135228
  let v20 : ℤ := -10144857504833064575496028491681624
  let v21 : ℤ := -6523550773931877014792379604267208
  let v22 : ℤ := -6810301732301499972656151837654010
  let v23 : ℤ := -7097052690671122930519924071040812
  let v24 : ℤ := -7383803649040745888383696304427614
  let v25 : ℤ := -11202243281576787913466578925974822
  ⟨#[0,
    0,0,
    0,0,0,
    v2,v0,v0,v0,
    0,v0,v2,v0,v0,
    0,0,v0,v0,v2,v0,
    0,0,0,v0,v0,v0,v2,
    0,0,0,0,v0,v0,v0,v0,
    -1686830407879452951100930105600812,v4,v4,v4,v4,v5,v0,v0,v0,
    v8,v9,v1,v1,v1,v1,v10,v5,v0,v0,
    v11,v15,v8,v9,v1,v1,v1,v12,v10,v5,v0,
    0,v16,v11,v15,v8,v9,v1,v1,v0,v12,v10,v5],
   #[0,
    0,0,
    0,0,0,
    v17,v6,v6,v6,
    0,v0,v2,v6,v17,
    0,0,v0,v0,v2,v2,
    0,0,0,v0,v0,v0,v2,
    0,0,0,0,v0,v0,v0,v0,
    -3373660815758905902201860211201624,v7,v7,v7,v7,-8839825812947059579023689381175634,v13,v13,v13,
    v14,v18,v3,v3,v3,v3,v19,-10988272708772791051046493544482030,v20,v20,
    v21,v22,v23,v24,v14,v18,v3,v25,-11488994239946410871330351159361624,-11775745198316033829194123392748426,v19,
    0,v16,v11,-4892663080448907761094284703200406,v21,v22,v23,v24,v14,v12,-9571355588093818659768484024908020,v25]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score7_ok : passes q7 = true := passes_of_fast _ bounds7 (by decide +kernel)
end JaegerLP

namespace JaegerLP
open JaegerPairs
private def bounds8 : Bounds :=
  let v0 : ℤ := -2930488879638338839045449922207238
  let v1 : ℤ := -705056832746350175698144203769304
  let v2 : ℤ := -5860977759276677678090899844414476
  let v3 : ℤ := -3635545712384689014743594125976542
  let v4 : ℤ := -8791466638915016517136349766621714
  let v5 : ℤ := 28588523244345642025387963604600
  let v6 : ℤ := 14294261622172821012693981802300
  let v7 : ℤ := -2916194618016166018032755940404938
  let v8 : ℤ := -11721955518553355356181799688828952
  ⟨#[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v2,v0,v0,v0,v0,
    -1410113665492700351396288407538608,v3,v2,v0,v0,v0,
    0,v1,v0,v3,v2,v0,v0,
    0,0,v1,v0,v0,v3,v2,v0,
    0,0,0,v1,v0,v0,v0,v3,v2,
    0,0,0,0,v1,v0,v0,v0,v0,v3,
    0,0,0,0,0,v1,v0,v0,v0,v0,v0,
    v5,v6,0,0,0,0,-690762571124177354685450221967004,v7,v0,v0,v0,v0],
   #[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v8,v4,v4,v4,v4,
    -2820227330985400702792576815077216,-5045659377877389366139882533515150,-7271091424769378029487188251953084,-9496523471661366692834493970391018,v8,v4,
    0,v1,v0,v3,v2,-6566034592023027853789044048183780,v4,
    0,0,v1,v0,v0,v3,v2,v2,
    0,0,0,v1,v0,v0,v0,v3,v2,
    0,0,0,0,v1,v0,v0,v0,v0,v3,
    0,0,0,0,0,v1,v0,v0,v0,v0,v0,
    57177046488691284050775927209200,42882784866518463038081945406900,v5,v6,0,0,-662174047879831712660062258362404,-2887606094771820376007367976800338,-2901900356393993197020061958602638,v7,v0,v0]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score8_ok : passes q8 = true := passes_of_fast _ bounds8 (by decide +kernel)
private def bounds9 : Bounds :=
  let v0 : ℤ := -3644271834719541814757347720970300
  let v1 : ℤ := -1206745013933171926604819109364800
  let v2 : ℤ := -7288543669439083629514695441940600
  let v3 : ℤ := -4851016848652713741362166830335100
  let v4 : ℤ := -10932815504158625444272043162910900
  let v5 : ℤ := -14577087338878167259029390883881200
  ⟨#[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v2,v0,v0,v0,v0,
    -2413490027866343853209638218729600,v3,v2,v0,v0,v0,
    0,v1,v0,v3,v2,v0,v0,
    0,0,v1,v0,v0,v3,v2,v0,
    0,0,0,v1,v0,v0,v0,v3,v2,
    0,0,0,0,v1,v0,v0,v0,v0,v3,
    0,0,0,0,0,v1,v0,v0,v0,v0,v0,
    0,0,0,0,0,0,v1,v0,v0,v0,v0,v0],
   #[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v5,v4,v4,v4,v4,
    -4826980055732687706419276437459200,-7264506876519057594571805049064700,-9702033697305427482724333660670200,-12139560518091797370876862272275700,v5,v4,
    0,v1,v0,v3,v2,-8495288683372255556119514551305400,v4,
    0,0,v1,v0,v0,v3,v2,v2,
    0,0,0,v1,v0,v0,v0,v3,v2,
    0,0,0,0,v1,v0,v0,v0,v0,v3,
    0,0,0,0,0,v1,v0,v0,v0,v0,v0,
    0,0,0,0,0,0,v1,v0,v0,v0,v0,v0]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score9_ok : passes q9 = true := passes_of_fast _ bounds9 (by decide +kernel)
private def bounds10 : Bounds :=
  let v0 : ℤ := -1872205102648450230646528077916272
  let v1 : ℤ := -566659734602945615768775850399068
  let v2 : ℤ := -3744410205296900461293056155832544
  let v3 : ℤ := -1699979203808836847306327551197204
  let v4 : ℤ := -260778771888368908146768848638602
  let v5 : ℤ := -2132983874536819138793296926554874
  let v6 : ℤ := -5616615307945350691939584233748816
  let v7 : ℤ := -782336315665106724440306545915806
  let v8 : ℤ := -1133319469205891231537551700798136
  let v9 : ℤ := -827438506491314523915544699037670
  let v10 : ℤ := -2438864837251395846415303928315340
  let v11 : ℤ := -956213723108380181924415056959068
  let v12 : ℤ := -2350311964202640321608735606395806
  let v13 : ℤ := -2393762646425188046940065775193476
  let v14 : ℤ := -2266638938411782463075103401596272
  let v15 : ℤ := -1044766596157135706730983378878602
  let v16 : ℤ := -478106861554190090962207528479534
  let v17 : ℤ := -7488820410593800922586112311665088
  let v18 : ℤ := -1960757975697205755453096399835806
  let v19 : ℤ := -3572184306457287077952855629113476
  let v20 : ℤ := -3005524571854341462184079778714408
  let v21 : ℤ := -1912427446216760363848830113918136
  let v22 : ℤ := -2000980319265515888655398435837670
  let v23 : ℤ := -2089533192314271413461966757757204
  let v24 : ℤ := -2178086065363026938268535079676738
  let v25 : ℤ := -3306525687311020503533150663354874
  ⟨#[0,
    0,0,
    0,0,0,
    v2,v0,v0,v0,
    0,v0,v2,v0,v0,
    0,0,v0,v0,v2,v0,
    0,0,0,v0,v0,v0,v2,
    0,0,0,0,v0,v0,v0,v0,
    -521557543776737816293537697277204,v4,v4,v4,v4,v5,v0,v0,v0,
    v8,v9,v1,v1,v1,v1,v10,v5,v0,v0,
    v11,v15,v8,v9,v1,v1,v1,v12,v10,v5,v0,
    0,v16,v11,v15,v8,v9,v1,v1,v0,v12,v10,v5],
   #[0,
    0,0,
    0,0,0,
    v17,v6,v6,v6,
    0,v0,v2,v6,v17,
    0,0,v0,v0,v2,v2,
    0,0,0,v0,v0,v0,v2,
    0,0,0,0,v0,v0,v0,v0,
    -1043115087553475632587075394554408,v7,v7,v7,v7,-2654541418313556955086834623832078,v13,v13,v13,
    v14,v18,v3,v3,v3,v3,v19,-3266303343742710370330848627353010,v20,v20,
    v21,v22,v23,v24,v14,v18,v3,v25,-3395078560359776028339718985274408,-3483631433408531553146287307193942,v19,
    0,v16,v11,-1434320584662570272886622585438602,v21,v22,v23,v24,v14,v12,-2828418825756830412570943134875340,v25]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score10_ok : passes q10 = true := passes_of_fast _ bounds10 (by decide +kernel)
private def bounds11 : Bounds :=
  let v0 : ℤ := -2154329269631599864507674682228960
  let v1 : ℤ := -4308658539263199729015349364457920
  let v2 : ℤ := -814255530921415434875815363934440
  let v3 : ℤ := -1148867337704825654390612869986720
  let v4 : ℤ := -574433668852412827195306434993360
  let v5 : ℤ := -2728762938484012691702981117222320
  let v6 : ℤ := -6462987808894799593523024046686880
  let v7 : ℤ := -1723301006557238481585919304980080
  let v8 : ℤ := -1628511061842830869751630727868880
  let v9 : ℤ := -1388689199773828262071121798927800
  let v10 : ℤ := -2968584800553015299383490046163400
  let v11 : ℤ := -1238774070640167689348319493715440
  let v12 : ℤ := -3303196607336425518898287552215680
  let v13 : ℤ := -3257022123685661739503261455737760
  let v14 : ℤ := -3017200261616659131822752526796680
  let v15 : ℤ := -1433642566241499279549975110792160
  let v16 : ℤ := -2773716304951683709181834429086680
  let v17 : ℤ := -619387035320083844674159746857720
  let v18 : ℤ := -8617317078526399458030698728915840
  let v19 : ℤ := -3877630276188838346093593987209040
  let v20 : ℤ := -2777378399547656524142243597855600
  let v21 : ℤ := -2442766592764246304627446091803320
  let v22 : ℤ := -4597095862395846169135120774032280
  let v23 : ℤ := -2477548141280335378696638987430880
  let v24 : ℤ := -2672416636881666968898294604507600
  let v25 : ℤ := -2867285132482998559099950221584320
  let v26 : ℤ := -3062153628084330149301605838661040
  let v27 : ℤ := -4012490375591851398530153922802120
  ⟨#[0,
    0,0,
    0,0,0,
    v1,v0,v0,v0,
    0,v0,v1,v0,v0,
    0,0,v0,v0,v1,v0,
    0,0,0,v0,v0,v0,v1,
    0,0,0,0,v0,v0,v0,v0,
    v3,v4,v4,v4,v4,v5,v0,v0,v0,
    v8,v9,v3,v2,v2,v2,v10,v5,v0,v0,
    v11,v15,v8,v9,v3,v2,v2,v16,v10,v5,v0,
    0,v17,v11,v15,v8,v9,v3,v2,v0,v16,v10,v5],
   #[0,
    0,0,
    0,0,0,
    v18,v6,v6,v6,
    0,v0,v1,v6,v18,
    0,0,v0,v0,v1,v1,
    0,0,0,v0,v0,v0,v1,
    0,0,0,0,v0,v0,v0,v0,
    -2297734675409651308781225739973440,v7,v7,v7,v7,v19,v12,v12,v12,
    v13,v14,v20,-2537556537478653916461734668914520,v21,v21,v22,-4357274000326843561454611845091200,-4117452138257840953774102916150120,v19,
    v23,v24,v25,v26,v13,v14,v20,v27,-4207358871193182988731809539878840,-4402227366794514578933465156955560,v22,
    0,v17,v11,-1858161105960251534022479240573160,v23,v24,v25,v26,v13,v14,-3393103340271767553855994175944400,v27]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score11_ok : passes q11 = true := passes_of_fast _ bounds11 (by decide +kernel)
private def bounds12 : Bounds :=
  let v0 : ℤ := -67039563280842341677313012217893359375
  let v1 : ℤ := -69677609138316602479145019369242968750
  let v2 : ℤ := -94943395345896561586752631185493359375
  let v3 : ℤ := -2638045857474260801832007151349609375
  let v4 : ℤ := -27903832065054219909439618967600000000
  let v5 : ℤ := -134079126561684683354626024435786718750
  let v6 : ℤ := -201118689842527025031939036653680078125
  let v7 : ℤ := 548839195205560592101396463515625000
  let v8 : ℤ := 274419597602780296050698231757812500
  let v9 : ℤ := -66765143683239561381262313986135546875
  let v10 : ℤ := -268158253123369366709252048871573437500
  ⟨#[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v5,v0,v0,v0,v0,
    -55807664130108439818879237935200000000,v2,v5,v0,v0,v0,
    -5276091714948521603664014302699218750,-30541877922528480711271626118949609375,v1,v2,v5,v0,v0,
    0,v3,v4,v0,v1,v2,v5,v0,
    0,0,v3,v4,v0,v0,v1,v2,v5,
    0,0,0,v3,v4,v0,v0,v0,v1,v2,
    0,0,0,0,v3,v4,v0,v0,v0,v0,v1,
    v7,v8,0,0,0,-2363626259871480505781308919591796875,-27629412467451439613388920735842187500,v9,v0,v0,v0,v0],
   #[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v10,v6,v6,v6,v6,
    -111615328260216879637758475870400000000,-150751059476005001405631869120693359375,-189886790691793123173505262370986718750,-229022521907581244941378655621280078125,v10,v6,
    -10552183429897043207328028605398437500,-35817969637477002314935640421648828125,-74953700853265124082809033671942187500,-100219487060845083190416645488192578125,-139355218276633204958290038738485937500,-164621004484213164065897650554736328125,-203756735700001285833771043805029687500,
    0,v3,v4,v0,v1,v2,v5,-136717172419158944156458031587136328125,
    0,0,v3,v4,v0,v0,v1,v2,v5,
    0,0,0,v3,v4,v0,v0,v0,v1,v2,
    0,0,0,0,v3,v4,v0,v0,v0,v0,v1,
    1097678390411121184202792927031250000,823258792808340888152094695273437500,v7,v8,0,-1814787064665919913679912456076171875,-27080573272245879021287524272326562500,-66216304488034000789160917522619921875,-66490724085636781085211615754377734375,v9,v0,v0]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score12_ok : passes q12 = true := passes_of_fast _ bounds12 (by decide +kernel)
private def bounds13 : Bounds :=
  let v0 : ℤ := -81003225227967591199101732349072265625
  let v1 : ℤ := -7886700794596948663022664392138671875
  let v2 : ℤ := -36679405507192687546926410935253906250
  let v3 : ℤ := -88889926022564539862124396741210937500
  let v4 : ℤ := -117682630735160278746028143284326171875
  let v5 : ℤ := -162006450455935182398203464698144531250
  let v6 : ℤ := -243009675683902773597305197047216796875
  let v7 : ℤ := -324012900911870364796406929396289062500
  ⟨#[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v5,v0,v0,v0,v0,
    -73358811014385375093852821870507812500,v4,v5,v0,v0,v0,
    -15773401589193897326045328784277343750,-44566106301789636209949075327392578125,v3,v4,v5,v0,v0,
    0,v1,v2,v0,v3,v4,v5,v0,
    0,0,v1,v2,v0,v0,v3,v4,v5,
    0,0,0,v1,v2,v0,v0,v0,v3,v4,
    0,0,0,0,v1,v2,v0,v0,v0,v0,v3,
    0,0,0,0,0,v1,v2,v0,v0,v0,v0,v0],
   #[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v7,v6,v6,v6,v6,
    -146717622028770750187705643741015625000,-191041441749545653839880965154833984375,-235365261470320557492056286568652343750,-279689081191095461144231607982470703125,v7,v6,
    -31546803178387794652090657568554687500,-60339507890983533535994404111669921875,-104663327611758437188169725525488281250,-133456032324354176072073472068603515625,-177779852045129079724248793482421875000,-206572556757724818608152540025537109375,-250896376478499722260327861439355468750,
    0,v1,v2,v0,v3,v4,v5,-169893151250532131061226129090283203125,
    0,0,v1,v2,v0,v0,v3,v4,v5,
    0,0,0,v1,v2,v0,v0,v0,v3,v4,
    0,0,0,0,v1,v2,v0,v0,v0,v0,v3,
    0,0,0,0,0,v1,v2,v0,v0,v0,v0,v0]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score13_ok : passes q13 = true := passes_of_fast _ bounds13 (by decide +kernel)
private def bounds14 : Bounds :=
  let v0 : ℤ := -55219865508617991045072073771957888366
  let v1 : ℤ := -110439731017235982090144147543915776732
  let v2 : ℤ := -12868803180871624203333237901557107116
  let v3 : ℤ := -57126538614720909476141900503824370482
  let v4 : ℤ := -19923745195330587795849135940904057982
  let v5 : ℤ := -65181738106283284942996641742409917357
  let v6 : ℤ := -165659596525853973135216221315873665098
  let v7 : ℤ := -1906673106102918431069826731866482116
  let v8 : ℤ := -9961872597665293897924567970452028991
  let v9 : ℤ := -25737606361743248406666475803114214232
  let v10 : ℤ := -22830675778536918101257805872009136107
  let v11 : ℤ := -68088668689489615248405311673514995482
  let v12 : ℤ := -5720019318308755293209480195599446348
  let v13 : ℤ := -59033211720823827907211727235690852598
  let v14 : ℤ := -29885617792995881693773703911356086973
  let v15 : ℤ := -18535848860042392372964792044113432982
  let v16 : ℤ := -22136727610892820389815633923613823607
  let v17 : ℤ := -64487789938639187231554469794014604857
  let v18 : ℤ := -220879462034471964180288295087831553464
  let v19 : ℤ := -39847490390661175591698271881808115964
  let v20 : ℤ := -85105483301613872738845777683313975339
  let v21 : ℤ := -75143610703948578840921209712861946348
  let v22 : ℤ := -51475212723486496813332951606228428464
  let v23 : ℤ := -48568282140280166507924281675123350339
  let v24 : ℤ := -45661351557073836202515611744018272214
  let v25 : ℤ := -93826275051232863655071787476629209714
  let v26 : ℤ := -37071697720084784745929584088226865964
  let v27 : ℤ := -40672576470935212762780425967727256589
  let v28 : ℤ := -44273455221785640779631267847227647214
  let v29 : ℤ := -47874333972636068796482109726728037839
  let v30 : ℤ := -83023638798681579604519261838128037839
  ⟨#[0,
    0,0,
    0,0,0,
    v1,v0,v0,v0,
    0,v0,v1,v0,v0,
    0,0,v0,v0,v1,v0,
    0,0,0,v0,v0,v0,v1,
    -3813346212205836862139653463732964232,v7,v7,v7,v3,v0,v0,v0,
    v4,-11868545703768212328994394702318511107,v8,v8,v8,v5,v3,v0,v0,
    v9,v10,v4,v2,v2,v2,v11,v5,v3,v0,
    v15,v16,v9,v10,v4,v2,v2,v17,v11,v5,v3,
    -13809283660489682091121776401714232,-9274829071851441027527956910257573607,v15,v16,v9,v10,v4,v2,-55226770150448235886117634660158745482,v17,v11,v5],
   #[0,
    0,0,
    0,0,0,
    v18,v6,v6,v6,
    0,v0,v1,v6,v18,
    0,0,v0,v0,v1,v1,
    0,0,0,v0,v0,v0,v1,
    -7626692424411673724279306927465928464,v12,v12,v12,-60939884826926746338281553967557334714,v13,v13,v13,
    v19,-31792290899098800124843530643222569089,v14,v14,v14,v20,-77050283810051497271991036444728428464,v21,v21,
    v22,v23,v24,-42754420973867505897106941812913194089,v19,-38606409542614872609999713704671321348,v25,-90919344468026533349663117545524131589,-88012413884820203044254447614419053464,v20,
    v26,v27,v28,v29,v22,v23,v24,v30,-86624517549532007621370103717628428464,-90225396300382435638220945597128819089,v25,
    -27618567320979364182243552803428464,-9288638355511930709619078686659287839,-18549658143702882055055913820515147214,-27810677931893833400492748954371006589,v26,v27,v28,v29,-55240579434108725568208756436560459714,-64501599222299676913645591570416319089,-73762619010490628259082426704272178464,v30]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score14_ok : passes q14 = true := passes_of_fast _ bounds14 (by decide +kernel)
private def bounds15 : Bounds :=
  let v0 : ℤ := -53604338438250225048318728608125000000
  let v1 : ℤ := -107208676876500450096637457216250000000
  let v2 : ℤ := -62264530047777928696586805730546875000
  let v3 : ℤ := -33083633082720526349633849993203125000
  let v4 : ℤ := -25202008150887966823085002119023437500
  let v5 : ℤ := -70146154979610488223135653604726562500
  let v6 : ℤ := -160813015314750675144956185824375000000
  let v7 : ℤ := -8660191609527703648268077122421875000
  let v8 : ℤ := -36619195145606112318362621863242187500
  let v9 : ℤ := -34851414114163319333998235928222656250
  let v10 : ℤ := -18309597572803056159181310931621093750
  let v11 : ℤ := -71913936011053281207500039539746093750
  let v12 : ℤ := -25015918909241787219640028682890625000
  let v13 : ℤ := -25980574828583110944804231367265625000
  let v14 : ℤ := -70924721657305632344854882852968750000
  let v15 : ℤ := -73238390291212224636725243726484375000
  let v16 : ℤ := -71470609259769431652360857791464843750
  let v17 : ℤ := -17320383219055407296536154244843750000
  let v18 : ℤ := -16541816541360263174816924996601562500
  let v19 : ℤ := -30817557027423949769001325273066406250
  let v20 : ℤ := -66112297892871118658138742949570312500
  let v21 : ℤ := -12507959454620893609820014341445312500
  let v22 : ℤ := -214417353753000900193274914432500000000
  let v23 : ℤ := -66167266165441052699267699986406250000
  let v24 : ℤ := -58285641233608493172718852112226562500
  let v25 : ℤ := -49625449624080789524450774989804687500
  let v26 : ℤ := -103229788062331014572769503597929687500
  let v27 : ℤ := -69702828228326638667996471856445312500
  let v28 : ℤ := -108533131156659393525862661402988281250
  let v29 : ℤ := -50031837818483574439280057365781250000
  let v30 : ℤ := -55833475936665736988641353955957031250
  let v31 : ℤ := -61635114054847899538002650546132812500
  let v32 : ℤ := -67436752173030062087363947136308593750
  let v33 : ℤ := -91128216802112905877778771632460937500
  ⟨#[0,
    0,0,
    0,0,0,
    v1,v0,v0,v0,
    0,v0,v1,v0,v0,
    0,0,v0,v0,v1,v0,
    0,0,0,v0,v0,v0,v1,
    v17,v7,v7,v7,v2,v0,v0,v0,
    v3,v4,v17,v18,v18,v5,v2,v0,v0,
    v8,v9,v3,v4,v10,v10,v11,v5,v2,v0,
    v12,v19,v8,v9,v3,v4,v10,v20,v11,v5,v2,
    0,v21,v12,v19,v8,v9,v3,v4,v0,v20,v11,v5],
   #[0,
    0,0,
    0,0,0,
    v22,v6,v6,v6,
    0,v0,v1,v6,v22,
    0,0,v0,v0,v1,v1,
    0,0,0,v0,v0,v0,v1,
    -34640766438110814593072308489687500000,v13,v13,v13,-79584913266833335993122959975390625000,v14,v14,v14,
    v23,v24,-50404016301775933646170004238046875000,v25,v25,v26,-95348163130498455046220655723750000000,-87466538198665895519671807849570312500,-86687971520970751397952578601328125000,
    v15,v16,v27,-67935047196883845683632085921425781250,v23,v24,v28,-106765350125216600541498275467968750000,-104997569093773807557133889532949218750,v26,
    v29,v30,v31,v32,v15,v16,v27,v33,-96929854920295068427140068222636718750,-102731493038477230976501364812812500000,v28,
    0,v21,v12,-37523878363862680829460043024335937500,v29,v30,v31,v32,v15,v16,-78620257347492012267958757291015625000,v33]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score15_ok : passes q15 = true := passes_of_fast _ bounds15 (by decide +kernel)
end JaegerLP

namespace JaegerLP
open JaegerPairs
private def bounds16 : Bounds :=
  let v0 : ℤ := -4729172809101056152983802064151256011718750
  let v1 : ℤ := -1206644701597258268006065857746173777343750
  let v2 : ℤ := -9458345618202112305967604128302512023437500
  let v3 : ℤ := -5935817510698314420989867921897429789062500
  let v4 : ℤ := -14187518427303168458951406192453768035156250
  let v5 : ℤ := 26603038792939093148937862192360742187500
  let v6 : ℤ := 13301519396469546574468931096180371093750
  let v7 : ℤ := -4715871289704586606409333133055075640625000
  let v8 : ℤ := -18916691236404224611935208256605024046875000
  ⟨#[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v2,v0,v0,v0,v0,
    -2413289403194516536012131715492347554687500,v3,v2,v0,v0,v0,
    0,v1,v0,v3,v2,v0,v0,
    0,0,v1,v0,v0,v3,v2,v0,
    0,0,0,v1,v0,v0,v0,v3,v2,
    0,0,0,0,v1,v0,v0,v0,v0,v3,
    0,0,0,0,0,v1,v0,v0,v0,v0,v0,
    v5,v6,0,0,0,0,-1193343182200788721431596926649993406250000,v7,v0,v0,v0,v0],
   #[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v8,v4,v4,v4,v4,
    -4826578806389033072024263430984695109375000,-8349106913892830957001999637389777343750000,-11871635021396628841979735843794859578125000,-15394163128900426726957472050199941812500000,v8,v4,
    0,v1,v0,v3,v2,-10664990319799370573973669986048685800781250,v4,
    0,0,v1,v0,v0,v3,v2,v2,
    0,0,0,v1,v0,v0,v0,v3,v2,
    0,0,0,0,v1,v0,v0,v0,v0,v3,
    0,0,0,0,0,v1,v0,v0,v0,v0,v0,
    53206077585878186297875724384721484375000,39904558189408639723406793288541113281250,v5,v6,0,0,-1166740143407849628282659064457632664062500,-4689268250911647513260395270862714898437500,-4702569770308117059834864201958895269531250,v7,v0,v0]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score16_ok : passes q16 = true := passes_of_fast _ bounds16 (by decide +kernel)
private def bounds17 : Bounds :=
  let v0 : ℤ := -4998248944425311700615180932036490332031250
  let v1 : ℤ := -1398861660459790155266945752425667285156250
  let v2 : ℤ := -9996497888850623401230361864072980664062500
  let v3 : ℤ := -6397110604885101855882126684462157617187500
  let v4 : ℤ := -14994746833275935101845542796109470996093750
  let v5 : ℤ := 19373556987762242993866475652736132812500
  let v6 : ℤ := 9686778493881121496933237826368066406250
  let v7 : ℤ := -4988562165931430579118247694210122265625000
  let v8 : ℤ := -19992995777701246802460723728145961328125000
  ⟨#[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v2,v0,v0,v0,v0,
    -2797723320919580310533891504851334570312500,v3,v2,v0,v0,v0,
    0,v1,v0,v3,v2,v0,v0,
    0,0,v1,v0,v0,v3,v2,v0,
    0,0,0,v1,v0,v0,v0,v3,v2,
    0,0,0,0,v1,v0,v0,v0,v0,v3,
    0,0,0,0,0,v1,v0,v0,v0,v0,v0,
    v5,v6,0,0,0,0,-1389174881965909033770012514599299218750000,v7,v0,v0,v0,v0],
   #[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v8,v4,v4,v4,v4,
    -5595446641839160621067783009702669140625000,-9194833925804682166416018189313492187500000,-12794221209770203711764253368924315234375000,-16393608493735725257112488548535138281250000,v8,v4,
    0,v1,v0,v3,v2,-11395359549310413556497307616498647949218750,v4,
    0,0,v1,v0,v0,v3,v2,v2,
    0,0,0,v1,v0,v0,v0,v3,v2,
    0,0,0,0,v1,v0,v0,v0,v0,v3,
    0,0,0,0,0,v1,v0,v0,v0,v0,v0,
    38747113975524485987732951305472265625000,29060335481643364490799713479104199218750,v5,v6,0,0,-1369801324978146790776146038946563085937500,-4969188608943668336124381218557386132812500,-4978875387437549457621314456383754199218750,v7,v0,v0]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score17_ok : passes q17 = true := passes_of_fast _ bounds17 (by decide +kernel)
private def bounds18 : Bounds :=
  let v0 : ℤ := -3086820540190619022884090103423778440014356
  let v1 : ℤ := -901485411973606603642971565385438236889356
  let v2 : ℤ := -6173641080381238045768180206847556880028712
  let v3 : ℤ := -2704456235920819810928914696156314710668068
  let v4 : ℤ := -424695444882917502650127170000872541576856
  let v5 : ℤ := -3511515985073536525534217273424650981591212
  let v6 : ℤ := -9260461620571857068652270310271335320043068
  let v7 : ℤ := -1274086334648752507950381510002617624730568
  let v8 : ℤ := -1802970823947213207285943130770876473778712
  let v9 : ℤ := -1326180856856524106293098735386310778466212
  let v10 : ℤ := -3988305952164225626527061668809216676903712
  let v11 : ℤ := -3936211429956454028184344443425523523168068
  let v12 : ℤ := -3605941647894426414571886261541752947557424
  let v13 : ℤ := -1506707065395159089352637220846284036278712
  let v14 : ℤ := -1654838944671186148319290175808580255028712
  let v15 : ℤ := -3840174072888198567560408713846920458153712
  let v16 : ℤ := -12347282160762476091536360413695113760057424
  let v17 : ℤ := -3129151680803737313579041866157187252244924
  let v18 : ℤ := -5791276776111438833813004799580093150682424
  let v19 : ℤ := -4889791364137832230170033234194654913793068
  let v20 : ℤ := -3013414130790318178705274441692568072557424
  let v21 : ℤ := -3161546010066345237671927396654864291307424
  let v22 : ℤ := -3309677889342372296638580351617160510057424
  let v23 : ℤ := -3457809768618399355605233306579456728807424
  let v24 : ℤ := -5346881138283357656913045934693204494432424
  ⟨#[0,
    0,0,
    0,0,0,
    v2,v0,v0,v0,
    0,v0,v2,v0,v0,
    0,0,v0,v0,v2,v0,
    0,0,0,v0,v0,v0,v2,
    0,0,0,0,v0,v0,v0,v0,
    -849390889765835005300254340001745083153712,v4,v4,v4,v4,v5,v0,v0,v0,
    v8,v9,v1,v1,v1,v1,v10,v5,v0,v0,
    v13,v14,v8,v9,v1,v1,v1,v15,v10,v5,v0,
    -278920369918442693226722724434567528712,-753492992882538766022931971785359301903712,v13,v14,v8,v9,v1,v1,-3086960000375578244230703464785995723778712,v15,v10,v5],
   #[0,
    0,0,
    0,0,0,
    v16,v6,v6,v6,
    0,v0,v2,v6,v16,
    0,0,v0,v0,v2,v2,
    0,0,0,v0,v0,v0,v2,
    0,0,0,0,v0,v0,v0,v0,
    -1698781779531670010600508680003490166307424,v7,v7,v7,v7,-4360906874839371530834471613426396064744924,v11,v11,v11,
    v12,v17,v3,v3,v3,v3,v18,-5314486809020749732820160404195527455369924,v19,v19,
    v20,v21,v22,v23,v12,v17,v3,v24,-5495013017559384715879698889655500713182424,-5643144896835411774846351844617796931932424,v18,
    -557840739836885386453445448869135057424,-753771913252457208716158694509793869432424,-1506985985765077532045863943570718603807424,-2260200058277697855375569192631643338182424,v20,v21,v22,v23,v12,-3840452993258117010253635436571355025682424,-4593667065770737333583340685632279760057424,v24]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score18_ok : passes q18 = true := passes_of_fast _ bounds18 (by decide +kernel)
private def bounds19 : Bounds :=
  let v0 : ℤ := -3305405671920124487589177572396835223051864
  let v1 : ℤ := -6610811343840248975178355144793670446103728
  let v2 : ℤ := -986586022924501773120717823863640535551864
  let v3 : ℤ := -1062525238788045642140140028762817321103728
  let v4 : ℤ := -531262619394022821070070014381408660551864
  let v5 : ℤ := -3836668291314147308659247586778243883603728
  let v6 : ℤ := -9916217015760373462767532717190505669155592
  let v7 : ℤ := -1593787858182068463210210043144225981655592
  let v8 : ℤ := -1973172045849003546241435647727281071103728
  let v9 : ℤ := -1517848642318524594190787838245049196103728
  let v10 : ℤ := -4291991694844626260709895396260475758603728
  let v11 : ℤ := -4367930910708170129729317601159652544155592
  let v12 : ℤ := -3946344091698007092482871295454562142207456
  let v13 : ℤ := -2959758068773505319362153471590921606655592
  let v14 : ℤ := -1602273079801776265138465851863136617978728
  let v15 : ℤ := -1787722562825389905689950749795208844541228
  let v16 : ℤ := -4106542211821012620158410498328403532041228
  let v17 : ℤ := -13221622687680497950356710289587340892207456
  let v18 : ℤ := -3491020688167528140432223485972330267207456
  let v19 : ℤ := -3035697284637049188381575676490098392207456
  let v20 : ℤ := -6265163740693629806951331043987756829707456
  let v21 : ℤ := -3204546159603552530276931703726273235957456
  let v22 : ℤ := -3389995642627166170828416601658345462519956
  let v23 : ℤ := -3575445125650779811379901499590417689082456
  let v24 : ℤ := -3760894608674393451931386397522489915644956
  let v25 : ℤ := -5708815291622788885296876350191540150019956
  ⟨#[0,
    0,0,
    0,0,0,
    v1,v0,v0,v0,
    0,v0,v1,v0,v0,
    0,0,v0,v0,v1,v0,
    0,0,0,v0,v0,v0,v1,
    0,0,0,0,v0,v0,v0,v0,
    v3,v4,v4,v4,v4,v5,v0,v0,v0,
    v8,v9,v3,v2,v2,v2,v10,v5,v0,v0,
    v14,v15,v8,v9,v3,v2,v2,v16,v10,v5,v0,
    -110355482526674861040677095615211728728,-801191717642151469999753264479375914853728,v14,v15,v8,v9,v3,v2,-3305460849661387825019697910944642828916228,v16,v10,v5],
   #[0,
    0,0,
    0,0,0,
    v17,v6,v6,v6,
    0,v0,v1,v6,v17,
    0,0,v0,v0,v1,v1,
    0,0,0,v0,v0,v0,v1,
    0,0,0,0,v0,v0,v0,v0,
    -2125050477576091284280280057525634642207456,v7,v7,v7,v7,-4899193530102192950799387615541061204707456,v11,v11,v11,
    v12,v18,v19,v13,v13,v13,v20,-5809840337163150854900683234505524954707456,-5354516933632671902850035425023293079707456,-5278577717769128033830613220124116294155592,
    v21,v22,v23,v24,v12,v18,v19,v25,-5894264774646402525848361248123612376582456,-6079714257670016166399846146055684603144956,v20,
    -220710965053349722081354191230423457456,-801302073124678144860793941574991126582456,-1602383435284302939999506528958751829707456,-2403464797443927735138219116342512532832456,v21,v22,v23,v24,v12,-4106652567303539295019451175424018743769956,-4907733929463164090158163762807779446894956,v25]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score19_ok : passes q19 = true := passes_of_fast _ bounds19 (by decide +kernel)
private def bounds20 : Bounds :=
  let v0 : ℤ := -213713951598299545783790634850409472656250
  let v1 : ℤ := -58287139663990140509514102671812207031250
  let v2 : ℤ := -427427903196599091567581269700818945312500
  let v3 : ℤ := -272001091262289686293304737522221679687500
  let v4 : ℤ := -641141854794898637351371904551228417968750
  let v5 : ℤ := -854855806393198183135162539401637890625000
  ⟨#[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v2,v0,v0,v0,v0,
    -116574279327980281019028205343624414062500,v3,v2,v0,v0,v0,
    0,v1,v0,v3,v2,v0,v0,
    0,0,v1,v0,v0,v3,v2,v0,
    0,0,0,v1,v0,v0,v0,v3,v2,
    0,0,0,0,v1,v0,v0,v0,v0,v3,
    0,0,0,0,0,v1,v0,v0,v0,v0,v0,
    0,0,0,0,0,0,v1,v0,v0,v0,v0,v0],
   #[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v5,v4,v4,v4,v4,
    -233148558655960562038056410687248828125000,-388575370590269967312332942865846093750000,-544002182524579372586609475044443359375000,-699428994458888777860886007223040625000000,v5,v4,
    0,v1,v0,v3,v2,-485715042860589232077095372372631152343750,v4,
    0,0,v1,v0,v0,v3,v2,v2,
    0,0,0,v1,v0,v0,v0,v3,v2,
    0,0,0,0,v1,v0,v0,v0,v0,v3,
    0,0,0,0,0,v1,v0,v0,v0,v0,v0,
    0,0,0,0,0,0,v1,v0,v0,v0,v0,v0]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score20_ok : passes q20 = true := passes_of_fast _ bounds20 (by decide +kernel)
private def bounds21 : Bounds :=
  let v0 : ℤ := -207552344814259691970496030338823636718750
  let v1 : ℤ := -54549750031393846325143880445865949218750
  let v2 : ℤ := -415104689628519383940992060677647273437500
  let v3 : ℤ := -262102094845653538295639910784689585937500
  let v4 : ℤ := -622657034442779075911488091016470910156250
  let v5 : ℤ := 1991112415699664163664754788567187500000
  let v6 : ℤ := 995556207849832081832377394283593750000
  let v7 : ℤ := -206556788606409859888663652944540042968750
  let v8 : ℤ := -830209379257038767881984121355294546875000
  ⟨#[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v2,v0,v0,v0,v0,
    -109099500062787692650287760891731898437500,v3,v2,v0,v0,v0,
    0,v1,v0,v3,v2,v0,v0,
    0,0,v1,v0,v0,v3,v2,v0,
    0,0,0,v1,v0,v0,v0,v3,v2,
    0,0,0,0,v1,v0,v0,v0,v0,v3,
    0,0,0,0,0,v1,v0,v0,v0,v0,v0,
    v5,v6,0,0,0,0,-53554193823544014243311503051582355468750,v7,v0,v0,v0,v0],
   #[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v8,v4,v4,v4,v4,
    -218199000125575385300575521783463796875000,-371201594908441230945927671676421484375000,-524204189691307076591279821569379171875000,-677206784474172922236631971462336859375000,v8,v4,
    0,v1,v0,v3,v2,-469654439659913230266135941123513222656250,v4,
    0,0,v1,v0,v0,v3,v2,v2,
    0,0,0,v1,v0,v0,v0,v3,v2,
    0,0,0,0,v1,v0,v0,v0,v0,v3,
    0,0,0,0,0,v1,v0,v0,v0,v0,v0,
    3982224831399328327329509577134375000000,2986668623549496245497132182850781250000,v5,v6,0,0,-51563081407844350079646748263015167968750,-204565676190710195724998898155972855468750,-205561232398560027806831275550256449218750,v7,v0,v0]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score21_ok : passes q21 = true := passes_of_fast _ bounds21 (by decide +kernel)
private def bounds22 : Bounds :=
  let v0 : ℤ := -139531607832144434605375606169347757790738
  let v1 : ℤ := -279063215664288869210751212338695515581476
  let v2 : ℤ := -41823274032479231833064699005044398415738
  let v3 : ℤ := -43304758055970931920291022367097468706476
  let v4 : ℤ := -21652379027985465960145511183548734353238
  let v5 : ℤ := -161183986860129900565521117352896492143976
  let v6 : ℤ := -418594823496433303816126818508043273372214
  let v7 : ℤ := -64957137083956397880436533550646203059714
  let v8 : ℤ := -83646548064958463666129398010088796831476
  let v9 : ℤ := -63475653060464697793210210188593132768976
  let v10 : ℤ := -181354881864623666438440305174392156206476
  let v11 : ℤ := -182836365888115366525666628536445226497214
  let v12 : ℤ := -167293096129916927332258796020177593662952
  let v13 : ℤ := -125469822097437695499194097015133195247214
  let v14 : ℤ := -68488324277922227548790924979400242143976
  let v15 : ℤ := -76067436171440345607460161494744519487726
  let v16 : ℤ := -173775769971105548379771068659047878862726
  let v17 : ℤ := -558126431328577738421502424677391031162952
  let v18 : ℤ := -147122201125423161459339608198681929600452
  let v19 : ℤ := -126951306120929395586420420377186265537952
  let v20 : ℤ := -265001429929582130104569703184480953037952
  let v21 : ℤ := -136976648555844455097581849958800484287952
  let v22 : ℤ := -144555760449362573156251086474144761631702
  let v23 : ℤ := -152134872342880691214920322989489038975452
  let v24 : ℤ := -159713984236398809273589559504833316319202
  let v25 : ℤ := -242264094249027775928561993638448121006702
  ⟨#[0,
    0,0,
    0,0,0,
    v1,v0,v0,v0,
    0,v0,v1,v0,v0,
    0,0,v0,v0,v1,v0,
    0,0,0,v0,v0,v0,v1,
    0,0,0,0,v0,v0,v0,v0,
    v3,v4,v4,v4,v4,v5,v0,v0,v0,
    v8,v9,v3,v2,v2,v2,v10,v5,v0,v0,
    v14,v15,v8,v9,v3,v2,v2,v16,v10,v5,v0,
    -7654266507072530196510342659929643976,-34247989272214650039493717661030085893976,v14,v15,v8,v9,v3,v2,-139535434965397970870473861340677722612726,v16,v10,v5],
   #[0,
    0,0,
    0,0,0,
    v17,v6,v6,v6,
    0,v0,v1,v6,v17,
    0,0,v0,v0,v1,v1,
    0,0,0,v0,v0,v0,v1,
    0,0,0,0,v0,v0,v0,v0,
    -86609516111941863840582044734194937412952,v7,v7,v7,v7,-204488744916100832485812139719993960850452,v11,v11,v11,
    v12,v18,v19,v13,v13,v13,v20,-244830534925088364231650515362985288975452,-224659639920594598358731327541489624912952,-223178155897102898271505004179436554622214,
    v21,v22,v23,v24,v12,v18,v19,v25,-249843206142545893987231230153792398350452,-257422318036064012045900466669136675694202,v20,
    -15308533014145060393020685319859287952,-34255643538721722569690228003690015537952,-68495978544429300078987435322060171787952,-102736313550136877588284642640430328037952,v21,v22,v23,v24,v12,-173783424237612620909967579001707808506702,-208023759243320198419264786320077964756702,v25]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score22_ok : passes q22 = true := passes_of_fast _ bounds22 (by decide +kernel)
private def bounds23 : Bounds :=
  let v0 : ℤ := -137297086393123985139529686878001652814492
  let v1 : ℤ := -39943599132399477396858857222277910626992
  let v2 : ℤ := -274594172786247970279059373756003305628984
  let v3 : ℤ := -119830797397198432190576571666833731880976
  let v4 : ℤ := -19747379661173366956870902313321711408242
  let v5 : ℤ := -157044466054297352096400589191323364222734
  let v6 : ℤ := -411891259179371955418589060634004958443476
  let v7 : ℤ := -59242138983520100870612706939965134224726
  let v8 : ℤ := -79887198264798954793717714444555821253984
  let v9 : ℤ := -59690978793572844353729759535599622035234
  let v10 : ℤ := -177240685525523462536388544100279563441484
  let v11 : ℤ := -176791845715470719053271491504645075630976
  let v12 : ℤ := -159774396529597909587435428889111642507968
  let v13 : ℤ := -66152548151866311425233223838724274378984
  let v14 : ℤ := -73019873208332633109475469141640047816484
  let v15 : ℤ := -170373360469057140852146298797363790003984
  let v16 : ℤ := -549188345572495940558118747512006611257968
  let v17 : ℤ := -139578177058371799147447473980155443289218
  let v18 : ℤ := -257127883790322417330106258544835384695468
  let v19 : ℤ := -217184284657922939933247401322557474068476
  let v20 : ℤ := -132305096303732622850466447677448548757968
  let v21 : ℤ := -139172421360198944534708692980364322195468
  let v22 : ℤ := -146039746416665266218950938283280095632968
  let v23 : ℤ := -152907071473131587903193183586195869070468
  let v24 : ℤ := -236525908620923452277379522636088064382968
  ⟨#[0,
    0,0,
    0,0,0,
    v2,v0,v0,v0,
    0,v0,v2,v0,v0,
    0,0,v0,v0,v2,v0,
    0,0,0,v0,v0,v0,v2,
    0,0,0,0,v0,v0,v0,v0,
    -39494759322346733913741804626643422816484,v4,v4,v4,v4,v5,v0,v0,v0,
    v8,v9,v1,v1,v1,v1,v10,v5,v0,v0,
    v13,v14,v8,v9,v1,v1,v1,v15,v10,v5,v0,
    -9204136551574293019794373956399378984,-33080876144208942859126509106340336878984,v13,v14,v8,v9,v1,v1,-137301688461399772286039584064979852503984,v15,v10,v5],
   #[0,
    0,0,
    0,0,0,
    v16,v6,v6,v6,
    0,v0,v2,v6,v16,
    0,0,v0,v0,v2,v2,
    0,0,0,v0,v0,v0,v2,
    0,0,0,0,v0,v0,v0,v0,
    -78989518644693467827483609253286845632968,v7,v7,v7,v7,-196539225376644086010142393817966787039218,v11,v11,v11,
    v12,v17,v3,v3,v3,v3,v18,-236931664319096306890118303635879185476718,v19,v19,
    v20,v21,v22,v23,v12,v17,v3,v24,-243393233677389773961621767939003837820468,-250260558733856095645864013241919611257968,v18,
    -18408273103148586039588747912798757968,-33090080280760517152146303480296736257968,-66161752288417885718253018212680673757968,-99233424296075254284359732945064611257968,v20,v21,v22,v23,v12,-170382564605608715145166093171320189382968,-203454236613266083711272807903704126882968,v24]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score23_ok : passes q23 = true := passes_of_fast _ bounds23 (by decide +kernel)
end JaegerLP

namespace JaegerLP
open JaegerPairs
private def bounds24 : Bounds :=
  let v0 : ℤ := -85166728047666807284669324878593750
  let v1 : ℤ := -9226961280798651853742900069531250
  let v2 : ℤ := -39157648804291840363044714376406250
  let v3 : ℤ := -94393689328465459138412224948125000
  let v4 : ℤ := -124324376851958647647714039255000000
  let v5 : ℤ := -170333456095333614569338649757187500
  let v6 : ℤ := -255500184143000421854007974635781250
  let v7 : ℤ := -340666912190667229138677299514375000
  ⟨#[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v5,v0,v0,v0,v0,
    -78315297608583680726089428752812500,v4,v5,v0,v0,v0,
    -18453922561597303707485800139062500,-48384610085090492216787614445937500,v3,v4,v5,v0,v0,
    0,v1,v2,v0,v3,v4,v5,v0,
    0,0,v1,v2,v0,v0,v3,v4,v5,
    0,0,0,v1,v2,v0,v0,v0,v3,v4,
    0,0,0,0,v1,v2,v0,v0,v0,v0,v3,
    0,0,0,0,0,v1,v2,v0,v0,v0,v0,v0],
   #[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v7,v6,v6,v6,v6,
    -156630595217167361452178857505625000,-202639674460542328373803468007812500,-248648753703917295295428078510000000,-294657832947292262217052689012187500,v7,v6,
    -36907845123194607414971600278125000,-66838532646687795924273414585000000,-112847611890062762845898025087187500,-142778299413555951355199839394062500,-188787378656930918276824449896250000,-218718066180424106786126264203125000,-264727145423799073707750874705312500,
    0,v1,v2,v0,v3,v4,v5,-179560417376132266423081549826718750,
    0,0,v1,v2,v0,v0,v3,v4,v5,
    0,0,0,v1,v2,v0,v0,v0,v3,v4,
    0,0,0,0,v1,v2,v0,v0,v0,v0,v3,
    0,0,0,0,0,v1,v2,v0,v0,v0,v0,v0]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score24_ok : passes q24 = true := passes_of_fast _ bounds24 (by decide +kernel)
private def bounds25 : Bounds :=
  let v0 : ℤ := -73314437192417343603918162072656250
  let v1 : ℤ := -73985030577594191454834833896875000
  let v2 : ℤ := -102267756621273550125174180923437500
  let v3 : ℤ := -670593385176847850916671824218750
  let v4 : ℤ := -28953319428856206521256018850781250
  let v5 : ℤ := -146628874384834687207836324145312500
  let v6 : ℤ := -219943311577252030811754486217968750
  let v7 : ℤ := 633120993105309616027783687500000
  let v8 : ℤ := 316560496552654808013891843750000
  let v9 : ℤ := -72997876695864688795904270228906250
  let v10 : ℤ := -293257748769669374415672648290625000
  ⟨#[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v5,v0,v0,v0,v0,
    -57906638857712413042512037701562500,v2,v5,v0,v0,v0,
    -1341186770353695701833343648437500,-29623912814033054372172690675000000,v1,v2,v5,v0,v0,
    0,v3,v4,v0,v1,v2,v5,v0,
    0,0,v3,v4,v0,v0,v1,v2,v5,
    0,0,0,v3,v4,v0,v0,v0,v1,v2,
    0,0,0,0,v3,v4,v0,v0,v0,v0,v1,
    v7,v8,0,0,0,-354032888624193042902779980468750,-28636758932303551713242127007031250,v9,v0,v0,v0,v0],
   #[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v10,v6,v6,v6,v6,
    -115813277715424826085024075403125000,-160174395478985963167686218625000000,-204535513242547100250348361846875000,-248896631006108237333010505068750000,v10,v6,
    -2682373540707391403666687296875000,-30965099584386750074006034323437500,-75326217347947887156668177545312500,-103608943391627245827007524571875000,-147970061155188382909669667793750000,-176252787198867741580009014820312500,-220613904962428878662671158042187500,
    0,v3,v4,v0,v1,v2,v5,-147299467770011535058752995969531250,
    0,0,v3,v4,v0,v0,v1,v2,v5,
    0,0,0,v3,v4,v0,v0,v0,v1,v2,
    0,0,0,0,v3,v4,v0,v0,v0,v0,v1,
    1266241986210619232055567375000000,949681489657964424041675531250000,v7,v8,0,0,-28003637939198242097214343319531250,-72364755702759379179876486541406250,-72681316199312033987890378385156250,v9,v0,v0]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score25_ok : passes q25 = true := passes_of_fast _ bounds25 (by decide +kernel)
private def bounds26 : Bounds :=
  let v0 : ℤ := -72413067826123037125785556353917982
  let v1 : ℤ := -144826135652246074251571112707835964
  let v2 : ℤ := -78991519143053573055800570006117214
  let v3 : ℤ := -29398348248339473624424096373460964
  let v4 : ℤ := -21277625441100272742227061838929714
  let v5 : ℤ := -87112241950292773937997604540648464
  let v6 : ℤ := -217239203478369111377356669061753946
  let v7 : ℤ := -6578451316930535930015013652199232
  let v8 : ℤ := -14699174124169736812212048186730482
  let v9 : ℤ := -33861663999000480942786013012835964
  let v10 : ℤ := -31630006123669977283605054693148464
  let v11 : ℤ := -16930831999500240471393006506417982
  let v12 : ℤ := -89343899825623277597178562860335964
  let v13 : ℤ := -19735353950791607790045040956597696
  let v14 : ℤ := -85569970459984108985815583658316446
  let v15 : ℤ := -44097522372509210436636144560191446
  let v16 : ℤ := -23365908290250797665010980933460964
  let v17 : ℤ := -28613786144625639303898496973148464
  let v18 : ℤ := -84096021971248435958291046820648464
  let v19 : ℤ := -289652271304492148503142225415671928
  let v20 : ℤ := -58796696496678947248848192746921928
  let v21 : ℤ := -116510590198632247562421700914109428
  let v22 : ℤ := -101811416074462510750209652727378946
  let v23 : ℤ := -67723327998000961885572026025671928
  let v24 : ℤ := -65491670122670458226391067705984428
  let v25 : ℤ := -63260012247339954567210109386296928
  let v26 : ℤ := -123205563824623758539964575873171928
  let v27 : ℤ := -46731816580501595330021961866921928
  let v28 : ℤ := -51979694434876436968909477906609428
  let v29 : ℤ := -57227572289251278607796993946296928
  let v30 : ℤ := -62475450143626120246684509985984428
  let v31 : ℤ := -107461930261499233623302027754109428
  ⟨#[0,
    0,0,
    0,0,0,
    v1,v0,v0,v0,
    0,v0,v1,v0,v0,
    0,0,v0,v0,v1,v0,
    0,0,0,v0,v0,v0,v1,
    -13156902633861071860030027304398464,v7,v7,v7,v2,v0,v0,v0,
    v3,v4,v8,v8,v8,v5,v2,v0,v0,
    v9,v10,v3,v4,v11,v11,v12,v5,v2,v0,
    v16,v17,v9,v10,v3,v4,v11,v18,v12,v5,v2,
    -5531277515817866804833611898464,-11685719783883307765907907272679714,v16,v17,v9,v10,v3,v4,-72415833464880946059187973159867214,v18,v12,v5],
   #[0,
    0,0,
    0,0,0,
    v19,v6,v6,v6,
    0,v0,v1,v6,v19,
    0,0,v0,v0,v1,v1,
    0,0,0,v0,v0,v0,v1,
    -26313805267722143720060054608796928,v13,v13,v13,-92148421776914644915830597310515678,v14,v14,v14,
    v20,-50675973689439746366651158212390678,v15,v15,v15,v21,-108389867391393046680224666379578178,v22,v22,
    v23,v24,v25,-61028354372009450908029151066609428,v20,-50792495998500721414179019519253946,v26,-120973905949293254880783617553484428,-118742248073962751221602659233796928,v21,
    v27,v28,v29,v30,v23,v24,v25,v31,-112709808115874075262189543793796928,-117957685970248916901077059833484428,v26,
    -11062555031635733609667223796928,-11691251061399125632712740884578178,-23371439567766615531815814545359428,-35051628074134105430918888206140678,v27,v28,v29,v30,-72421364742396763925992806771765678,-84101553248764253825095880432546928,-95781741755131743724198954093328178,v31]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score26_ok : passes q26 = true := passes_of_fast _ bounds26 (by decide +kernel)
private def bounds27 : Bounds :=
  let v0 : ℤ := -59242770589937181839920673580468750
  let v1 : ℤ := -118485541179874363679841347160937500
  let v2 : ℤ := -13648303642197364219302927414843750
  let v3 : ℤ := -19537368574106061442319003629687500
  let v4 : ℤ := -9768684287053030721159501814843750
  let v5 : ℤ := -69011454876990212561080175395312500
  let v6 : ℤ := -177728311769811545519762020741406250
  let v7 : ℤ := -29306052861159092163478505444531250
  let v8 : ℤ := -27296607284394728438605854829687500
  let v9 : ℤ := -23416987929250394940462429229687500
  let v10 : ℤ := -72891074232134546059223600995312500
  let v11 : ℤ := -78780139164043243282239677210156250
  let v12 : ℤ := -20096774535272704838755757310937500
  let v13 : ℤ := -23696690909833716638680806070312500
  let v14 : ℤ := -69291157857573534259298552235937500
  let v15 : ℤ := -236971082359748727359682694321875000
  let v16 : ℤ := -88548823451096274003399179025000000
  let v17 : ℤ := -54593214568789456877211709659375000
  let v18 : ℤ := -50713595213645123379068284059375000
  let v19 : ℤ := -46833975858500789880924858459375000
  let v20 : ℤ := -40944910926592092657908782244531250
  let v21 : ℤ := -100187681516529274497829455825000000
  let v22 : ℤ := -40193549070545409677511514621875000
  let v23 : ℤ := -43793465445106421477436563381250000
  let v24 : ℤ := -47393381819667433277361612140625000
  let v25 : ℤ := -50993298194228445077286660900000000
  let v26 : ℤ := -89387932392846239098054309546875000
  ⟨#[0,
    0,0,
    0,0,0,
    v1,v0,v0,v0,
    0,v0,v1,v0,v0,
    0,0,v0,v0,v1,v0,
    0,0,0,v0,v0,v0,v1,
    0,0,0,0,v0,v0,v0,v0,
    v3,v4,v4,v4,v4,v5,v0,v0,v0,
    v8,v9,v3,v2,v2,v2,v10,v5,v0,v0,
    v12,v13,v8,v9,v3,v2,v2,v14,v10,v5,v0,
    -32320482165384718474544550000000,-10064547508719044778615150930468750,v12,v13,v8,v9,v3,v2,-59258930831019874199157945855468750,v14,v10,v5],
   #[0,
    0,0,
    0,0,0,
    v15,v6,v6,v6,
    0,v0,v1,v6,v15,
    0,0,v0,v0,v1,v1,
    0,0,0,v0,v0,v0,v1,
    0,0,0,0,v0,v0,v0,v0,
    -39074737148212122884638007259375000,v7,v7,v7,v7,v16,v11,v11,v11,
    v17,v18,v19,-42954356503356456382781432859375000,v20,v20,v21,-96308062161384940999686030225000000,-92428442806240607501542604625000000,v16,
    v22,v23,v24,v25,v17,v18,v19,v26,-92987848767407250897979358306250000,-96587765141968262697904407065625000,v21,
    -64640964330769436949089100000000,-10096867990884429497089695480468750,-20129095017438089557230301860937500,-30161322043991749617370908241406250,v22,v23,v24,v25,-59291251313185258917632490405468750,-69323478339738918977773096785937500,-79355705366292579037913703166406250,v26]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score27_ok : passes q27 = true := passes_of_fast _ bounds27 (by decide +kernel)
private def bounds28 : Bounds :=
  let v0 : ℤ := -68247868193448763324160691968994140625
  let v1 : ℤ := -1578023460135826810718790214892578125
  let v2 : ℤ := -27524023147443744492380405486718750000
  let v3 : ℤ := -69825891653584590134879482183886718750
  let v4 : ℤ := -95771891340892507816541097455712890625
  let v5 : ℤ := -136495736386897526648321383937988281250
  let v6 : ℤ := -204743604580346289972482075906982421875
  let v7 : ℤ := -272991472773795053296642767875976562500
  ⟨#[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v5,v0,v0,v0,v0,
    -55048046294887488984760810973437500000,v4,v5,v0,v0,v0,
    -3156046920271653621437580429785156250,-29102046607579571303099195701611328125,v3,v4,v5,v0,v0,
    0,v1,v2,v0,v3,v4,v5,v0,
    0,0,v1,v2,v0,v0,v3,v4,v5,
    0,0,0,v1,v2,v0,v0,v0,v3,v4,
    0,0,0,0,v1,v2,v0,v0,v0,v0,v3,
    0,0,0,0,0,v1,v2,v0,v0,v0,v0,v0],
   #[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v7,v6,v6,v6,v6,
    -110096092589774977969521621946875000000,-150819937635779996801301908429150390625,-191543782681785015633082194911425781250,-232267627727790034464862481393701171875,v7,v6,
    -6312093840543307242875160859570312500,-32258093527851224924536776131396484375,-72981938573856243756317062613671875000,-98927938261164161437978677885498046875,-139651783307169180269758964367773437500,-165597782994477097951420579639599609375,-206321628040482116783200866121875000000,
    0,v1,v2,v0,v3,v4,v5,-138073759847033353459040174152880859375,
    0,0,v1,v2,v0,v0,v3,v4,v5,
    0,0,0,v1,v2,v0,v0,v0,v3,v4,
    0,0,0,0,v1,v2,v0,v0,v0,v0,v3,
    0,0,0,0,0,v1,v2,v0,v0,v0,v0,v0]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score28_ok : passes q28 = true := passes_of_fast _ bounds28 (by decide +kernel)
private def bounds29 : Bounds :=
  let v0 : ℤ := -74983488967841140435324202422125390625
  let v1 : ℤ := -149966977935682280870648404844250781250
  let v2 : ℤ := -113495088785627230216329156040866796875
  let v3 : ℤ := -89487033718146746877122204422482812500
  let v4 : ℤ := -73756413617607643532036604439098828125
  let v5 : ℤ := -224950466903523421305972607266376171875
  let v6 : ℤ := -73997035092651391222074651855714843750
  let v7 : ℤ := 1491664800292003046423006299589062500
  let v8 : ℤ := -74237656567695138912112699272330859375
  let v9 : ℤ := 1972907750379498426499101132821093750
  let v10 : ℤ := 1732286275335750736461053716205078125
  let v11 : ℤ := 1010421850204507666346911466357031250
  let v12 : ℤ := 1251043325248255356384958882973046875
  let v13 : ℤ := -74478278042738886602150746688946875000
  let v14 : ℤ := -299933955871364561741296809688501562500
  let v15 : ℤ := -72745991767403135865689692972741796875
  let v16 : ℤ := 2020843700409015332693822932714062500
  let v17 : ℤ := -73467856192534378935803835222589843750
  let v18 : ℤ := -73227234717490631245765787805973828125
  ⟨#[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v1,v0,v0,v0,v0,
    -77023199635572179562009907237482812500,v2,v1,v0,v0,v0,
    -29007089500611212883596004000714843750,-53015144568091696222802955619098828125,v3,v2,v1,v0,v0,
    2454150700466993806575195966053125000,-13276469400072109538510404017330859375,-37284524467552592877717355635714843750,v4,v3,v2,v1,v0,
    v9,2213529225423246116537148549437109375,-13517090875115857228548451433946875000,-37525145942596340567755403052330859375,v6,v4,v3,v2,v1,
    v7,v10,v9,-13757712350159604918586498850562890625,-37765767417640088257793450468946875000,v8,v6,v4,v3,v2,
    v11,v12,v7,v10,-13998333825203352608624546267178906250,-38006388892683835947831497885562890625,v13,v8,v6,v4,v3,
    529178900117012286270816633125000000,769800375160759976308864049741015625,v11,v12,v7,-14238955300247100298662593683794921875,-38247010367727583637869545302178906250,-74718899517782634292188794105562890625,v13,v8,v6,v4],
   #[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v14,v5,v5,v5,v5,
    -154046399271144359124019814474965625000,-190518288421199409778339063278349609375,-226990177571254460432658312081733593750,-263462066721309511086977560885117578125,v14,v5,
    -58014179001222425767192008001429687500,-82022234068702909106398959619813671875,-118494123218757959760718208423197656250,-142502178286238443099925160041581640625,-178974067436293493754244408844965625000,-202982122503773977093451360463349609375,-239454011653829027747770609266733593750,
    4908301400933987613150391932106250000,-10822318699605115731935208051277734375,-34830373767085599071142159669661718750,-71302262917140649725461408473045703125,-87032883017679753070547008456429687500,-111040938085160236409753960074813671875,-147512827235215287064073208878197656250,-163243447335754390409158808861581640625,
    3945815500758996852998202265642187500,4186436975802744543036249682258203125,-11544183124736358802049350301125781250,-35552238192216842141256301919509765625,-72024127342271892795575550722893750000,-71783505867228145105537503306277734375,-87514125967767248450623103289661718750,-111522181035247731789830054908045703125,-147994070185302782444149303711429687500,
    2983329600584006092846012599178125000,3223951075627753782884060015794140625,3464572550671501472922107432410156250,-12266047549867601872163492550973828125,-36274102617348085211370444169357812500,v15,-72505370292359388175651645556125781250,-72264748817315640485613598139509765625,-87995368917854743830699198122893750000,-112003423985335227169906149741277734375,
    v16,2261465175452763022731870349330078125,2502086650496510712769917765946093750,2742708125540258402807965182562109375,-12987911974998844942277634800821875000,-36995967042479328281484586419205859375,v17,v18,-72986613242446883555727740389357812500,v15,-88476611867942239210775292956125781250,
    1058357800234024572541633266250000000,1298979275277772262579680682866015625,1539600750321519952617728099482031250,1780222225365267642655775516098046875,v16,-13709776400130088012391777050669921875,-37717831467610571351598728669053906250,-74189720617665622005917977472437890625,-73949099142621874315879930055821875000,-73708477667578126625841882639205859375,v17,v18]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score29_ok : passes q29 = true := passes_of_fast _ bounds29 (by decide +kernel)
private def bounds30 : Bounds :=
  let v0 : ℤ := -44145581857531476094688223088828125000
  let v1 : ℤ := -88291163715062952189376446177656250000
  let v2 : ℤ := -14499583606264025950368254663027343750
  let v3 : ℤ := -47009009958153688351940239429335937500
  let v4 : ℤ := -23051543017090082570232396223359375000
  let v5 : ℤ := -55671353366076517379804421200507812500
  let v6 : ℤ := -132436745572594428284064669266484375000
  let v7 : ℤ := -2863428100622212257252016340507812500
  let v8 : ℤ := -11525771508545041285116198111679687500
  let v9 : ℤ := -28999167212528051900736509326054687500
  let v10 : ℤ := -26025355114809067235484452774707031250
  let v11 : ℤ := -58645165463795502045056477751855468750
  let v12 : ℤ := -20759959288500527925594961095351562500
  let v13 : ℤ := -8590284301866636771756049021523437500
  let v14 : ℤ := -49872438058775900609192255769843750000
  let v15 : ℤ := -34577314525635123855348594335039062500
  let v16 : ℤ := -57998334425056103801473018652109375000
  let v17 : ℤ := -55024522327337119136220962100761718750
  let v18 : ℤ := -24879563250514289913165735210703125000
  let v19 : ℤ := -54525561501781740057485703636503906250
  let v20 : ℤ := -10379979644250263962797480547675781250
  let v21 : ℤ := -176582327430125904378752892355312500000
  let v22 : ℤ := -46103086034180165140464792446718750000
  let v23 : ℤ := -78722896383166599950036817423867187500
  let v24 : ℤ := -67197124874621558664920619312187500000
  let v25 : ℤ := -52050710229618134470968905549414062500
  let v26 : ℤ := -87644332676323553945792987077910156250
  let v27 : ℤ := -41519918577001055851189922190703125000
  let v28 : ℤ := -45639522539014817838760696306054687500
  let v29 : ℤ := -49759126501028579826331470421406250000
  let v30 : ℤ := -53878730463042341813902244536757812500
  let v31 : ℤ := -75285520790282267983080664731855468750
  ⟨#[0,
    0,0,
    0,0,0,
    v1,v0,v0,v0,
    0,v0,v1,v0,v0,
    0,0,v0,v0,v1,v0,
    0,0,0,v0,v0,v0,v1,
    -5726856201244424514504032681015625000,v7,v7,v7,v3,v0,v0,v0,
    v4,-14389199609167253542368214452187500000,v8,v8,v8,v5,v3,v0,v0,
    v9,v10,v4,v2,v2,v2,v11,v5,v3,v0,
    v12,v18,v9,v10,v4,v2,v2,v19,v11,v5,v3,
    0,v20,v12,v18,v9,v10,v4,v2,v0,v19,v11,v5],
   #[0,
    0,0,
    0,0,0,
    v21,v6,v6,v6,
    0,v0,v1,v6,v21,
    0,0,v0,v0,v1,v1,
    0,0,0,v0,v0,v0,v1,
    -11453712402488849029008065362031250000,v13,v13,v13,-52735866159398112866444272110351562500,v14,v14,v14,
    v22,-37440742626257336112600610675546875000,v15,v15,v15,v23,-70060552975243770922172635652695312500,v24,v24,
    v16,v17,v25,-49076898131899149805716848998066406250,v22,-43498750818792077851104763989082031250,v26,-84670520578604569280540930526562500000,-81696708480885584615288873975214843750,v23,
    v27,v28,v29,v30,v16,v17,v25,v31,-79405124752296029970651438847207031250,-83524728714309791958222212962558593750,v26,
    0,v20,v12,-31139938932750791888392441643027343750,v27,v28,v29,v30,v16,v17,-64905541146032004020283184184179687500,v31]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score30_ok : passes q30 = true := passes_of_fast _ bounds30 (by decide +kernel)
private def bounds31 : Bounds :=
  let v0 : ℤ := -75654135314843094607458850639924716508
  let v1 : ℤ := -151308270629686189214917701279849433016
  let v2 : ℤ := -81291668692214269253579631547938495516
  let v3 : ℤ := -22159843757171042337549524567259589266
  let v4 : ℤ := -16717455255956695814895543191643573641
  let v5 : ℤ := -86734057193428615776233612923554511141
  let v6 : ℤ := -226962405944529283822376551919774149524
  let v7 : ℤ := -5637533377371174646120780908013779008
  let v8 : ℤ := -24952838955462978650879291248491620516
  let v9 : ℤ := -23556341356317010494214407907875604891
  let v10 : ℤ := -12476419477731489325439645624245810258
  let v11 : ℤ := -88130554792574583932898496264170526766
  let v12 : ℤ := -16912600132113523938362342724041337024
  let v13 : ℤ := -86929202069585443899700412455952274524
  let v14 : ℤ := -11275066754742349292241561816027558016
  let v15 : ℤ := -11079921878585521168774762283629794633
  let v16 : ℤ := -17029663660076282217293537259723651766
  let v17 : ℤ := -20991251307769630434086414254107636141
  let v18 : ℤ := -84168967144881235716105619269786542391
  let v19 : ℤ := -302616541259372378429835402559698866032
  let v20 : ℤ := -44319687514342084675099049134519178532
  let v21 : ℤ := -38877299013127738152445067758903162907
  let v22 : ℤ := -33239765635756563506324286850889383899
  let v23 : ℤ := -108893900950599658113783137490814100407
  let v24 : ℤ := -49905677910925957301758582496983241032
  let v25 : ℤ := -48509180311779989145093699156367225407
  let v26 : ℤ := -47112682712634020988428815815751209782
  let v27 : ℤ := -113083393748037562583777787512662147282
  let v28 : ℤ := -34059327320152564434587074519447303532
  let v29 : ℤ := -38020914967845912651379951513831287907
  let v30 : ℤ := -41982502615539260868172828508215272282
  let v31 : ℤ := -45944090263232609084965705502599256657
  let v32 : ℤ := -101198630804957517933399156529510194157
  ⟨#[0,
    0,0,
    0,0,0,
    v1,v0,v0,v0,
    0,v0,v1,v0,v0,
    0,0,v0,v0,v1,v0,
    0,0,0,v0,v0,v0,v1,
    v14,v7,v7,v7,v2,v0,v0,v0,
    v3,v4,v14,v15,v15,v5,v2,v0,v0,
    v8,v9,v3,v4,v10,v10,v11,v5,v2,v0,
    v16,v17,v8,v9,v3,v4,v10,v18,v11,v5,v2,
    -26614260828666374252809400955683016,-8528138960452474295773173330339667391,v16,v17,v8,v9,v3,v4,-75667442445257427794585255340402558016,v18,v11,v5],
   #[0,
    0,0,
    0,0,0,
    v19,v6,v6,v6,
    0,v0,v1,v6,v19,
    0,0,v0,v0,v1,v1,
    0,0,0,v0,v0,v0,v1,
    -22550133509484698584483123632055116032,v12,v12,v12,-92566735446956618545821193363966053532,v13,v13,v13,
    v20,v21,-33434910511913391629791086383287147282,v22,v22,v23,-103451512449385311591129156115198084782,-98009123948170965068475174739582069157,-97813979072014136945008375207184305774,
    v24,v25,v26,-45716185113488052831763932475135194157,v20,v21,v27,-111686896148891594427112904172046131657,-110290398549745626270448020831430116032,v23,
    v28,v29,v30,v31,v24,v25,v26,v32,-105160218452650866150192033523894178532,-109121806100344214366984910518278162907,v27,
    -53228521657332748505618801911366032,-8554753221281140670025982731295350407,-17056277920904948591546346660679334782,-25557802620528756513066710590063319157,v28,v29,v30,v31,-75694056706086094168838064741358241032,-84195581405709902090358428670742225407,-92697106105333710011878792600126209782,v32]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score31_ok : passes q31 = true := passes_of_fast _ bounds31 (by decide +kernel)
end JaegerLP

namespace JaegerLP
open JaegerPairs
private def bounds32 : Bounds :=
  let v0 : ℤ := -116528147193150053629824529354751616213515625
  let v1 : ℤ := -103947697009607452936972218424175965149140625
  let v2 : ℤ := -107092809555493103110185296156819877915234375
  let v3 : ℤ := -233056294386300107259649058709503232427031250
  let v4 : ℤ := -159458374928147236271379710391386167605234375
  let v5 : ℤ := -119346356374554932454620126544137937978750000
  let v6 : ℤ := 12580450183542600692852310930575651064375000
  let v7 : ℤ := -349584441579450160889473588064254848640546875
  let v8 : ℤ := -110237922101378753283398373889463790681328125
  let v9 : ℤ := 18870675275313901039278466395863476596562500
  let v10 : ℤ := 15725562729428250866065388663219563830468750
  let v11 : ℤ := 6290225091771300346426155465287825532187500
  let v12 : ℤ := 9435337637656950519639233197931738298281250
  let v13 : ℤ := -113383034647264403456611451622107703447421875
  let v14 : ℤ := 25160900367085201385704621861151302128750000
  let v15 : ℤ := 22015787821199551212491544128507389362656250
  let v16 : ℤ := 6617128456252071694843636008545416533046875
  let v17 : ℤ := -33494890097340232121915947838702813093437500
  let v18 : ℤ := 3145112545885650173213077732643912766093750
  let v19 : ℤ := -2818209181404878824795597189386321765234375
  let v20 : ℤ := -42930227734997182641555181036634551391718750
  let v21 : ℤ := -466112588772600214519298117419006464854062500
  let v22 : ℤ := -97657471917836152590546062958888139616953125
  ⟨#[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v3,v0,v0,v0,v0,
    -85860455469994365283110362073269102783437500,v4,v3,v0,v0,v0,
    -5636418362809757649591194378772643530468750,-45748436916402061466350778226020873156953125,v5,v4,v3,v0,v0,
    v14,9762241002137721868056713741189329299140625,-30349777551454581948702870106058900327343750,v1,v5,v4,v3,v0,
    v9,v15,v16,v17,v2,v1,v5,v4,v3,
    v6,v10,v9,3472015910366421521630558275901503766953125,-36640002643225882295129025571346725859531250,v8,v2,v1,v5,v4,
    v11,v12,v6,v10,326903364480771348417480543257591000859375,-39785115189111532468342103303990638625625000,v13,v8,v2,v1,v5,
    0,v18,v11,v12,v6,v19,v20,v0,v13,v8,v2,v1],
   #[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v21,v7,v7,v7,v7,
    -171720910939988730566220724146538205566875000,-245318830398141601554490072464655270388671875,-318916749856294472542759420782772335210468750,-392514669314447343531028769100889400032265625,v21,v7,
    -11272836725619515299182388757545287060937500,-51384855279211819115941972604793516687421875,-124982774737364690104211320922910581509218750,-165094793290956993920970904770158811135703125,-238692712749109864909240253088275875957500000,-278804731302702168725999836935524105583984375,-352402650760855039714269185253641170405781250,
    50321800734170402771409243722302604257500000,34923141369222923253761335602340631427890625,-5188877184369380562998248244907598198593750,-78786796642522251551267596563024663020390625,-94185456007469731068915504682986635850000000,-134297474561062034885675088530234865476484375,-207895394019214905873944436848351930298281250,-223294053384162385391592344968313903127890625,
    37741350550627802078556932791726953193125000,40886463096513452251770010524370865959218750,25487803731565972734122102404408893129609375,-14624214822026331082637481442839336496875000,-88222134280179202070906829760956401318671875,-85077021734293551897693752028312488552578125,-100475681099241031415341660148274461382187500,-140587699652833335232101243995522691008671875,-214185619110986206220370592313639755830468750,
    v14,28306012912970851558917699593795214894843750,31451125458856501732130777326439127660937500,16052466093909022214482869206477154831328125,-24059552459683281602276714640771074795156250,v22,-94512359371950502417332985226244226850859375,-91367246826064852244119907493600314084765625,-106765906191012331761767815613562286914375000,-146877924744604635578527399460810516540859375,
    v6,v10,v9,v15,v16,v17,v2,v1,-100802584463721802763759140691532052383046875,v22,-113056131282783632108193971078850112446562500,
    0,v18,v11,v12,v6,v19,v20,v0,v13,v8,v2,v1]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score32_ok : passes q32 = true := passes_of_fast _ bounds32 (by decide +kernel)
private def bounds33 : Bounds :=
  let v0 : ℤ := -124779600384044259742990380606856017371484375
  let v1 : ℤ := -249559200768088519485980761213712034742968750
  let v2 : ℤ := -187154031343893107370636219598719507683203125
  let v3 : ℤ := -144261381872615823045307130086316894404687500
  let v4 : ℤ := -116792922984231176344570220978748667407421875
  let v5 : ℤ := -374338801152132779228971141820568052114453125
  let v6 : ℤ := -118672120339422104995943826238239696738281250
  let v7 : ℤ := 8456565378862452191345898218250582604687500
  let v8 : ℤ := -120551317694613033647317431497730726069140625
  let v9 : ℤ := 12214960089244309494093108737232641266406250
  let v10 : ℤ := 10335762734053380842719503477741611935546875
  let v11 : ℤ := 4698170668480594888598687699268523942968750
  let v12 : ℤ := 6577368023671523539972292958759553273828125
  let v13 : ℤ := -122430515049803962298691036757221755400000000
  let v14 : ℤ := -499118401536177038971961522427424069485937500
  let v15 : ℤ := -112094752315750581455971533279480143464453125
  let v16 : ℤ := 9396341336961189777197375398537047885937500
  let v17 : ℤ := -117732344381323367410092349057953231457031250
  let v18 : ℤ := -115853147026132438758718743798462202126171875
  ⟨#[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v1,v0,v0,v0,v0,
    -124748861919697695255291677983726980623437500,v2,v1,v0,v0,v0,
    -38963562977143126604633498958921754066406250,-81856212448420410929962588471324367344921875,v3,v2,v1,v0,v0,
    15973354799626166796840319256214699928125000,-11495104088758479903896589851353527069140625,-54387753560035764229225679363756140347656250,v4,v3,v2,v1,v0,
    v9,14094157444435238145466713996723670597265625,-13374301443949408555270195110844556400000000,-56266950915226692880599284623247169678515625,v6,v4,v3,v2,v1,
    v7,v10,v9,-15253498799140337206643800370335585730859375,-58146148270417621531972889882738199009375000,v8,v6,v4,v3,v2,
    v11,v12,v7,v10,-17132696154331265858017405629826615061718750,-60025345625608550183346495142229228340234375,v13,v8,v6,v4,v3,
    939775958098737585851477180286465281250000,2818973313289666237225082439777494612109375,v11,v12,v7,-19011893509522194509391010889317644392578125,-61904542980799478834720100401720257671093750,-124309712404994890950064642016712784730859375,v13,v8,v6,v4],
   #[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v14,v5,v5,v5,v5,
    -249497723839395390510583355967453961246875000,-311902893263590802625927897582446488306640625,-374308062687786214741272439197439015366406250,-436713232111981626856616980812431542426171875,v14,v5,
    -77927125954286253209266997917843508132812500,-120819775425563537534596087430246121411328125,-183224944849758949649940629045238648471093750,-226117594321036233975269718557641261749609375,-288522763745231646090614260172633788809375000,-331415413216508930415943349685036402087890625,-393820582640704342531287891300028929147656250,
    31946709599252333593680638512429399856250000,4478250710867686892943729404861172858984375,-38414398760409597432385360107541440419531250,-100819568184605009547729901722533967479296875,-128288027072989656248466810830102194476562500,-171180676544266940573795900342504807755078125,-233585845968462352689140441957497334814843750,-261054304856846999389877351065065561812109375,
    24429920178488618988186217474465282532812500,26309117533679547639559822733956311863671875,-1159341354705099061177086373611915133593750,-44051990825982383386506175886014528412109375,-106457160250177795501850717501007055471875000,-104577962894986866850477112241516026141015625,-132046421783371513551214021349084253138281250,-174939071254648797876543110861486866416796875,-237344240678844209991887652476479393476562500,
    16913130757724904382691796436501165209375000,18792328112915833034065401695992194540234375,20671525468106761685439006955483223871093750,-6796933420277885015297902152085003126171875,-49689582891555169340626991664487616404687500,v15,-110215554960559652804597928019989114133593750,-108336357605368724153224322760498084802734375,-135804816493753370853961231868066311800000000,-178697465965030655179290321380468925078515625,
    v16,11275538692152118428570980658028077216796875,13154736047343047079944585917519106547656250,15033933402533975731318191177010135878515625,-12434525485850670969418717930558091118750000,-55327174957127955294747807442960704397265625,v17,v18,-113973949670941510107345138538971172795312500,v15,-139563211204135228156708442387048370461718750,
    1879551916197475171702954360572930562500000,3758749271388403823076559620063959893359375,5637946626579332474450164879554989224218750,7517143981770261125823770139046018555078125,v16,-18072117551423456923539533709031179111328125,-60964767022700741248868623221433792389843750,-123369936446896153364213164836426319449609375,-121490739091705224712839559576935290118750000,-119611541736514296061465954317444260787890625,v17,v18]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score33_ok : passes q33 = true := passes_of_fast _ bounds33 (by decide +kernel)
private def bounds34 : Bounds :=
  let v0 : ℤ := -103273326523269927818169460365527287244062500
  let v1 : ℤ := -206546653046539855636338920731054574488125000
  let v2 : ℤ := -21749444654484711594912719749254556872656250
  let v3 : ℤ := -103531611681813114313456589184906453282187500
  let v4 : ℤ := -30430314628047287059350788978133849090468750
  let v5 : ℤ := -118488483837293571347844854854594211789296875
  let v6 : ℤ := -309819979569809783454508381096581861732187500
  let v7 : ℤ := -258285158543186495287128819379166038125000
  let v8 : ℤ := -15215157314023643529675394489066924545234375
  let v9 : ℤ := -43498889308969423189825439498509113745312500
  let v10 : ℤ := -36964601968508355124588114238321481417890625
  let v11 : ℤ := -125022771177754639413082180114781844116718750
  let v12 : ℤ := -774855475629559485861386458137498114375000
  let v13 : ℤ := -103789896840356300808743718004285619320312500
  let v14 : ℤ := -45645471942070930589026183467200773635703125
  let v15 : ℤ := -32909738915987437534259754185860124197031250
  let v16 : ℤ := -38204314112478430362042596842184618971171875
  let v17 : ℤ := -119728195981263646585299337458457349342578125
  let v18 : ℤ := -413093306093079711272677841462109148976250000
  let v19 : ℤ := -148918798465340858407195643832728060879765625
  let v20 : ℤ := -133703641151317214877520249343661136334531250
  let v21 : ℤ := -86997778617938846379650878997018227490625000
  let v22 : ℤ := -80463491277477778314413553736830595163203125
  let v23 : ℤ := -73929203937016710249176228476642962835781250
  let v24 : ℤ := -65248333963454134784738159247763670617968750
  let v25 : ℤ := -168521660486724062602907619613290957862031250
  let v26 : ℤ := -65819477831974875068519508371720248394062500
  let v27 : ℤ := -71114053028465867896302351028044743168203125
  let v28 : ℤ := -76408628224956860724085193684369237942343750
  let v29 : ℤ := -81703203421447853551868036340693732716484375
  let v30 : ℤ := -152637934897251084119559091644317473539609375
  ⟨#[0,
    0,0,
    0,0,0,
    v1,v0,v0,v0,
    0,v0,v1,v0,v0,
    0,0,v0,v0,v1,v0,
    0,0,0,v0,v0,v0,v1,
    -516570317086372990574257638758332076250000,v7,v7,v7,v3,v0,v0,v0,
    v4,-15473442472566830024962523308446090583359375,v8,v8,v8,v5,v3,v0,v0,
    v9,v10,v4,v2,v2,v2,v11,v5,v3,v0,
    v15,v16,v9,v10,v4,v2,v2,v17,v11,v5,v3,
    -30906546227293015491329359560047664375000,-16470322731107365274875541772710085930703125,v15,v16,v9,v10,v4,v2,-103288779796383574325915125045307311076250000,v17,v11,v5],
   #[0,
    0,0,
    0,0,0,
    v18,v6,v6,v6,
    0,v0,v1,v6,v18,
    0,0,v0,v0,v1,v1,
    0,0,0,v0,v0,v0,v1,
    -1033140634172745981148515277516664152500000,v12,v12,v12,-104048181998899487304030846823664785358437500,v13,v13,v13,
    -60860629256094574118701577956267698180937500,-45903757100614117084313312286579939673828125,v14,v14,v14,v19,-133961926309860401372807378163040302372656250,v20,v20,
    v21,v22,v23,-67394916596555642183938903216455330508359375,v24,v24,v25,-161987373146262994537670294353103325534609375,-155453085805801926472432969092915693207187500,v19,
    v26,v27,v28,v29,v21,v22,v23,v30,-157932510093742076947341934300641968313750000,-163227085290233069775124776956966463087890625,v25,
    -61813092454586030982658719120095328750000,-16501229277334658290366871132270133595078125,-32940645462214730549751083545420171861406250,-49380061647094802809135295958570210127734375,v26,v27,v28,v29,-103319686342610867341406454404867358740625000,-119759102527490939600790666818017397006953125,-136198518712371011860174879231167435273281250,v30]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score34_ok : passes q34 = true := passes_of_fast _ bounds34 (by decide +kernel)
private def bounds35 : Bounds :=
  let v0 : ℤ := -124397011236700058131033471119050378878093596
  let v1 : ℤ := -248794022473400116262066942238100757756187192
  let v2 : ℤ := -131428106480467193788975448034319765645249692
  let v3 : ℤ := -35289861422983939677589557447939765002280942
  let v4 : ℤ := -24676025955259105496736755639239269268296567
  let v5 : ℤ := -142041941948192027969828249843020261379234067
  let v6 : ℤ := -373191033710100174393100413357151136634280788
  let v7 : ℤ := -7031095243767135657941976915269386767156096
  let v8 : ℤ := -17644930711491969838794778723969882501140471
  let v9 : ℤ := -42175879354165859720522435429777863907749692
  let v10 : ℤ := -38732870388574899699055996438858814455015317
  let v11 : ℤ := -21087939677082929860261217714888931953874846
  let v12 : ℤ := -145484950913782987991294688833939310831968442
  let v13 : ℤ := -21093285731301406973825930745808160301468288
  let v14 : ℤ := -138459201724234329446917424949589152412405788
  let v15 : ℤ := -52934792134475909516384336171909647503421413
  let v16 : ℤ := -29769629985500524820033197374157537750718442
  let v17 : ℤ := -35972754669833192270277816401967700829234067
  let v18 : ℤ := -139281826229450320541050069806129147753452817
  let v19 : ℤ := -497588044946800232524133884476201515512374384
  let v20 : ℤ := -70579722845967879355179114895879530004561884
  let v21 : ℤ := -177331803371175967647417807290960026381515009
  let v22 : ℤ := -159686872659683997808623028566990143880374538
  let v23 : ℤ := -84351758708331719441044870859555727815499384
  let v24 : ℤ := -80908749742740759419578431868636678362765009
  let v25 : ℤ := -77465740777149799398111992877717628910030634
  let v26 : ℤ := -187660830267948847711817124263717174739718134
  let v27 : ℤ := -59539259971001049640066394748315075501436884
  let v28 : ℤ := -65742384655333717090311013776125238579952509
  let v29 : ℤ := -71945509339666384540555632803935401658468134
  let v30 : ℤ := -78148634023999051990800251831745564736983759
  let v31 : ℤ := -169051456214950845361083267180286685504171259
  ⟨#[0,
    0,0,
    0,0,0,
    v1,v0,v0,v0,
    0,v0,v1,v0,v0,
    0,0,v0,v0,v1,v0,
    0,0,0,v0,v0,v0,v1,
    -14062190487534271315883953830538773534312192,v7,v7,v7,v2,v0,v0,v0,
    v3,v4,v8,v8,v8,v5,v2,v0,v0,
    v9,v10,v3,v4,v11,v11,v12,v5,v2,v0,
    v16,v17,v9,v10,v3,v4,v11,v18,v12,v5,v2,
    -15378741091519486380921228130684031187192,-14892504363296022153207059301144110890952817,v16,v17,v9,v10,v3,v4,-124404700607245817874223931733115720893687192,v18,v12,v5],
   #[0,
    0,0,
    0,0,0,
    v19,v6,v6,v6,
    0,v0,v1,v6,v19,
    0,0,v0,v0,v1,v1,
    0,0,0,v0,v0,v0,v1,
    -28124380975068542631767907661077547068624384,v13,v13,v13,-145490296968001465104859401864858539179561884,v14,v14,v14,
    v20,-59965887378243045174326313087179034270577509,v15,v15,v15,v21,-166717967903451133466565005482259530647530634,v22,v22,
    v23,v24,v25,-74022731811558839376645553886798579457296259,v20,-63263819031248789580783653144666795861624538,v26,-184217821302357887690350685272798125286983759,-180774812336766927668884246281879075834249384,v21,
    v27,v28,v29,v30,v23,v24,v25,v31,-175254580899283512811327886208096848582686884,-181457705583616180261572505235907011661202509,v26,
    -30757482183038972761842456261368062374384,-14907883104387541639587980529274794922140009,-29785008726592044306414118602288221781905634,-44662134348796546973240256675301648641671259,v27,v28,v29,v30,-124420079348337337360604852961246404924874384,-139297204970541840027430991034259831784640009,-154174330592746342694257129107273258644405634,v31]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score35_ok : passes q35 = true := passes_of_fast _ bounds35 (by decide +kernel)
private def bounds36 : Bounds :=
  let v0 : ℤ := -149599908011573306076132444069337500000
  let v1 : ℤ := -56578640726510389595086578564250781250
  let v2 : ℤ := -299199816023146612152264888138675000000
  let v3 : ℤ := -206178548738083695671219022633588281250
  let v4 : ℤ := -448799724034719918228397332208012500000
  let v5 : ℤ := 1249189632535415000940942669843750000
  let v6 : ℤ := 624594816267707500470471334921875000
  let v7 : ℤ := -148975313195305598575661972734415625000
  let v8 : ℤ := -598399632046293224304529776277350000000
  ⟨#[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v2,v0,v0,v0,v0,
    -113157281453020779190173157128501562500,v3,v2,v0,v0,v0,
    0,v1,v0,v3,v2,v0,v0,
    0,0,v1,v0,v0,v3,v2,v0,
    0,0,0,v1,v0,v0,v0,v3,v2,
    0,0,0,0,v1,v0,v0,v0,v0,v3,
    0,0,0,0,0,v1,v0,v0,v0,v0,v0,
    v5,v6,0,0,0,0,-55954045910242682094616107229328906250,v7,v0,v0,v0,v0],
   #[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v8,v4,v4,v4,v4,
    -226314562906041558380346314257003125000,-319335830191104474861392179762089843750,-412357097476167391342438045267176562500,-505378364761230307823483910772263281250,v8,v4,
    0,v1,v0,v3,v2,-355778456749657001747351466702925781250,v4,
    0,0,v1,v0,v0,v3,v2,v2,
    0,0,0,v1,v0,v0,v0,v3,v2,
    0,0,0,0,v1,v0,v0,v0,v0,v3,
    0,0,0,0,0,v1,v0,v0,v0,v0,v0,
    2498379265070830001881885339687500000,1873784448803122501411414004765625000,v5,v6,0,0,-54704856277707267093675164559485156250,-147726123562770183574721030064571875000,-148350718379037891075191501399493750000,v7,v0,v0]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score36_ok : passes q36 = true := passes_of_fast _ bounds36 (by decide +kernel)
private def bounds37 : Bounds :=
  let v0 : ℤ := -181615795915966098252663800203593750000
  let v1 : ℤ := -37703602991629335465311861756250000000
  let v2 : ℤ := -94947898565337968128658384614218750000
  let v3 : ℤ := -219319398907595433717975661959843750000
  let v4 : ℤ := -276563694481304066381322184817812500000
  let v5 : ℤ := -363231591831932196505327600407187500000
  let v6 : ℤ := -544847387747898294757991400610781250000
  let v7 : ℤ := -726463183663864393010655200814375000000
  ⟨#[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v5,v0,v0,v0,v0,
    -189895797130675936257316769228437500000,v4,v5,v0,v0,v0,
    -75407205983258670930623723512500000000,-132651501556967303593970246370468750000,v3,v4,v5,v0,v0,
    0,v1,v2,v0,v3,v4,v5,v0,
    0,0,v1,v2,v0,v0,v3,v4,v5,
    0,0,0,v1,v2,v0,v0,v0,v3,v4,
    0,0,0,0,v1,v2,v0,v0,v0,v0,v3,
    0,0,0,0,0,v1,v2,v0,v0,v0,v0,v0],
   #[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v7,v6,v6,v6,v6,
    -379791594261351872514633538456875000000,-466459491611980002638638954046250000000,-553127388962608132762644369635625000000,-639795286313236262886649785225000000000,v7,v6,
    -150814411966517341861247447025000000000,-208058707540225974524593969882968750000,-294726604890854104648599385472343750000,-351970900464562737311945908330312500000,-438638797815190867435951323919687500000,-495883093388899500099297846777656250000,-582550990739527630223303262367031250000,
    0,v1,v2,v0,v3,v4,v5,-400935194823561531970639462163437500000,
    0,0,v1,v2,v0,v0,v3,v4,v5,
    0,0,0,v1,v2,v0,v0,v0,v3,v4,
    0,0,0,0,v1,v2,v0,v0,v0,v0,v3,
    0,0,0,0,0,v1,v2,v0,v0,v0,v0,v0]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score37_ok : passes q37 = true := passes_of_fast _ bounds37 (by decide +kernel)
private def bounds38 : Bounds :=
  let v0 : ℤ := -100992225618264018813964636763415956208
  let v1 : ℤ := -201984451236528037627929273526831912416
  let v2 : ℤ := -30309209512260058227193035763637831208
  let v3 : ℤ := -101983311865145911408186391305039724916
  let v4 : ℤ := -44209109598021141509261180381042849916
  let v5 : ℤ := -123096780417274589568595226953937381166
  let v6 : ℤ := -302976676854792056441893910290247868624
  let v7 : ℤ := -991086246881892594221754541623768708
  let v8 : ℤ := -22104554799010570754630590190521424958
  let v9 : ℤ := -60618419024520116454386071527275662416
  let v10 : ℤ := -52413764311270628981823625954159256166
  let v11 : ℤ := -131301435130524077041157672527053787416
  let v12 : ℤ := -2973258740645677782665263624871306124
  let v13 : ℤ := -102974398112027804002408145846663493624
  let v14 : ℤ := -66313664397031712263891770571564274874
  let v15 : ℤ := -121236838049040232908772143054551324832
  let v16 : ℤ := -44577026369550890377368786846360037416
  let v17 : ℤ := -52597722697035503415877429186817849916
  let v18 : ℤ := -123280738803039464002649030186595974916
  let v19 : ℤ := -403968902473056075255858547053663824832
  let v20 : ℤ := -167305890015295731077856407334980231082
  let v21 : ℤ := -145201335216285160323225817144458806124
  let v22 : ℤ := -113032183335790745436209697481434918582
  let v23 : ℤ := -104827528622541257963647251908318512332
  let v24 : ℤ := -90927628536780174681579107290913493624
  let v25 : ℤ := -191919854155044193495543744054329449832
  let v26 : ℤ := -89154052739101780754737573692720074832
  let v27 : ℤ := -97174749066586393793246216033177887332
  let v28 : ℤ := -105195445394071006831754858373635699832
  let v29 : ℤ := -113216141721555619870263500714093512332
  let v30 : ℤ := -167857765172590354380017817032956012332
  ⟨#[0,
    0,0,
    0,0,0,
    v1,v0,v0,v0,
    0,v0,v1,v0,v0,
    0,0,v0,v0,v1,v0,
    0,0,0,v0,v0,v0,v1,
    -1982172493763785188443509083247537416,v7,v7,v7,v3,v0,v0,v0,
    v4,-23095641045892463348852344732145193666,v8,v8,v8,v5,v3,v0,v0,
    v9,v10,v4,v2,v2,v2,v11,v5,v3,v0,
    v16,v17,v9,v10,v4,v2,v2,v18,v11,v5,v3,
    -18079036898722503214964778725662416,-22297552703224806440291875812542849916,v16,v17,v9,v10,v4,v2,-101001265136713380065572119152778787416,v18,v11,v5],
   #[0,
    0,0,
    0,0,0,
    v19,v6,v6,v6,
    0,v0,v1,v6,v19,
    0,0,v0,v0,v1,v1,
    0,0,0,v0,v0,v0,v1,
    -3964344987527570376887018166495074832,v12,v12,v12,-103965484358909696596629900388287262332,v13,v13,v13,
    -88418219196042283018522360762085699832,-67304750643913604858113525113188043582,v14,v14,v14,v20,-146192421463167052917447571686082574832,v21,v21,
    v15,v22,v23,-96622873909291770491084806335202106082,v24,v24,v25,-183715199441794706022981298481213043582,-175510544728545218550418852908096637332,v20,
    v26,v27,v28,v29,v15,v22,v23,v30,-175878461500074967418526459373413824832,-183899157827559580457035101713871637332,v25,
    -36158073797445006429929557451324832,-22315631740123528943506840591268512332,-44595105406449612880583751625085699832,-66874579072775696817660662658902887332,v26,v27,v28,v29,v15,-123298817839938186505863994965321637332,-145578291506264270442940905999138824832,v30]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score38_ok : passes q38 = true := passes_of_fast _ bounds38 (by decide +kernel)
private def bounds39 : Bounds :=
  let v0 : ℤ := -183138314199978333474915149332139698182
  let v1 : ℤ := -366276628399956666949830298664279396364
  let v2 : ℤ := -31153358756348891209388761803099708864
  let v3 : ℤ := -198714993578152779079609530233689552614
  let v4 : ℤ := -55713172454179989913488829744787208864
  let v5 : ℤ := -43433265605264440561438795773943458864
  let v6 : ℤ := -210994900427068328431659564204533302614
  let v7 : ℤ := -549414942599935000424745447996419094546
  let v8 : ℤ := -15576679378174445604694380901549854432
  let v9 : ℤ := -61170568397308221780633671533037208864
  let v10 : ℤ := -58441870425744105847061250638912208864
  let v11 : ℤ := -213723598398632444365231985098658302614
  let v12 : ℤ := -46730038134523336814083142704649563296
  let v13 : ℤ := -214291672956327224684303911135239407046
  let v14 : ℤ := -27856586227089994956744414872393604432
  let v15 : ℤ := -41330104059995054944401479049099708864
  let v16 : ℤ := -51250336228651638362517575291068458864
  let v17 : ℤ := -203803366229975860947115888856689552614
  let v18 : ℤ := -732553256799913333899660597328558792728
  let v19 : ℤ := -111426344908359979826977659489574417728
  let v20 : ℤ := -99146438059444430474927625518730667728
  let v21 : ℤ := -83569758681269984870233244617180813296
  let v22 : ℤ := -266708072881248318345148393949320511478
  let v23 : ℤ := -122341136794616443561267343066074417728
  let v24 : ℤ := -119612438823052327627694922171949417728
  let v25 : ℤ := -116883740851488211694122501277824417728
  let v26 : ℤ := -274894166795940666145865656631695511478
  let v27 : ℤ := -82660208119990109888802958098199417728
  let v28 : ℤ := -92580440288646693306919054340168167728
  let v29 : ℤ := -102500672457303276725035150582136917728
  let v30 : ℤ := -112420904625959860143151246824105667728
  let v31 : ℤ := -245133470289970915891517367905789261478
  ⟨#[0,
    0,0,
    0,0,0,
    v1,v0,v0,v0,
    0,v0,v1,v0,v0,
    0,0,v0,v0,v1,v0,
    0,0,0,v0,v0,v0,v1,
    v2,v8,v8,v8,v3,v0,v0,v0,
    v4,v5,v2,v14,v14,v6,v3,v0,v0,
    v9,v10,v4,v5,v2,-30585284198654110890316835766518604432,v11,v6,v3,v0,
    v15,v16,v9,v10,v4,v5,v2,v17,v11,v6,v3,
    -54614348741611598303759430474708864,-20692359204368333271352619239787208864,v15,v16,v9,v10,v4,v5,-183165621374349139274067029047377052614,v17,v11,v6],
   #[0,
    0,0,
    0,0,0,
    v18,v7,v7,v7,
    0,v0,v1,v7,v18,
    0,0,v0,v0,v1,v1,
    0,0,0,v0,v0,v0,v1,
    -62306717512697782418777523606199417728,v12,v12,v12,-229868352334501670288998292036789261478,v13,v13,v13,
    v19,v20,-86866531210528881122877591547886917728,v21,v21,v22,-254428166032332768993098359978476761478,-242148259183417219641048326007633011478,-238851486654158323388403979076926907046,
    v23,v24,v25,-114155042879924095760550080383699417728,v19,v20,v26,-272165468824376550212293235737570511478,-269436770852812434278720814843445511478,v22,
    v27,v28,v29,v30,v23,v24,v25,v31,-255053702458627499309633464147758011478,-264973934627284082727749560389726761478,v26,
    -109228697483223196607518860949417728,-20746973553109944869656378670261917728,-41384718408736666542705238479574417728,-62022463264363388215754098288886917728,v27,v28,v29,v30,-183220235723090750872370788477851761478,-203857980578717472545419648287164261478,-224495725434344194218468508096476761478,v31]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score39_ok : passes q39 = true := passes_of_fast _ bounds39 (by decide +kernel)
end JaegerLP

namespace JaegerLP
open JaegerPairs
private def bounds40 : Bounds :=
  let v0 : ℤ := -183138314199978333474915149332139698182
  let v1 : ℤ := -366276628399956666949830298664279396364
  let v2 : ℤ := -31153358756348891209388761803099708864
  let v3 : ℤ := -198714993578152779079609530233689552614
  let v4 : ℤ := -55713172454179989913488829744787208864
  let v5 : ℤ := -43433265605264440561438795773943458864
  let v6 : ℤ := -210994900427068328431659564204533302614
  let v7 : ℤ := -549414942599935000424745447996419094546
  let v8 : ℤ := -15576679378174445604694380901549854432
  let v9 : ℤ := -61170568397308221780633671533037208864
  let v10 : ℤ := -58441870425744105847061250638912208864
  let v11 : ℤ := -213723598398632444365231985098658302614
  let v12 : ℤ := -46730038134523336814083142704649563296
  let v13 : ℤ := -214291672956327224684303911135239407046
  let v14 : ℤ := -27856586227089994956744414872393604432
  let v15 : ℤ := -41330104059995054944401479049099708864
  let v16 : ℤ := -51250336228651638362517575291068458864
  let v17 : ℤ := -203803366229975860947115888856689552614
  let v18 : ℤ := -732553256799913333899660597328558792728
  let v19 : ℤ := -111426344908359979826977659489574417728
  let v20 : ℤ := -99146438059444430474927625518730667728
  let v21 : ℤ := -83569758681269984870233244617180813296
  let v22 : ℤ := -266708072881248318345148393949320511478
  let v23 : ℤ := -122341136794616443561267343066074417728
  let v24 : ℤ := -119612438823052327627694922171949417728
  let v25 : ℤ := -116883740851488211694122501277824417728
  let v26 : ℤ := -274894166795940666145865656631695511478
  let v27 : ℤ := -82660208119990109888802958098199417728
  let v28 : ℤ := -92580440288646693306919054340168167728
  let v29 : ℤ := -102500672457303276725035150582136917728
  let v30 : ℤ := -112420904625959860143151246824105667728
  let v31 : ℤ := -245133470289970915891517367905789261478
  ⟨#[0,
    0,0,
    0,0,0,
    v1,v0,v0,v0,
    0,v0,v1,v0,v0,
    0,0,v0,v0,v1,v0,
    0,0,0,v0,v0,v0,v1,
    v2,v8,v8,v8,v3,v0,v0,v0,
    v4,v5,v2,v14,v14,v6,v3,v0,v0,
    v9,v10,v4,v5,v2,-30585284198654110890316835766518604432,v11,v6,v3,v0,
    v15,v16,v9,v10,v4,v5,v2,v17,v11,v6,v3,
    -54614348741611598303759430474708864,-20692359204368333271352619239787208864,v15,v16,v9,v10,v4,v5,-183165621374349139274067029047377052614,v17,v11,v6],
   #[0,
    0,0,
    0,0,0,
    v18,v7,v7,v7,
    0,v0,v1,v7,v18,
    0,0,v0,v0,v1,v1,
    0,0,0,v0,v0,v0,v1,
    -62306717512697782418777523606199417728,v12,v12,v12,-229868352334501670288998292036789261478,v13,v13,v13,
    v19,v20,-86866531210528881122877591547886917728,v21,v21,v22,-254428166032332768993098359978476761478,-242148259183417219641048326007633011478,-238851486654158323388403979076926907046,
    v23,v24,v25,-114155042879924095760550080383699417728,v19,v20,v26,-272165468824376550212293235737570511478,-269436770852812434278720814843445511478,v22,
    v27,v28,v29,v30,v23,v24,v25,v31,-255053702458627499309633464147758011478,-264973934627284082727749560389726761478,v26,
    -109228697483223196607518860949417728,-20746973553109944869656378670261917728,-41384718408736666542705238479574417728,-62022463264363388215754098288886917728,v27,v28,v29,v30,-183220235723090750872370788477851761478,-203857980578717472545419648287164261478,-224495725434344194218468508096476761478,v31]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score40_ok : passes q40 = true := passes_of_fast _ bounds40 (by decide +kernel)
private def bounds41 : Bounds :=
  let v0 : ℤ := -2502340519195629008469414821601562500
  let v1 : ℤ := -523245213871177862184449507226562500
  let v2 : ℤ := -1307517939224940766482972494472656250
  let v3 : ℤ := -3025585733066806870653864328828125000
  let v4 : ℤ := -3809858458420569774952387316074218750
  let v5 : ℤ := -5004681038391258016938829643203125000
  let v6 : ℤ := -7507021557586887025408244464804687500
  let v7 : ℤ := -10009362076782516033877659286406250000
  ⟨#[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v5,v0,v0,v0,v0,
    -2615035878449881532965944988945312500,v4,v5,v0,v0,v0,
    -1046490427742355724368899014453125000,-1830763153096118628667422001699218750,v3,v4,v5,v0,v0,
    0,v1,v2,v0,v3,v4,v5,v0,
    0,0,v1,v2,v0,v0,v3,v4,v5,
    0,0,0,v1,v2,v0,v0,v0,v3,v4,
    0,0,0,0,v1,v2,v0,v0,v0,v0,v3,
    0,0,0,0,0,v1,v2,v0,v0,v0,v0,v0],
   #[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v7,v6,v6,v6,v6,
    -5230071756899763065931889977890625000,-6424894336870451307918332305019531250,-7619716916841139549904774632148437500,-8814539496811827791891216959277343750,v7,v6,
    -2092980855484711448737798028906250000,-2877253580838474353036321016152343750,-4072076160809162595022763343281250000,-4856348886162925499321286330527343750,-6051171466133613741307728657656250000,-6835444191487376645606251644902343750,-8030266771458064887592693972031250000,
    0,v1,v2,v0,v3,v4,v5,-5527926252262435879123279150429687500,
    0,0,v1,v2,v0,v0,v3,v4,v5,
    0,0,0,v1,v2,v0,v0,v0,v3,v4,
    0,0,0,0,v1,v2,v0,v0,v0,v0,v3,
    0,0,0,0,0,v1,v2,v0,v0,v0,v0,v0]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score41_ok : passes q41 = true := passes_of_fast _ bounds41 (by decide +kernel)
private def bounds42 : Bounds :=
  let v0 : ℤ := -2253367770505330269660455037051562500
  let v1 : ℤ := -2446633165613238556979126525325000000
  let v2 : ℤ := -3256442634601294173554312521764843750
  let v3 : ℤ := -193265395107908287318671488273437500
  let v4 : ℤ := -1003074864095963903893857484713281250
  let v5 : ℤ := -4506735541010660539320910074103125000
  let v6 : ℤ := -6760103311515990808981365111154687500
  let v7 : ℤ := 17319589737903927393419649375000000
  let v8 : ℤ := 8659794868951963696709824687500000
  let v9 : ℤ := -2244707975636378305963745212364062500
  let v10 : ℤ := -9013471082021321078641820148206250000
  ⟨#[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v5,v0,v0,v0,v0,
    -2006149728191927807787714969426562500,v2,v5,v0,v0,v0,
    -386530790215816574637342976546875000,-1196340259203872191212528972986718750,v1,v2,v5,v0,v0,
    0,v3,v4,v0,v1,v2,v5,v0,
    0,0,v3,v4,v0,v0,v1,v2,v5,
    0,0,0,v3,v4,v0,v0,v0,v1,v2,
    0,0,0,0,v3,v4,v0,v0,v0,v0,v1,
    v7,v8,0,0,0,-184605600238956323621961663585937500,-994415069227011940197147660025781250,v9,v0,v0,v0,v0],
   #[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v10,v6,v6,v6,v6,
    -4012299456383855615575429938853125000,-5262592362793221981342027491191406250,-6512885269202588347108625043529687500,-7763178175611954712875222595867968750,v10,v6,
    -773061580431633149274685953093750000,-1582871049419688765849871949533593750,-2833163955829055131616469501871875000,-3642973424817110748191655498311718750,-4893266331226477113958253050650000000,-5703075800214532730533439047089843750,-6953368706623899096300036599428125000,
    0,v3,v4,v0,v1,v2,v5,-4700000936118568826639581562376562500,
    0,0,v3,v4,v0,v0,v1,v2,v5,
    0,0,0,v3,v4,v0,v0,v0,v1,v2,
    0,0,0,0,v3,v4,v0,v0,v0,v0,v1,
    34639179475807854786839298750000000,25979384606855891090129474062500000,v7,v8,0,-167286010501052396228542014210937500,-977095479489108012803728010650781250,-2227388385898474378570325562989062500,-2236048180767426342267035387676562500,v9,v0,v0]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score42_ok : passes q42 = true := passes_of_fast _ bounds42 (by decide +kernel)
private def bounds43 : Bounds :=
  let v0 : ℤ := -2521317410478569981129278330606389666
  let v1 : ℤ := -5042634820957139962258556661212779332
  let v2 : ℤ := -419352574371019534498845183798716832
  let v3 : ℤ := -2730993697664079748378700922505748082
  let v4 : ℤ := -759952590871543145578862580704966832
  let v5 : ℤ := -589652582621281340038853882251841832
  let v6 : ℤ := -2901293705914341553918709620958873082
  let v7 : ℤ := -7563952231435709943387834991819168998
  let v8 : ℤ := -209676287185509767249422591899358416
  let v9 : ℤ := -837746260654753541585209438665904332
  let v10 : ℤ := -798849425763148343582036009685435582
  let v11 : ℤ := -2940190540805946751921883049939341832
  let v12 : ℤ := -629028861556529301748267775698075248
  let v13 : ℤ := -2940669984849589515628123514405106498
  let v14 : ℤ := -379976295435771572789431290352483416
  let v15 : ℤ := -565588543801591799744732379751841832
  let v16 : ℤ := -701667402228172670664970909208873082
  let v17 : ℤ := -2804111682379365881001644520482310582
  let v18 : ℤ := -10085269641914279924517113322425558664
  let v19 : ℤ := -1519905181743086291157725161409933664
  let v20 : ℤ := -1349605173492824485617716462956808664
  let v21 : ℤ := -1139928886307314718368293871057450248
  let v22 : ℤ := -3661246296785884699497572201663839914
  let v23 : ℤ := -1675492521309507083170418877331808664
  let v24 : ℤ := -1636595686417901885167245448351339914
  let v25 : ℤ := -1597698851526296687164072019370871164
  let v26 : ℤ := -3777936801460700293507092488605246164
  let v27 : ℤ := -1131177087603183599489464759503683664
  let v28 : ℤ := -1267255946029764470409703288960714914
  let v29 : ℤ := -1403334804456345341329941818417746164
  let v30 : ℤ := -1539413662882926212250180347874777414
  let v31 : ℤ := -3369700226180957680746376900234152414
  ⟨#[0,
    0,0,
    0,0,0,
    v1,v0,v0,v0,
    0,v0,v1,v0,v0,
    0,0,v0,v0,v1,v0,
    0,0,0,v0,v0,v0,v1,
    v2,v8,v8,v8,v3,v0,v0,v0,
    v4,v5,v2,v14,v14,v6,v3,v0,v0,
    v9,v10,v4,v5,v2,-418873130327376770792604719332952166,v11,v6,v3,v0,
    v15,v16,v9,v10,v4,v5,v2,v17,v11,v6,v3,
    -858973044089133632842520954966832,-283223758422840466688787450353404332,v15,v16,v9,v10,v4,v5,-2521746897000614547945699591083873082,v17,v11,v6],
   #[0,
    0,0,
    0,0,0,
    v18,v7,v7,v7,
    0,v0,v1,v7,v18,
    0,0,v0,v0,v1,v1,
    0,0,0,v0,v0,v0,v1,
    -838705148742039068997690367597433664,v12,v12,v12,-3150346272035099282877546106304464914,v13,v13,v13,
    v19,v20,-1179305165242562680077707764503683664,v21,v21,v22,-3490946288535622893957563503210714914,-3320646280285361088417554804757589914,-3281270001350113126708140911311356498,
    v23,v24,v25,-1558802016634691489160898590390402414,v19,v20,v26,-3739039966569095095503919059624777414,-3700143131677489897500745630644308664,v22,
    v27,v28,v29,v30,v23,v24,v25,v31,-3505779084607538551666615429691183664,-3641857943034119422586853959148214914,v26,
    -1717946088178267265685041909933664,-284082731466929600321629971308371164,-566447516845680933377574900706808664,-848812302224432266433519830105246164,v27,v28,v29,v30,-2522605870044703681578542112038839914,-2804970655423455014634487041437277414,-3087335440802206347690431970835714914,v31]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score43_ok : passes q43 = true := passes_of_fast _ bounds43 (by decide +kernel)
private def bounds44 : Bounds :=
  let v0 : ℤ := -1902480233923084997195511954266657154
  let v1 : ℤ := -3804960467846169994391023908533314308
  let v2 : ℤ := -2042041289135969899638843481332533058
  let v3 : ℤ := -744415185195796418013057026713001808
  let v4 : ℤ := -511768647810783111449860040422376808
  let v5 : ℤ := -2274687826520983206202040467623158058
  let v6 : ℤ := -5707440701769254991586535862799971462
  let v7 : ℤ := -139561055212884902443331527065875904
  let v8 : ℤ := -372207592597898209006528513356500904
  let v9 : ℤ := -887034747639738993058796028317689308
  let v10 : ℤ := -815724966417767705535926527515345558
  let v11 : ℤ := -443517373819869496529398014158844654
  let v12 : ℤ := -2345997607742954493724909968425501808
  let v13 : ℤ := -418683165638654707329994581197627712
  let v14 : ℤ := -2181602344348854802082175008398408962
  let v15 : ℤ := -1116622777793694627019585540069502712
  let v16 : ℤ := -619835757838538607250726681016126808
  let v17 : ℤ := -753435252739138800154761354666908058
  let v18 : ℤ := -2212398112842354300820875294774720558
  let v19 : ℤ := -7609920935692339988782047817066628616
  let v20 : ℤ := -1488830370391592836026114053426003616
  let v21 : ℤ := -3019103011716779624215097494336159866
  let v22 : ℤ := -2646895419118881415208568980979658962
  let v23 : ℤ := -1774069495279477986117592056635378616
  let v24 : ℤ := -1702759714057506698594722555833034866
  let v25 : ℤ := -1631449932835535411071853055030691116
  let v26 : ℤ := -3233032355382693486783705996743191116
  let v27 : ℤ := -1239671515677077214501453362032253616
  let v28 : ℤ := -1373271010577677407405488035683034866
  let v29 : ℤ := -1506870505478277600309522709333816116
  let v30 : ℤ := -1640470000378877793213557382984597366
  let v31 : ℤ := -2832233870680892908071601975790847366
  ⟨#[0,
    0,0,
    0,0,0,
    v1,v0,v0,v0,
    0,v0,v1,v0,v0,
    0,0,v0,v0,v1,v0,
    0,0,0,v0,v0,v0,v1,
    -279122110425769804886663054131751808,v7,v7,v7,v2,v0,v0,v0,
    v3,v4,v8,v8,v8,v5,v2,v0,v0,
    v9,v10,v3,v4,v11,v11,v12,v5,v2,v0,
    v16,v17,v9,v10,v3,v4,v11,v18,v12,v5,v2,
    -197748524226474164260101800501808,-310016753181382540707493391408314308,v16,v17,v9,v10,v3,v4,-1902579108185198234277642005166908058,v18,v12,v5],
   #[0,
    0,0,
    0,0,0,
    v19,v6,v6,v6,
    0,v0,v1,v6,v19,
    0,0,v0,v0,v1,v1,
    0,0,0,v0,v0,v0,v1,
    -558244220851539609773326108263503616,v13,v13,v13,-2321163399561739704525506535464284866,v14,v14,v14,
    v20,-1256183833006579529462917067135378616,v15,v15,v15,v21,-2786456474331766317651900508045534866,v22,v22,
    v23,v24,v25,-1560140151613564123548983554228347366,v20,-1330552121459608489588194042476533962,v26,-3161722574160722199260836495940847366,-3090412792938750911737966995138503616,v21,
    v27,v28,v29,v30,v23,v24,v25,v31,-2965833365581493100975636649441628616,-3099432860482093293879671323092409866,v26,
    -395497048452948328520203601003616,-310214501705609014871753493208816116,-620033506362765081414986782816628616,-929852511019921147958220072424441116,v27,v28,v29,v30,-1902776856709424708441902106967409866,-2212595861366580774985135396575222366,-2522414866023736841528368686183034866,v31]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score44_ok : passes q44 = true := passes_of_fast _ bounds44 (by decide +kernel)
private def bounds45 : Bounds :=
  let v0 : ℤ := -282598081124458431239792804062500
  let v1 : ℤ := -289581470588762438195407071562500
  let v2 : ℤ := -347863807838272028500971849375000
  let v3 : ℤ := -6983389464304006955614267500000
  let v4 : ℤ := -65265726713813597261179045312500
  let v5 : ℤ := -151752009018167600545033772343750
  let v6 : ℤ := -434350090142626031784826576406250
  let v7 : ℤ := -565196162248916862479585608125000
  let v8 : ℤ := -847794243373375293719378412187500
  let v9 : ℤ := -1130392324497833724959171216250000
  ⟨#[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v7,v0,v0,v0,v0,
    -303504018036335201090067544687500,v6,v7,v0,v0,v0,
    -130531453427627194522358090625000,-217017735731981197806212817656250,v2,v6,v7,v0,v0,
    -13966778928608013911228535000000,-72249116178117604216793312812500,-158735398482471607500648039843750,v1,v2,v6,v7,v0,
    0,v3,v4,v5,v0,v1,v2,v6,v7,
    0,0,v3,v4,v5,v0,v0,v1,v2,v6,
    0,0,0,v3,v4,v5,v0,v0,v0,v1,v2,
    0,0,0,0,v3,v4,v5,v0,v0,v0,v0,v1],
   #[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v9,v8,v8,v8,v8,
    -607008036072670402180135089375000,-737854108178961232874894121093750,-868700180285252063569653152812500,-999546252391542894264412184531250,v9,v8,
    -261062906855254389044716181250000,-347549189159608392328570908281250,-478395261265899223023329940000000,-564881543570253226307184667031250,-695727615676544057001943698750000,-782213897980898060285798425781250,-913059970087188890980557457500000,
    -27933557857216027822457070000000,-86215895106725618128021847812500,-172702177411079621411876574843750,-303548249517370452106635606562500,-361830586766880042412200384375000,-448316869071234045696055111406250,-579162941177524876390814143125000,-637445278427034466696378920937500,
    0,v3,v4,v5,v0,v1,v2,v6,v7,
    0,0,v3,v4,v5,v0,v0,v1,v2,v6,
    0,0,0,v3,v4,v5,v0,v0,v0,v1,v2,
    0,0,0,0,v3,v4,v5,v0,v0,v0,v0,v1]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score45_ok : passes q45 = true := passes_of_fast _ bounds45 (by decide +kernel)
private def bounds46 : Bounds :=
  let v0 : ℤ := -275983050346597739143332773437500
  let v1 : ℤ := -336256807419812207760570609375000
  let v2 : ℤ := -278786000738933399181265242187500
  let v3 : ℤ := -421931559155535429318165925781250
  let v4 : ℤ := -551966100693195478286665546875000
  let v5 : ℤ := -2802950392335660037932468750000
  let v6 : ℤ := -60273757073214468617237835937500
  let v7 : ℤ := -145948508808937690174833152343750
  let v8 : ℤ := -827949151039793217429998320312500
  let v9 : ℤ := 1868633594890440025288312500000
  let v10 : ℤ := 934316797445220012644156250000
  let v11 : ℤ := -275048733549152519130688617187500
  let v12 : ℤ := -1103932201386390956573331093750000
  ⟨#[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v4,v0,v0,v0,v0,
    -291897017617875380349666304687500,v3,v4,v0,v0,v0,
    -120547514146428937234475671875000,-206222265882152158792070988281250,v1,v3,v4,v0,v0,
    -5605900784671320075864937500000,-63076707465550128655170304687500,-148751459201273350212765621093750,v2,v1,v3,v4,v0,
    0,v5,v6,v7,v0,v2,v1,v3,v4,
    0,0,v5,v6,v7,v0,v0,v2,v1,v3,
    0,0,0,v5,v6,v7,v0,v0,v0,v2,v1,
    v9,v10,0,0,-1868633594890440025288312500000,-59339440275769248604593679687500,-145014192011492470162188996093750,v11,v0,v0,v0,v2],
   #[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v12,v8,v8,v8,v8,
    -583794035235750760699332609375000,-713828576773410809667832230468750,-843863118311070858636331851562500,-973897659848730907604831472656250,v12,v8,
    -241095028292857874468951343750000,-326769780028581096026546660156250,-456804321566241144995046281250000,-542479073301964366552641597656250,-672513614839624415521141218750000,-758188366575347637078736535156250,-888222908113007686047236156250000,
    -11211801569342640151729875000000,-68682608250221448731035242187500,-154357359985944670288630558593750,-284391901523604719257130179687500,-341862708204483527836435546875000,-427537459940206749394030863281250,-557572001477866798362530484375000,-615042808158745606941835851562500,
    0,v5,v6,v7,v0,v2,v1,v3,v4,
    0,0,v5,v6,v7,v0,v0,v2,v1,v3,
    0,0,0,v5,v6,v7,v0,v0,v0,v2,v1,
    3737267189780880050576625000000,2802950392335660037932468750000,v9,v10,0,-57470806680878808579305367187500,-143145558416602030136900683593750,-273180099954262079105400304687500,-274114416751707299118044460937500,v11,v0,-276917367144042959155976929687500]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score46_ok : passes q46 = true := passes_of_fast _ bounds46 (by decide +kernel)
private def bounds47 : Bounds :=
  let v0 : ℤ := -286373789521211328008532062929518
  let v1 : ℤ := -572747579042422656017064125859036
  let v2 : ℤ := -59236527116935071305218467421536
  let v3 : ℤ := -315992053079678863661141296640286
  let v4 : ℤ := -92546562962905554167769777421536
  let v5 : ℤ := -75891545039920312736494122421536
  let v6 : ℤ := -332647071002664105092416951640286
  let v7 : ℤ := -859121368563633984025596188788554
  let v8 : ℤ := -29618263558467535652609233710768
  let v9 : ℤ := -97460451135476445990486345234036
  let v10 : ℤ := -95003507049191000079128061327786
  let v11 : ℤ := -335104015088949551003775235546536
  let v12 : ℤ := -88854790675402606957827701132304
  let v13 : ℤ := -345610316638146399313750530351054
  let v14 : ℤ := -46273281481452777083884888710768
  let v15 : ℤ := -64562195965381520649850788046536
  let v16 : ℤ := -81011323550428983320168566640286
  let v17 : ℤ := -318654887503902088333457456952786
  let v18 : ℤ := -1145495158084845312034128251718072
  let v19 : ℤ := -185093125925811108335539554843072
  let v20 : ℤ := -168438108002825866904263899843072
  let v21 : ℤ := -138819844444358331251654666132304
  let v22 : ℤ := -425193633965569659260186729061822
  let v23 : ℤ := -194920902270952891980972690468072
  let v24 : ℤ := -192463958184667446069614406561822
  let v25 : ℤ := -190007014098382000158256122655572
  let v26 : ℤ := -432564466224425996994261580780572
  let v27 : ℤ := -129124391930763041299701576093072
  let v28 : ℤ := -145573519515810503970019354686822
  let v29 : ℤ := -162022647100857966640337133280572
  let v30 : ℤ := -178471774685905429310654911874322
  let v31 : ℤ := -383217083469283608983308244999322
  ⟨#[0,
    0,0,
    0,0,0,
    v1,v0,v0,v0,
    0,v0,v1,v0,v0,
    0,0,v0,v0,v1,v0,
    0,0,0,v0,v0,v0,v1,
    v2,v8,v8,v8,v3,v0,v0,v0,
    v4,v5,v2,v14,v14,v6,v3,v0,v0,
    v9,v10,v4,v5,v2,-48730225567738222995243172617018,v11,v6,v3,v0,
    v15,v16,v9,v10,v4,v5,v2,v17,v11,v6,v3,
    -51638914752729909818926171536,-32306917440067125279834857109036,v15,v16,v9,v10,v4,v5,-286399608978587692963441526015286,v17,v11,v6],
   #[0,
    0,0,
    0,0,0,
    v18,v7,v7,v7,
    0,v0,v1,v7,v18,
    0,0,v0,v0,v1,v1,
    0,0,0,v0,v0,v0,v1,
    -118473054233870142610436934843072,v12,v12,v12,-375228580196613934966359764061822,v13,v13,v13,
    v19,v20,-151783090079840625472988244843072,v21,v21,v22,-408538616042584417828911074061822,-391883598119599176397635419061822,-378920352484116882176301840351054,
    v23,v24,v25,-187550070012096554246897838749322,v19,v20,v26,-430107522138140551082903296874322,-427650578051855105171545012968072,v22,
    v27,v28,v29,v30,v23,v24,v25,v31,-399666211054331071653626023593072,-416115338639378534323943802186822,v26,
    -103277829505459819637852343072,-32358556354819855189653783280572,-64613834880134250559669714218072,-96869113405448645929685645155572,v27,v28,v29,v30,-286451247893340422873260452186822,-318706526418654818243276383124322,-350961804943969213613292314061822,v31]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score47_ok : passes q47 = true := passes_of_fast _ bounds47 (by decide +kernel)
end JaegerLP

namespace JaegerLP
open JaegerPairs
private def bounds48 : Bounds :=
  let v0 : ℤ := -279888061473792193873128572768526
  let v1 : ℤ := -559776122947584387746257145537052
  let v2 : ℤ := -52757315571143056844486772099552
  let v3 : ℤ := -306266719259363722295371958818302
  let v4 : ℤ := -87690412554375103159556903349552
  let v5 : ℤ := -70223864062759080002021837724552
  let v6 : ℤ := -323733267750979745452907024443302
  let v7 : ℤ := -839664184421376581619385718305578
  let v8 : ℤ := -26378657785571528422243386049776
  let v9 : ℤ := -94227361864207558434792292412052
  let v10 : ℤ := -90958887209291330797174597880802
  let v11 : ℤ := -327001742405895973090524718974552
  let v12 : ℤ := -79135973356714585266730158149328
  let v13 : ℤ := -332645377044935250717615344868078
  let v14 : ℤ := -43845206277187551579778451674776
  let v15 : ℤ := -62952167831374196546675556474552
  let v16 : ℤ := -78589764847790877490733924443302
  let v17 : ℤ := -311364145389479292146466351005802
  let v18 : ℤ := -1119552245895168775492514291074104
  let v19 : ℤ := -175380825108750206319113806699104
  let v20 : ℤ := -157914276617134183161578741074104
  let v21 : ℤ := -131535618831562654739335355024328
  let v22 : ℤ := -411423680305354848612463927792854
  let v23 : ℤ := -188454723728415116869584584824104
  let v24 : ℤ := -185186249073498889231966890292854
  let v25 : ℤ := -181917774418582661594349195761604
  let v26 : ℤ := -421229104270103531525317011386604
  let v27 : ℤ := -125904335662748393093351112949104
  let v28 : ℤ := -141541932679165074037409480917854
  let v29 : ℤ := -157179529695581754981467848886604
  let v30 : ℤ := -172817126711998435925526216855354
  let v31 : ℤ := -374316313220853488693141907480354
  ⟨#[0,
    0,0,
    0,0,0,
    v1,v0,v0,v0,
    0,v0,v1,v0,v0,
    0,0,v0,v0,v1,v0,
    0,0,0,v0,v0,v0,v1,
    v2,v8,v8,v8,v3,v0,v0,v0,
    v4,v5,v2,v14,v14,v6,v3,v0,v0,
    v9,v10,v4,v5,v2,-47113680932103779217396146206026,v11,v6,v3,v0,
    v15,v16,v9,v10,v4,v5,v2,v17,v11,v6,v3,
    -64671918006969259162515849552,-31508419874690582902919036162052,v15,v16,v9,v10,v4,v5,-279920397432795678502709830693302,v17,v11,v6],
   #[0,
    0,0,
    0,0,0,
    v18,v7,v7,v7,
    0,v0,v1,v7,v18,
    0,0,v0,v0,v1,v1,
    0,0,0,v0,v0,v0,v1,
    -105514631142286113688973544199104,v12,v12,v12,-359024034830506779139858730917854,v13,v13,v13,
    v19,v20,-140447728125518160004043675449104,v21,v21,v22,-393957131813738825454928862167854,-376490583322122802297393796542854,-367578474028167297032685476118078,
    v23,v24,v25,-178649299763666433956731501230354,v19,v20,v26,-417960629615187303887699316855354,-414692154960271076250081622324104,v22,
    v27,v28,v29,v30,v23,v24,v25,v31,-389953910237270169637200275449104,-405591507253686850581258643417854,v26,
    -129343836013938518325031699104,-31573091792697552162081552011604,-63016839749381165805838072324104,-94460587706064779449594592636604,v27,v28,v29,v30,-279985069350802647761872346542854,-311428817307486261405628866855354,-342872565264169875049385387167854,v31]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score48_ok : passes q48 = true := passes_of_fast _ bounds48 (by decide +kernel)
private def bounds49 : Bounds :=
  let v0 : ℤ := -4055657243428896286012017539062500
  let v1 : ℤ := -848047348251503828499918164062500
  let v2 : ℤ := -2119153872325673851674185566406250
  let v3 : ℤ := -4903704591680400114511935703125000
  let v4 : ℤ := -6174811115754570137686203105468750
  let v5 : ℤ := -8111314486857792572024035078125000
  let v6 : ℤ := -12166971730286688858036052617187500
  let v7 : ℤ := -16222628973715585144048070156250000
  ⟨#[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v5,v0,v0,v0,v0,
    -4238307744651347703348371132812500,v4,v5,v0,v0,v0,
    -1696094696503007656999836328125000,-2967201220577177680174103730468750,v3,v4,v5,v0,v0,
    0,v1,v2,v0,v3,v4,v5,v0,
    0,0,v1,v2,v0,v0,v3,v4,v5,
    0,0,0,v1,v2,v0,v0,v0,v3,v4,
    0,0,0,0,v1,v2,v0,v0,v0,v0,v3,
    0,0,0,0,0,v1,v2,v0,v0,v0,v0,v0],
   #[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v7,v6,v6,v6,v6,
    -8476615489302695406696742265625000,-10413118860405917841034574238281250,-12349622231509140275372406210937500,-14286125602612362709710238183593750,v7,v6,
    -3392189393006015313999672656250000,-4663295917080185337173940058593750,-6599799288183407771511772031250000,-7870905812257577794686039433593750,-9807409183360800229023871406250000,-11078515707434970252198138808593750,-13015019078538192686535970781250000,
    0,v1,v2,v0,v3,v4,v5,-8959361835109296400523953242187500,
    0,0,v1,v2,v0,v0,v3,v4,v5,
    0,0,0,v1,v2,v0,v0,v0,v3,v4,
    0,0,0,0,v1,v2,v0,v0,v0,v0,v3,
    0,0,0,0,0,v1,v2,v0,v0,v0,v0,v0]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score49_ok : passes q49 = true := passes_of_fast _ bounds49 (by decide +kernel)
private def bounds50 : Bounds :=
  let v0 : ℤ := -4323059728636946269734866123437500
  let v1 : ℤ := -5358104637190863429411201178125000
  let v2 : ℤ := -4469854826486541274638067167187500
  let v3 : ℤ := -6669413623717851778858684427343750
  let v4 : ℤ := -8646119457273892539469732246875000
  let v5 : ℤ := -146795097849595004903201043750000
  let v6 : ℤ := -1035044908553917159676335054687500
  let v7 : ℤ := -2346353895080905509123818303906250
  let v8 : ℤ := -12969179185910838809204598370312500
  let v9 : ℤ := 28029503923356600379324687500000
  let v10 : ℤ := 14014751961678300189662343750000
  let v11 : ℤ := -4309044976675267969545203779687500
  let v12 : ℤ := -17292238914547785078939464493750000
  ⟨#[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v4,v0,v0,v0,v0,
    -4692707790161811018247636607812500,v3,v4,v0,v0,v0,
    -2070089817107834319352670109375000,-3381398803634822668800153358593750,v1,v3,v4,v0,v0,
    -293590195699190009806402087500000,-1181840006403512164579536098437500,-2493148992930500514027019347656250,v2,v1,v3,v4,v0,
    0,v5,v6,v7,v0,v2,v1,v3,v4,
    0,0,v5,v6,v7,v0,v0,v2,v1,v3,
    0,0,0,v5,v6,v7,v0,v0,v0,v2,v1,
    v9,v10,0,0,-132780345887916704713538700000000,-1021030156592238859486672710937500,-2332339143119227208934155960156250,v11,v0,v0,v0,v2],
   #[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v12,v8,v8,v8,v8,
    -9385415580323622036495273215625000,-11362121413879662797106321035156250,-13338827247435703557717368854687500,-15315533080991744318328416674218750,v12,v8,
    -4140179634215668638705340218750000,-5451488620742656988152823467968750,-7428194454298697748763871287500000,-8739503440825686098211354536718750,-10716209274381726858822402356250000,-12027518260908715208269885605468750,-14004224094464755968880933425000000,
    -587180391398380019612804175000000,-1475430202102702174385938185937500,-2786739188629690523833421435156250,-4763445022185731284444469254687500,-5651694832890053439217603265625000,-6963003819417041788665086514843750,-8939709652973082549276134334375000,-9827959463677404704049268345312500,
    0,v5,v6,v7,v0,v2,v1,v3,v4,
    0,0,v5,v6,v7,v0,v0,v2,v1,v3,
    0,0,0,v5,v6,v7,v0,v0,v0,v2,v1,
    56059007846713200758649375000000,42044255885034900568987031250000,v9,v10,-104750841964560104334214012500000,-993000652668882259107348023437500,-2304309639195870608554831272656250,-4281015472751911369165879092187500,-4295030224713589669355541435937500,v11,v0,-4441825322563184674258742479687500]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score50_ok : passes q50 = true := passes_of_fast _ bounds50 (by decide +kernel)
private def bounds51 : Bounds :=
  let v0 : ℤ := -4086318526577386270366471975026258
  let v1 : ℤ := -8172637053154772540732943950052516
  let v2 : ℤ := -679472958201578978723687098490016
  let v3 : ℤ := -4426055005678175759728315524271266
  let v4 : ℤ := -1231498916873416273829063754740016
  let v5 : ℤ := -955485937537497626276375426615016
  let v6 : ℤ := -4702067985014094407281003852396266
  let v7 : ℤ := -12258955579732158811099415925078774
  let v8 : ℤ := -339736479100789489361843549245008
  let v9 : ℤ := -1357582660444259703336919278177516
  let v10 : ℤ := -1294540788658837988582991516458766
  let v11 : ℤ := -4765109856799516122034931614115016
  let v12 : ℤ := -1019209437302368468085530647735024
  let v13 : ℤ := -4765791484778965249090159073516274
  let v14 : ℤ := -615749458436708136914531877370008
  let v15 : ℤ := -916484253875115875394492926615016
  let v16 : ℤ := -1137033457159687789365706102396266
  let v17 : ℤ := -4544560653514944208063718438333766
  let v18 : ℤ := -16345274106309545081465887900105032
  let v19 : ℤ := -2462997833746832547658127509480032
  let v20 : ℤ := -2186984854410913900105439181355032
  let v21 : ℤ := -1847248375310124410743595632110024
  let v22 : ℤ := -5933566901887510681110067607136282
  let v23 : ℤ := -2715165320888519406673838556355032
  let v24 : ℤ := -2652123449103097691919910794636282
  let v25 : ℤ := -2589081577317675977165983032917532
  let v26 : ℤ := -6122692517243775825371850892292532
  let v27 : ℤ := -1832968507750231750788985853230032
  let v28 : ℤ := -2053517711034803664760199029011282
  let v29 : ℤ := -2274066914319375578731412204792532
  let v30 : ℤ := -2494616117603947492702625380573782
  let v31 : ℤ := -5461044907390060083458211364948782
  ⟨#[0,
    0,0,
    0,0,0,
    v1,v0,v0,v0,
    0,v0,v1,v0,v0,
    0,0,v0,v0,v1,v0,
    0,0,0,v0,v0,v0,v1,
    v2,v8,v8,v8,v3,v0,v0,v0,
    v4,v5,v2,v14,v14,v6,v3,v0,v0,
    v9,v10,v4,v5,v2,-678791330222129851668459639088758,v11,v6,v3,v0,
    v15,v16,v9,v10,v4,v5,v2,v17,v11,v6,v3,
    -1201319097964066461122004740016,-458842786486539970927807465677516,v15,v16,v9,v10,v4,v5,-4086919186126368303597032977396266,v17,v11,v6],
   #[0,
    0,0,
    0,0,0,
    v18,v7,v7,v7,
    0,v0,v1,v7,v18,
    0,0,v0,v0,v1,v1,
    0,0,0,v0,v0,v0,v1,
    -1358945916403157957447374196980032,v12,v12,v12,-5105527963879754738452002622761282,v13,v13,v13,
    v19,v20,-1910971875074995252552750853230032,v21,v21,v22,-5657553922551592033557379279011282,-5381540943215673386004690950886282,-5317817443450802544195535729766274,
    v23,v24,v25,-2526039705532254262412055271198782,v19,v20,v26,-6059650645458354110617923130573782,-5996608773672932395863995368855032,v22,
    v27,v28,v29,v30,v23,v24,v25,v31,-5681594110674631997429424540730032,-5902143313959203911400637716511282,v26,
    -2402638195928132922244009480032,-460044105584504037388929470417532,-917685572973079941855614931355032,-1375327040361655846322300392292532,v27,v28,v29,v30,-4088120505224332370058154982136282,-4545761972612908274524840443073782,-5003403440001484178991525904011282,v31]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score51_ok : passes q51 = true := passes_of_fast _ bounds51 (by decide +kernel)
private def bounds52 : Bounds :=
  let v0 : ℤ := -4407609238347666557858437560444402
  let v1 : ℤ := -8815218476695333115716875120888804
  let v2 : ℤ := -1000434682119592943521891494326304
  let v3 : ℤ := -4907826579407463029619383307607554
  let v4 : ℤ := -1472055715885793586080836456826304
  let v5 : ℤ := -1236245199002693264801363975576304
  let v6 : ℤ := -5143637096290563350898855788857554
  let v7 : ℤ := -13222827715042999673575312681333206
  let v8 : ℤ := -500217341059796471760945747163152
  let v9 : ℤ := -1517734534551000363042260286513804
  let v10 : ℤ := -1494895125218396974561548371670054
  let v11 : ℤ := -5166476505623166739379567703701304
  let v12 : ℤ := -1500652023179389415282837241489456
  let v13 : ℤ := -5408043920467259501380329054770706
  let v14 : ℤ := -736027857942896793040418228413152
  let v15 : ℤ := -996231203076219882553402241201304
  let v16 : ℤ := -1256982868813610122797831263857554
  let v17 : ℤ := -4905724839885776499135138681045054
  let v18 : ℤ := -17630436953390666231433750241777608
  let v19 : ℤ := -5908261261527055973141274801933858
  let v20 : ℤ := -2944111431771587172161672913652608
  let v21 : ℤ := -2708300914888486850882200432402608
  let v22 : ℤ := -6615692812176356936979692245683858
  let v23 : ℤ := -3035469069102000726084520573027608
  let v24 : ℤ := -3012629659769397337603808658183858
  let v25 : ℤ := -2989790250436793949123096743340108
  let v26 : ℤ := -6684211040174167102421827990215108
  let v27 : ℤ := -1992462406152439765106804482402608
  let v28 : ℤ := -2253214071889830005351233505058858
  let v29 : ℤ := -2513965737627220245595662527715108
  let v30 : ℤ := -2774717403364610485840091550371358
  let v31 : ℤ := -5901956042961996381688540922246358
  ⟨#[0,
    0,0,
    0,0,0,
    v1,v0,v0,v0,
    0,v0,v1,v0,v0,
    0,0,v0,v0,v1,v0,
    0,0,0,v0,v0,v0,v1,
    v2,v8,v8,v8,v3,v0,v0,v0,
    v4,v5,v2,v14,v14,v6,v3,v0,v0,
    v9,v10,v4,v5,v2,-758867267275500181521130143256902,v11,v6,v3,v0,
    v15,v16,v9,v10,v4,v5,v2,v17,v11,v6,v3,
    -543343393431421073599625576304,-498387273234825651813500933388804,v15,v16,v9,v10,v4,v5,-4407880910044382268395237373232554,v17,v11,v6],
   #[0,
    0,0,
    0,0,0,
    v18,v7,v7,v7,
    0,v0,v1,v7,v18,
    0,0,v0,v0,v1,v1,
    0,0,0,v0,v0,v0,v1,
    -2000869364239185887043782988652608,v12,v12,v12,v19,v13,v13,v13,
    v20,v21,-2472490398005386529602727951152608,-2236679881122286208323255469902608,-2208083573828690379121254685239456,v22,-6379882295293256615700219764433858,-6144071778410156294420747283183858,v19,
    v23,v24,v25,-2966950841104190560642384828496358,v20,v21,v26,-6661371630841563713941116075371358,-6638532221508960325460404160527608,v22,
    v27,v28,v29,v30,v23,v24,v25,v31,-6162707708699386621932969944902608,-6423459374436776862177398967558858,v26,
    -1086686786862842147199251152608,-498930616628257072887100558965108,-996774546469651303627001866777608,-1494618476311045534366903174590108,v27,v28,v29,v30,-4408424253437813689468836998808858,-4906268183279207920208738306621358,-5404112113120602150948639614433858,v31]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score52_ok : passes q52 = true := passes_of_fast _ bounds52 (by decide +kernel)
private def bounds53 : Bounds :=
  let v0 : ℤ := -324719256084307305431861432692968750000
  let v1 : ℤ := -338882297940862902908312450134218750000
  let v2 : ℤ := -649438512168614610863722865385937500000
  let v3 : ℤ := -502051902749979884006457061122187500000
  let v4 : ℤ := -404240668258882601467690009446093750000
  let v5 : ℤ := -309912923352195401400030360515625000000
  let v6 : ℤ := -974157768252921916295584298078906250000
  let v7 : ℤ := -14163041856555597476451017441250000000
  let v8 : ℤ := -79521412174575296035828576753125000000
  let v9 : ℤ := -177332646665672578574595628429218750000
  let v10 : ℤ := 14806332732111904031831072177343750000
  let v11 : ℤ := 29612665464223808063662144354687500000
  let v12 : ℤ := 7403166366055952015915536088671875000
  let v13 : ℤ := -317316089718251353415945896604296875000
  let v14 : ℤ := 22209499098167856047746608266015625000
  let v15 : ℤ := -1298877024337229221727445730771875000000
  let v16 : ℤ := -295106590620083497368199288338281250000
  ⟨#[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v2,v0,v0,v0,v0,
    -354665293331345157149191256858437500000,v3,v2,v0,v0,v0,
    -159042824349150592071657153506250000000,-256854058840247874610424205182343750000,v4,v3,v2,v0,v0,
    -28326083713111194952902034882500000000,-93684454031130893512279594194375000000,-191495688522228176051046645870468750000,v1,v4,v3,v2,v0,
    0,v7,v8,v9,v0,v1,v4,v3,v2,
    v11,v10,0,-64715079442463392003997504575781250000,-162526313933560674542764556251875000000,v5,v0,v1,v4,v3,
    v10,v14,v12,-6759875490499645460535481352578125000,-72118245808519344019913040664453125000,-169929480299616626558680092340546875000,v13,v5,v0,v1,v4,
    0,v12,v10,0,v7,v8,v9,v0,v13,v5,v0,v1],
   #[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v15,v6,v6,v6,v6,
    -709330586662690314298382513716875000000,-856717196081325041155648317980625000000,-1004103805499959768012914122244375000000,-1151490414918594494870179926508125000000,v15,v6,
    -318085648698301184143314307012500000000,-415896883189398466682081358688593750000,-563283492608033193539347162952343750000,-661094727099130476078114214628437500000,-808481336517765202935380018892187500000,-906292571008862485474147070568281250000,-1053679180427497212331412874832031250000,
    -56652167426222389905804069765000000000,-122010537744242088465181629076875000000,-219821772235339371003948680752968750000,-367208381653974097861214485016718750000,-432566751971993796420592044328593750000,-530377986463091078959359096004687500000,-677764595881725805816624900268437500000,-743122966199745504376002459580312500000,
    0,v7,v8,v9,v0,v1,v4,v3,v2,
    59225330928447616127324288709375000000,44418998196335712095493216532031250000,v11,-35102413978239583940335360221093750000,-132913648469336866479102411897187500000,-280300257887971593336368216160937500000,v16,v5,-374628002794658793404027865091406250000,-472439237285756075942794916767500000000,
    v11,37015831830279760079577680443359375000,v14,8046457241612258571295590824765625000,-57311913076407439988081968487109375000,-155123147567504722526849020163203125000,-302509756986139449384114824426953125000,v16,v5,-324075965208750998876481377956875000000,-389434335526770697435858937268750000000,
    0,v12,v10,0,v7,v8,v9,v0,v13,v5,v0,v1]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score53_ok : passes q53 = true := passes_of_fast _ bounds53 (by decide +kernel)
private def bounds54 : Bounds :=
  let v0 : ℤ := -276871995281063506133814379719215625000
  let v1 : ℤ := -294121994604620220948348720127645312500
  let v2 : ℤ := -394984242239315688676973921553253125000
  let v3 : ℤ := -17249999323556714814534340408429687500
  let v4 : ℤ := -118112246958252182543159541834037500000
  let v5 : ℤ := -553743990562127012267628759438431250000
  let v6 : ℤ := -830615985843190518401443139157646875000
  let v7 : ℤ := 2162109142391262883707285740390625000
  let v8 : ℤ := 1081054571195631441853642870195312500
  let v9 : ℤ := -275790940709867874691960736849020312500
  let v10 : ℤ := -1107487981124254024535257518876862500000
  ⟨#[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v5,v0,v0,v0,v0,
    -236224493916504365086319083668075000000,v2,v5,v0,v0,v0,
    -34499998647113429629068680816859375000,-135362246281808897357693882242467187500,v1,v2,v5,v0,v0,
    0,v3,v4,v0,v1,v2,v5,v0,
    0,0,v3,v4,v0,v0,v1,v2,v5,
    0,0,0,v3,v4,v0,v0,v0,v1,v2,
    0,0,0,0,v3,v4,v0,v0,v0,v0,v1,
    v7,v8,0,0,0,-16168944752361083372680697538234375000,-117031192387056551101305898963842187500,v9,v0,v0,v0,v0],
   #[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v10,v6,v6,v6,v6,
    -472448987833008730172638167336150000000,-631208736155820053763293005221328125000,-789968484478631377353947843106506250000,-948728232801442700944602680991684375000,v10,v6,
    -68999997294226859258137361633718750000,-169862244928922326986762563059326562500,-328621993251733650577417400944504687500,-429484240886429118306042602370112500000,-588243989209240441896697440255290625000,-689106236843935909625322641680898437500,-847865985166747233215977479566076562500,
    0,v3,v4,v0,v1,v2,v5,-570993989885683727082163099846860937500,
    0,0,v3,v4,v0,v0,v1,v2,v5,
    0,0,0,v3,v4,v0,v0,v0,v1,v2,
    0,0,0,0,v3,v4,v0,v0,v0,v0,v1,
    4324218284782525767414571480781250000,3243163713586894325560928610585937500,v7,v8,0,-14006835609969820488973411797843750000,-114869083244665288217598613223451562500,-273628831567476611808253451108629687500,-274709886138672243250107093978825000000,v9,v0,v0]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score54_ok : passes q54 = true := passes_of_fast _ bounds54 (by decide +kernel)
private def bounds55 : Bounds :=
  let v0 : ℤ := -347008769926286953651810646984860875486
  let v1 : ℤ := -694017539852573907303621293969721750972
  let v2 : ℤ := -61263122111799097964756417080948313472
  let v3 : ℤ := -377640330982186502634188855525335032222
  let v4 : ℤ := -97789315629533109569944104889760813472
  let v5 : ℤ := -79526218870666103767350260985354563472
  let v6 : ℤ := -395903427741053508436782699429741282222
  let v7 : ℤ := -1041026309778860860955431940954582626458
  let v8 : ℤ := -30631561055899548982378208540474156736
  let v9 : ℤ := -104024090979132374542472409020135813472
  let v10 : ℤ := -100906703304332742056208256954948313472
  let v11 : ℤ := -399020815415853140923046851494928782222
  let v12 : ℤ := -91894683167698646947134625621422470208
  let v13 : ℤ := -408271892038086051616567064065809188958
  let v14 : ℤ := -48894657814766554784972052444880406736
  let v15 : ℤ := -69233611677410300553558446978323313472
  let v16 : ℤ := -86628851328271337548015427999229563472
  let v17 : ℤ := -381625575764992103928589870474022532222
  let v18 : ℤ := -1388035079705147814607242587939443501944
  let v19 : ℤ := -195578631259066219139888209779521626944
  let v20 : ℤ := -177315534500199213337294365875115376944
  let v21 : ℤ := -146683973444299664354916157334641220208
  let v22 : ℤ := -493692743370586618006726804319502095694
  let v23 : ℤ := -208048181958264749084944818040271626944
  let v24 : ℤ := -204930794283465116598680665975084126944
  let v25 : ℤ := -201813406608665484112416513909896626944
  let v26 : ℤ := -503044906394985515465519260515064595694
  let v27 : ℤ := -138467223354820601107116893956646626944
  let v28 : ℤ := -155862463005681638101573874977552876944
  let v29 : ℤ := -173257702656542675096030855998459126944
  let v30 : ℤ := -190652942307403712090487837019365376944
  let v31 : ℤ := -450859187442402404482148317452345845694
  ⟨#[0,
    0,0,
    0,0,0,
    v1,v0,v0,v0,
    0,v0,v1,v0,v0,
    0,0,v0,v0,v1,v0,
    0,0,0,v0,v0,v0,v1,
    v2,v8,v8,v8,v3,v0,v0,v0,
    v4,v5,v2,v14,v14,v6,v3,v0,v0,
    v9,v10,v4,v5,v2,-52012045489566187271236204510067906736,v11,v6,v3,v0,
    v15,v16,v9,v10,v4,v5,v2,v17,v11,v6,v3,
    -110384042627952491347164651823313472,-34671997860019126522452805815073313472,v15,v16,v9,v10,v4,v5,-347063961947600929897484229310772532222,v17,v11,v6],
   #[0,
    0,0,
    0,0,0,
    v18,v7,v7,v7,
    0,v0,v1,v7,v18,
    0,0,v0,v0,v1,v1,
    0,0,0,v0,v0,v0,v1,
    -122526244223598195929512834161896626944,v12,v12,v12,-438903453093985600598945272606283345694,v13,v13,v13,
    v19,v20,-159052437741332207534700521970709126944,v21,v21,v22,-475429646611719612204132960415095845694,-457166549852852606401539116510689595694,-444798085555820063221754751874621688958,
    v23,v24,v25,-198696018933865851626152361844709126944,v19,v20,v26,-499927518720185882979255108449877095694,-496810131045386250492990956384689595694,v22,
    v27,v28,v29,v30,v23,v24,v25,v31,-468254427093263441476605298473252095694,-485649666744124478471062279494158345694,v26,
    -220768085255904982694329303646626944,-34782381902647079013799970466896626944,-69343995720038253044905611630146626944,-103905609537429427076011252793396626944,v27,v28,v29,v30,-347174345990228882388831393962595845694,-381735959807620056419937035125845845694,-416297573625011230451042676289095845694,v31]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score55_ok : passes q55 = true := passes_of_fast _ bounds55 (by decide +kernel)
end JaegerLP

namespace JaegerLP
open JaegerPairs
private def bounds56 : Bounds :=
  let v0 : ℤ := -224275850487296699823419582324843170284
  let v1 : ℤ := -448551700974593399646839164649686340568
  let v2 : ℤ := -237496436142692692009373543147841028068
  let v3 : ℤ := -88916643651431438936266143299369934318
  let v4 : ℤ := -57678907481111711654087032472682824943
  let v5 : ℤ := -268734172313012419291552653974528137443
  let v6 : ℤ := -672827551461890099470258746974529510852
  let v7 : ℤ := -13220585655395992185953960822997857784
  let v8 : ℤ := -44458321825715719468133071649684967159
  let v9 : ℤ := -109948304384065456853187211998642590568
  let v10 : ℤ := -99432474017748447894726677649006262443
  let v11 : ℤ := -54974152192032728426593605999321295284
  let v12 : ℤ := -279250002679329428250013188324164465568
  let v13 : ℤ := -39661756966187976557861882468993573352
  let v14 : ℤ := -250717021798088684195327503970838885852
  let v15 : ℤ := -133374965477147158404399214949054901477
  let v16 : ℤ := -78044103387263145138768625056508996818
  let v17 : ℤ := -93996203885664300995977918527575793693
  let v18 : ℤ := -263297902180928272392803894853097668693
  let v19 : ℤ := -897103401949186799293678329299372681136
  let v20 : ℤ := -177833287302862877872532286598739868636
  let v21 : ℤ := -357650815964443858227818797273898071761
  let v22 : ℤ := -313192494138728138759685725624213104602
  let v23 : ℤ := -219896608768130913706374423997285181136
  let v24 : ℤ := -209380778401813904747913889647648853011
  let v25 : ℤ := -198864948035496895789453355298012524886
  let v26 : ℤ := -389198307063394885103200400322807056136
  let v27 : ℤ := -156088206774526290277537250113017993636
  let v28 : ℤ := -172040307272927446134746543584084790511
  let v29 : ℤ := -187992407771328601991955837055151587386
  let v30 : ℤ := -203944508269729757849165130526218384261
  let v31 : ℤ := -341342005568191417531572519909606665511
  ⟨#[0,
    0,0,
    0,0,0,
    v1,v0,v0,v0,
    0,v0,v1,v0,v0,
    0,0,v0,v0,v1,v0,
    0,0,0,v0,v0,v0,v1,
    -26441171310791984371907921645995715568,v7,v7,v7,v2,v0,v0,v0,
    v3,v4,v8,v8,v8,v5,v2,v0,v0,
    v9,v10,v3,v4,v11,v11,v12,v5,v2,v0,
    v16,v17,v9,v10,v3,v4,v11,v18,v12,v5,v2,
    -18366017302140550962437221992590568,-39031234702282642844865531139250793693,v16,v17,v9,v10,v3,v4,-224285033495947770098900800935839465568,v18,v12,v5],
   #[0,
    0,0,
    0,0,0,
    v19,v6,v6,v6,
    0,v0,v1,v6,v19,
    0,0,v0,v0,v1,v1,
    0,0,0,v0,v0,v0,v1,
    -52882342621583968743815843291991431136,v13,v13,v13,-263937607453484676381281464793836743636,v14,v14,v14,
    v20,-146595551132543150590353175772052759261,v15,v15,v15,v21,-326413079794124130945639686447210962386,v22,v22,
    v23,v24,v25,-188349117669179886830992820948376196761,v20,-164922456576098185279780817997963885852,v26,-378682476697077876144739865973170728011,-368166646330760867186279331623534399886,v21,
    v27,v28,v29,v30,v23,v24,v25,v31,-357294106066592573388781813380673462386,-373246206564993729245991106851740259261,v26,
    -36732034604281101924874443985181136,-39049600719584783395827968361243384261,-78062469404565285689731062278501587386,-117075338089545787983634156195759790511,v27,v28,v29,v30,-224303399513249910649863238157832056136,-263316268198230412943766332075090259261,-302329136883210915237669425992348462386,v31]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score56_ok : passes q56 = true := passes_of_fast _ bounds56 (by decide +kernel)
private def bounds57 : Bounds :=
  let v0 : ℤ := -2252413340594244711866308918251916963429296875
  let v1 : ℤ := -4504826681188489423732617836503833926858593750
  let v2 : ℤ := -3084830750437439067866454381478571221996484375
  let v3 : ℤ := -1689446934271114858317764088268585115299609375
  let v4 : ℤ := -6757240021782734135598926754755750890287890625
  let v5 : ℤ := 562966406323129853548544829983331848129687500
  let v6 : ℤ := -2069537197795730214621789463254752190125000000
  let v7 : ℤ := -832417409843194356000145463226654258567187500
  let v8 : ℤ := -1970930137432679785092036503260251039364453125
  let v9 : ℤ := 1125932812646259707097089659966663696259375000
  let v10 : ℤ := 365752285597028994489038909994329546608593750
  let v11 : ℤ := 182876142798514497244519454997164773304296875
  let v12 : ℤ := 281483203161564926774272414991665924064843750
  let v13 : ℤ := -1872323077069629355562283543265749888603906250
  let v14 : ℤ := 464359345960079424018791869988830697369140625
  let v15 : ℤ := 380090263524615356304025374986167074825390625
  let v16 : ℤ := -9009653362376978847465235673007667853717187500
  let v17 : ℤ := -1703784912198701220132750553260422643516406250
  let v18 : ℤ := -1407963731109549931543491673276919191234765625
  let v19 : ℤ := -1506570791472600361073244633271420341995312500
  ⟨#[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v1,v0,v0,v0,v0,
    -1664834819686388712000290926453308517134375000,v2,v1,v0,v0,v0,
    0,v7,v0,v2,v1,v0,v0,
    v9,v5,-269451003520064502451600633243322410437500000,v3,v0,v2,v1,v0,
    v10,745842549121644350793064284980496621433984375,v11,-649541267044679858755626008229489485262890625,v6,v3,v0,v2,v1,
    v5,v14,v10,v12,-550934206681629429225873048234988334502343750,v8,v6,v3,v0,v2,
    760180527049230712608050749972334149650781250,661573466686180283078297789977832998890234375,v5,v14,v10,-452327146318578999696120088240487183741796875,v13,v8,v6,v3,v0,
    0,v15,v12,v11,v5,0,v7,v0,v13,v8,v6,v3],
   #[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v16,v4,v4,v4,v4,
    -3329669639372777424000581852906617034268750000,-4749665570123827779866745307931879739130859375,-6169661500874878135732908762957142443992968750,-7589657431625928491599072217982405148855078125,v16,v4,
    0,v7,v0,v2,v1,-5337244091031683779732763299730488185425781250,v4,
    2251865625292519414194179319933327392518750000,1688899218969389560645634489949995544389062500,856481809126195204645489026723341285821875000,-563514121624855151220674428301921419040234375,-1126480527947985004769219258285253267169921875,-1958897937791179360769364721511907525737109375,-3378893868542229716635528176537170230599218750,-3941860274865359570184073006520502078728906250,
    731504571194057988978077819988659093217187500,1111594834718673345282103194974826168042578125,548628428395543491733558364991494319912890625,-283788981447650864266587098235159938654296875,v17,-1323694648674085863828725178274255568691015625,-1886661054997215717377270008257587416820703125,-2719078464840410073377415471484241675387890625,-4139074395591460429243578926509504380250000000,
    v9,1027325752283209277567336699972162545498828125,928718691920158848037583739977661394738281250,830111631557108418507830779983160243977734375,12032199641500424322671781748343513627343750,v18,v19,-1605177851835650790602997593265921492755859375,v17,-2521864344114309214317909551495239373866796875,
    1520361054098461425216101499944668299301562500,1421753993735410995686348539950167148541015625,1323146933372360566156595579955665997780468750,1224539873009310136626842619961164847019921875,v9,307853380730651712911930661731846965908984375,-1112142550020398642954232793293415738953125000,-1210749610383449072483985753287916889713671875,-1309356670746499502013738713282418040474218750,v18,v19,
    0,v15,v12,v11,v5,0,v7,v0,v13,v8,v6,v3]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score57_ok : passes q57 = true := passes_of_fast _ bounds57 (by decide +kernel)
private def bounds58 : Bounds :=
  let v0 : ℤ := -2200972740283434736022799050705911425265625000
  let v1 : ℤ := -823285384018942403496220846000004633785156250
  let v2 : ℤ := -4401945480566869472045598101411822850531250000
  let v3 : ℤ := -3024258124302377139519019896705916059050781250
  let v4 : ℤ := -6602918220850304208068397152117734275796875000
  let v5 : ℤ := 18692295899972499913195686456143708515625000
  let v6 : ℤ := 9346147949986249956597843228071854257812500
  let v7 : ℤ := -2191626592333448486066201207477839571007812500
  let v8 : ℤ := -8803890961133738944091196202823645701062500000
  ⟨#[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v2,v0,v0,v0,v0,
    -1646570768037884806992441692000009267570312500,v3,v2,v0,v0,v0,
    0,v1,v0,v3,v2,v0,v0,
    0,0,v1,v0,v0,v3,v2,v0,
    0,0,0,v1,v0,v0,v0,v3,v2,
    0,0,0,0,v1,v0,v0,v0,v0,v3,
    0,0,0,0,0,v1,v0,v0,v0,v0,v0,
    v5,v6,0,0,0,0,-813939236068956153539623002771932779527343750,v7,v0,v0,v0,v0],
   #[0,
    0,0,
    0,0,0,
    0,0,0,0,
    v8,v4,v4,v4,v4,
    -3293141536075769613984883384000018535140625000,-4670828892340261946511461588705925326621093750,-6048516248604754279038039793411832118101562500,-7426203604869246611564617998117738909582031250,v8,v4,
    0,v1,v0,v3,v2,-5225230864585811875541818947411827484316406250,v4,
    0,0,v1,v0,v0,v3,v2,v2,
    0,0,0,v1,v0,v0,v0,v3,v2,
    0,0,0,0,v1,v0,v0,v0,v0,v3,
    0,0,0,0,0,v1,v0,v0,v0,v0,v0,
    37384591799944999826391372912287417031250000,28038443849958749869793529684215562773437500,v5,v6,0,0,-795246940168983653626427316315789071011718750,-2172934296433475986153005521021695862492187500,-2182280444383462236109603364249767716750000000,v7,v0,v0]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score58_ok : passes q58 = true := passes_of_fast _ bounds58 (by decide +kernel)
private def bounds59 : Bounds :=
  let v0 : ℤ := -1732460022037167408179369944531879793625472072
  let v1 : ℤ := -3464920044074334816358739889063759587250944144
  let v2 : ℤ := -440039656525278186875523120284965260546565822
  let v3 : ℤ := -1733056879790265182689881454435324360673600394
  let v4 : ℤ := -627526516163942170392564422341974585016569144
  let v5 : ℤ := -2046223280119138493375652155702867086133756644
  let v6 : ℤ := -5197380066111502224538109833595639380876416216
  let v7 : ℤ := -596857753097774510511509903444567048128322
  let v8 : ℤ := -313763258081971085196282211170987292508284572
  let v9 : ℤ := -880079313050556373751046240569930521093131644
  let v10 : ℤ := -753802914607249272071805331455952553054850394
  let v11 : ℤ := -2172499678562445595054893064816845054172037894
  let v12 : ℤ := -1790573259293323531534529710333701144384966
  let v13 : ℤ := -1733653737543362957200392964338768927721728716
  let v14 : ℤ := -941289774245913255588846633512961877524853716
  let v15 : ℤ := -1760158626101112747502092481139861042186263288
  let v16 : ℤ := -656778658914856440413531918092353839591569144
  let v17 : ℤ := -768428985982706407082289079331142180342350394
  let v18 : ℤ := -2060849351494595628386135903578056713421256644
  let v19 : ℤ := -6929840088148669632717479778127519174501888288
  let v20 : ℤ := -2673749796283080663768216578044841671150325788
  let v21 : ℤ := -2359986538201109578571934366873854378642041216
  let v22 : ℤ := -1633882227657805645822851572025883074147982038
  let v23 : ℤ := -1507605829214498544143610662911905106109700788
  let v24 : ℤ := -1320118969575834560626569360854895781639697466
  let v25 : ℤ := -3052578991613001968805939305386775575265169538
  let v26 : ℤ := -1313557317829712880827063836184707679183138288
  let v27 : ℤ := -1425207644897562847495820997423496019933919538
  let v28 : ℤ := -1536857971965412814164578158662284360684700788
  let v29 : ℤ := -1648508299033262780833335319901072701435482038
  let v30 : ℤ := -2717628010409452068799667821670410553012825788
  ⟨#[0,
    0,0,
    0,0,0,
    v1,v0,v0,v0,
    0,v0,v1,v0,v0,
    0,0,v0,v0,v1,v0,
    0,0,0,v0,v0,v0,v1,
    -1193715506195549021023019806889134096256644,v7,v7,v7,v3,v0,v0,v0,
    v4,-314360115835068859706793721074431859556412894,v8,v8,v8,v5,v3,v0,v0,
    v9,v10,v4,v2,v2,v2,v11,v5,v3,v0,
    v16,v17,v9,v10,v4,v2,v2,v18,v11,v5,v3,
    -91300275002292248373704290732332504069144,-328434979594929366330952811191543086047819144,v16,v17,v9,v10,v4,v2,-1732505672174668554303556796677245959877506644,v18,v11,v5],
   #[0,
    0,0,
    0,0,0,
    v19,v6,v6,v6,
    0,v0,v1,v6,v19,
    0,0,v0,v0,v1,v1,
    0,0,0,v0,v0,v0,v1,
    -2387431012391098042046039613778268192513288,v12,v12,v12,-1734250595296460731710904474242213494769857038,v13,v13,v13,
    -1255053032327884340785128844683949170033138288,-941886631999011030099358143416406444572982038,v14,v14,v14,v20,-2360583395954207353082445876777298945690169538,v21,v21,
    v15,v22,v23,-1381329430771191442464369753797927138071419538,v24,v24,v25,-2926302593169694867126698396272797607226888288,-2800026194726387765447457487158819639188607038,v20,
    v26,v27,v28,v29,v15,v22,v23,v30,-2829278337477302035468424982909198893763607038,-2940928664545152002137182144147987234514388288,v25,
    -182600550004584496747408581464665008138288,-328526279869931658579326515482275418551888288,-656869959189858732661905622383086172095638288,-985213638509785806744484729283896925639388288,v26,v27,v28,v29,v15,-2060940651769597920634509607868789045925325788,-2389284331089524994717088714769599799469075788,v30]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score59_ok : passes q59 = true := passes_of_fast _ bounds59 (by decide +kernel)
private def bounds60 : Bounds :=
  let v0 : ℤ := -1694020546005304142797145831354131454953125000
  let v1 : ℤ := -3388041092010608285594291662708262909906250000
  let v2 : ℤ := -431446811757383573816383107557176012148437500
  let v3 : ℤ := -602335620831654910317518414615113144945312500
  let v4 : ℤ := -301167810415827455158759207307556572472656250
  let v5 : ℤ := -1995188356421131597955905038661688027425781250
  let v6 : ℤ := -5082061638015912428391437494062394364859375000
  let v7 : ℤ := -903503431247482365476277621922669717417968750
  let v8 : ℤ := -862893623514767147632766215114352024296875000
  let v9 : ℤ := -732614622173211028975142314864732584621093750
  let v10 : ℤ := -2125467357762687716613528938911307467101562500
  let v11 : ℤ := -2296356166836959053114664245969244599898437500
  let v12 : ℤ := -1725787247029534295265532430228704048593750000
  let v13 : ℤ := -647359464701478769252441860454657073179687500
  let v14 : ℤ := -755126544108122958442604037784504548738281250
  let v15 : ℤ := -2017700278356043527423366761581459991542968750
  let v16 : ℤ := -6776082184021216571188583325416525819812500000
  let v17 : ℤ := -2597523977252786508273423453276801172371093750
  let v18 : ℤ := -1595508245687978176607908529979084608917968750
  let v19 : ℤ := -1465229244346422057950284629729465169242187500
  let v20 : ℤ := -1294340435272150721449149322671528036445312500
  let v21 : ℤ := -2988360981277454864246295154025659491398437500
  let v22 : ℤ := -1294718929402957538504883720909314146359375000
  let v23 : ℤ := -1402486008809601727695045898239161621917968750
  let v24 : ℤ := -1510253088216245916885208075569009097476562500
  let v25 : ℤ := -1618020167622890106075370252898856573035156250
  let v26 : ℤ := -2665059743057522296675808622036117064722656250
  ⟨#[0,
    0,0,
    0,0,0,
    v1,v0,v0,v0,
    0,v0,v1,v0,v0,
    0,0,v0,v0,v1,v0,
    0,0,0,v0,v0,v0,v1,
    0,0,0,0,v0,v0,v0,v0,
    v3,v4,v4,v4,v4,v5,v0,v0,v0,
    v8,v9,v3,v2,v2,v2,v10,v5,v0,v0,
    v13,v14,v8,v9,v3,v2,v2,v15,v10,v5,v0,
    -116251335281980128785843874918806437500000,-323737858018380374690613852164787939808593750,v13,v14,v8,v9,v3,v2,-1694078671672945132861538753291590858171875000,v15,v10,v5],
   #[0,
    0,0,
    0,0,0,
    v16,v6,v6,v6,
    0,v0,v1,v6,v16,
    0,0,v0,v0,v1,v1,
    0,0,0,v0,v0,v0,v1,
    0,0,0,0,v0,v0,v0,v0,
    -1204671241663309820635036829230226289890625000,v7,v7,v7,v7,v17,v11,v11,v11,
    v12,v18,v19,-1334950243004865939292660729479845729566406250,v20,v20,v21,-2858081979935898745588671253776040051722656250,-2727802978594342626931047353526420612046875000,v17,
    v22,v23,v24,v25,v12,v18,v19,v26,-2772826822464166485865970799365964540281250000,-2880593901870810675056132976695812015839843750,v21,
    -232502670563960257571687749837612875000000,-323854109353662354819399696039706746246093750,-647475716036760749381227704329575879617187500,-971097322719859143943055712619445012988281250,v22,v23,v24,v25,v12,-2017816529691325507552152605456378797980468750,-2341438136374423902113980613746247931351562500,v26]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem score60_ok : passes q60 = true := passes_of_fast _ bounds60 (by decide +kernel)
end JaegerLP

namespace JaegerLP
open JaegerMatrix JaegerCounting JaegerPairs
def leaf0 : Leaf := ⟨[(35051780758914837073830, .zero false 1 1), (11419208493759696463530, .zero false 1 2), (11727435427573889026500, .zero false 2 1), (7424088236736093056202, .zero false 2 2), (1985666381763073694040, .zero false 2 3), (-2058094161649043280, .marg false true 3), (1957094483441677246884, .zero false 3 2), (199809278577093851400, .zero false 3 3), (-1543570621236782460, .marg false true 4), (-1029047080824521640, .marg false true 5), (-514523540412260820, .marg false true 6), (514523540412260820, .marg false true 8), (1029047080824521640, .marg false true 9), (1543570621236782460, .marg false true 10), (-5593497762662355000, .marg false false 11), (-3535403601013311720, .marg false true 11), (5593497762662355000, .zero false 11 11), (214682646642776415593490, .marg true false 0), (212180215883165408074350, .marg true true 0), (1350748197863812542998280, .zero true 0 2), (16053577453517956371990, .marg true false 1), (16232322507775885480500, .marg true true 1), (28779149697631297887980, .zero true 1 2), (1348388763147607878765948, .zero true 2 0), (28291663186018763955680, .zero true 2 1), (3535403601013311720, .moment false 0 0), (514523540412260820, .moment false 0 1), (-5593497762662355000, .moment false 1 1), (5593497762662355000, .moment false 1 2), (-5593497762662355000, .moment false 1 3), (5593497762662355000, .moment false 1 4), (-5593497762662355000, .moment false 1 5), (5593497762662355000, .moment false 1 6), (-5593497762662355000, .moment false 1 7), (5593497762662355000, .moment false 1 8), (130890096807573838602, .moment false 1 9), (5593497762662355000, .moment false 2 1), (-5593497762662355000, .moment false 2 2), (5593497762662355000, .moment false 2 3), (-5593497762662355000, .moment false 2 4), (5593497762662355000, .moment false 2 5), (-5593497762662355000, .moment false 2 6), (5593497762662355000, .moment false 2 7), (-5593497762662355000, .moment false 2 8), (-5593497762662355000, .moment false 3 1), (5593497762662355000, .moment false 3 2), (-5593497762662355000, .moment false 3 3), (5593497762662355000, .moment false 3 4), (-5593497762662355000, .moment false 3 5), (5593497762662355000, .moment false 3 6), (-4356603818110698000, .moment false 3 7), (5800100967458799300, .moment false 3 8), (5593497762662355000, .moment false 4 1), (-5593497762662355000, .moment false 4 2), (5593497762662355000, .moment false 4 3), (-5593497762662355000, .moment false 4 4), (5593497762662355000, .moment false 4 5), (-5593497762662355000, .moment false 4 6), (1922214059680446000, .moment false 4 7), (-5593497762662355000, .moment false 5 1), (5593497762662355000, .moment false 5 2), (-5593497762662355000, .moment false 5 3), (5593497762662355000, .moment false 5 4), (-5593497762662355000, .moment false 5 5), (5593497762662355000, .moment false 5 6), (5593497762662355000, .moment false 6 1), (-5593497762662355000, .moment false 6 2), (5593497762662355000, .moment false 6 3), (-5593497762662355000, .moment false 6 4), (5593497762662355000, .moment false 6 5), (-5593497762662355000, .moment false 7 1), (5593497762662355000, .moment false 7 2), (-4356603818110698000, .moment false 7 3), (1922214059680446000, .moment false 7 4), (5593497762662355000, .moment false 8 1), (-5593497762662355000, .moment false 8 2), (5800100967458799300, .moment false 8 3), (127640186730156945720, .moment false 9 1), (75641448626814900, .moment true 1 6), (88956831888124200, .moment true 1 7), (-1933366989152933100, .moment true 1 8), (-98877815772236244750, .moment true 1 9), (-151282897253629800, .moment true 2 6), (-177913663776248400, .moment true 2 7), (3866733978305866200, .moment true 2 8), (55771012211308619400, .moment true 2 9), (226924345880444700, .moment true 3 6), (266870495664372600, .moment true 3 7), (-78796261346124000, .moment true 4 6), (1118699552532471000, .moment true 5 5), (75641448626814900, .moment true 6 1), (-151282897253629800, .moment true 6 2), (226924345880444700, .moment true 6 3), (-78796261346124000, .moment true 6 4), (88956831888124200, .moment true 7 1), (-177913663776248400, .moment true 7 2), (266870495664372600, .moment true 7 3), (-1933366989152933100, .moment true 8 1), (3866733978305866200, .moment true 8 2), (-95627905694819351868, .moment true 9 1), (55771012211308619400, .moment true 9 2)], [(.direct, q0), (.inverse, q1), (.trans, q2), (.invTrans, q3)], [⟨.invTrans, 8, true, 0, 10026440751975107295200⟩, ⟨.invTrans, 9, true, 0, 23747856352432433320080⟩, ⟨.invTrans, 10, true, 0, 39758789704640125740960⟩, ⟨.invTrans, 11, true, 0, 57893286699180308579840⟩, ⟨.trans, 8, true, 0, 11326404782941864448000⟩, ⟨.trans, 9, true, 0, 25567805995785893334000⟩, ⟨.trans, 10, true, 0, 42098724960380288616000⟩, ⟨.trans, 11, true, 0, 60753207567307174316000⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem leaf0_checked : leaf0.checked = true := by decide +kernel
end JaegerLP

namespace JaegerLP
open JaegerMatrix JaegerCounting JaegerPairs
def leaf1 : Leaf := ⟨[(676703496259171701473354268973701440, .zero false 1 1), (192373402168104392110964998885353550, .zero false 1 2), (255229990072990473356401358201378290, .zero false 2 1), (134507731948613168207289754093727936, .zero false 2 2), (37069030562111997210295564580808816, .zero false 2 3), (-39468854351234999444917806487040, .marg false true 3), (10151464463397605669934662488375350, .zero false 3 1), (34028153467227666963762844548262416, .zero false 3 2), (3493103480736568343896978897228800, .zero false 3 3), (-29601640763426249583688354865280, .marg false true 4), (-19734427175617499722458903243520, .marg false true 5), (-9867213587808749861229451621760, .marg false true 6), (9867213587808749861229451621760, .marg false true 8), (19734427175617499722458903243520, .marg false true 9), (29601640763426249583688354865280, .marg false true 10), (-107237991884319889395453443520000, .marg false false 11), (-67769137533084889950535637032960, .marg false true 11), (107237991884319889395453443520000, .zero false 11 11), (4076761835593661476007045970818146460, .marg true false 0), (4257860015889309162065014755259631460, .marg true true 0), (25898081896125758865086496420554687092, .zero true 0 2), (268243066062934875666379026183954110, .marg true false 1), (324141486541507850684214507415172610, .marg true true 1), (584161846689823071292956352666770740, .zero true 1 2), (25985183100716000417732975280881985292, .zero true 2 0), (555385885012075383159343263113489740, .zero true 2 1), (67769137533084889950535637032960, .moment false 0 0), (9867213587808749861229451621760, .moment false 0 1), (-107237991884319889395453443520000, .moment false 1 1), (107237991884319889395453443520000, .moment false 1 2), (-107237991884319889395453443520000, .moment false 1 3), (107237991884319889395453443520000, .moment false 1 4), (-107237991884319889395453443520000, .moment false 1 5), (107237991884319889395453443520000, .moment false 1 6), (-107237991884319889395453443520000, .moment false 1 7), (107237991884319889395453443520000, .moment false 1 8), (2527627484681556894139830866177998, .moment false 1 9), (107237991884319889395453443520000, .moment false 2 1), (-107237991884319889395453443520000, .moment false 2 2), (107237991884319889395453443520000, .moment false 2 3), (-107237991884319889395453443520000, .moment false 2 4), (107237991884319889395453443520000, .moment false 2 5), (-107237991884319889395453443520000, .moment false 2 6), (107237991884319889395453443520000, .moment false 2 7), (-107237991884319889395453443520000, .moment false 2 8), (-107237991884319889395453443520000, .moment false 3 1), (107237991884319889395453443520000, .moment false 3 2), (-107237991884319889395453443520000, .moment false 3 3), (107237991884319889395453443520000, .moment false 3 4), (-107237991884319889395453443520000, .moment false 3 5), (107237991884319889395453443520000, .moment false 3 6), (-88703970031314507759211140672000, .moment false 3 7), (142639267012868127485523548736000, .moment false 3 8), (107237991884319889395453443520000, .moment false 4 1), (-107237991884319889395453443520000, .moment false 4 2), (107237991884319889395453443520000, .moment false 4 3), (-107237991884319889395453443520000, .moment false 4 4), (107237991884319889395453443520000, .moment false 4 5), (-107237991884319889395453443520000, .moment false 4 6), (51695178836635025364898396416000, .moment false 4 7), (-107237991884319889395453443520000, .moment false 5 1), (107237991884319889395453443520000, .moment false 5 2), (-107237991884319889395453443520000, .moment false 5 3), (107237991884319889395453443520000, .moment false 5 4), (-107237991884319889395453443520000, .moment false 5 5), (107237991884319889395453443520000, .moment false 5 6), (107237991884319889395453443520000, .moment false 6 1), (-107237991884319889395453443520000, .moment false 6 2), (107237991884319889395453443520000, .moment false 6 3), (-106796372733198112412972876352000, .moment false 6 4), (105029896128711004483050607680000, .moment false 6 5), (-107237991884319889395453443520000, .moment false 7 1), (107237991884319889395453443520000, .moment false 7 2), (-85389213266829453899586291840000, .moment false 7 3), (41825382778724068780110809472000, .moment false 7 4), (107237991884319889395453443520000, .moment false 8 1), (-107237991884319889395453443520000, .moment false 8 2), (123320370334372238466756891475200, .moment false 8 3), (2670982397536620831597702996442098, .moment false 9 1), (1133022456198009767312210323200, .moment true 1 6), (2993232115359149376748103577600, .moment true 1 7), (-41106790111457412822252297158400, .moment true 1 8), (-1996664247132872590833090217564302, .moment true 1 9), (-2266044912396019534624420646400, .moment true 2 6), (-5986464230718298753496207155200, .moment true 2 7), (82213580222914825644504594316800, .moment true 2 8), (1174061578618282169901108118636800, .moment true 2 9), (3399067368594029301936630969600, .moment true 3 6), (8979696346077448130244310732800, .moment true 3 7), (-267453493750971744517641984000, .moment true 4 6), (20122740923498646931648987200000, .moment true 5 5), (137904813640680179655026976000, .moment true 6 1), (-275809627281360359310053952000, .moment true 6 2), (413714440922040538965080928000, .moment true 6 3), (2972829035189877121020247296000, .moment true 6 4), (6756010202091710121853977504000, .moment true 7 1), (-13512020404183420243707955008000, .moment true 7 2), (20268030606275130365561932512000, .moment true 7 3), (-47546422337622709161841182912000, .moment true 8 1), (95092844675245418323682365824000, .moment true 8 2), (-1457770264065483570719289710986802, .moment true 9 1), (997901876278374929876712287520000, .moment true 9 2)], [(.direct, q4), (.inverse, q5), (.trans, q6), (.invTrans, q7)], [⟨.invTrans, 8, false, 1, -158025811087886476582533256865280000⟩, ⟨.invTrans, 9, true, 0, 262487881059269114390918143643809120⟩, ⟨.invTrans, 10, true, 0, 500790739320281973991940446863457440⟩, ⟨.invTrans, 11, true, 0, 772891978106039899809871728938785760⟩, ⟨.trans, 8, true, 0, 186710491829991125968572476309304800⟩, ⟨.trans, 9, true, 0, 457518772409822070813624975496041120⟩, ⟨.trans, 10, true, 0, 773179348159795285858997211851929440⟩, ⟨.trans, 11, true, 0, 1129383822443891916836362328429641760⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem leaf1_checked : leaf1.checked = true := by decide +kernel
end JaegerLP

namespace JaegerLP
open JaegerMatrix JaegerCounting JaegerPairs
def leaf2 : Leaf := ⟨[(196131980264577231510571787783668490, .zero false 1 1), (73403269774954867282235698689232850, .zero false 1 2), (2696936676517048127209476434562210, .zero false 1 3), (57098788042291791501782288206442040, .zero false 2 1), (38994845381680977308755704150866606, .zero false 2 2), (9905529473084528564300501019819572, .zero false 2 3), (-11435409297738256810155185441840, .marg false false 3), (10760739128469572523818857719918400, .zero false 3 2), (1012361583189971504367009549849600, .zero false 3 3), (-8576556973303692607616389081380, .marg false false 4), (-5717704648869128405077592720920, .marg false false 5), (-2858852324434564202538796360460, .marg false false 6), (2858852324434564202538796360460, .marg false false 8), (5717704648869128405077592720920, .marg false false 9), (8576556973303692607616389081380, .marg false false 10), (-19644008715733042727430538398160, .marg false false 11), (-31079418013471299537585723840000, .marg false true 11), (31079418013471299537585723840000, .zero false 11 11), (1192243443762227104648201717602232700, .marg true false 0), (1177321254234829259072307184676486820, .marg true true 0), (7502455499442170423071438803125516374, .zero true 0 2), (91209072595669192310864775103015100, .marg true false 1), (78041075725616862065953274472134370, .marg true true 1), (159223841599453514128482081409286540, .zero true 1 2), (7502421760855202480906829538156181110, .zero true 2 0), (169025899528476583381344010990161440, .zero true 2 1), (19644008715733042727430538398160, .moment false 0 0), (2858852324434564202538796360460, .moment false 1 0), (-31079418013471299537585723840000, .moment false 1 1), (31079418013471299537585723840000, .moment false 1 2), (-31079418013471299537585723840000, .moment false 1 3), (31079418013471299537585723840000, .moment false 1 4), (-31079418013471299537585723840000, .moment false 1 5), (31079418013471299537585723840000, .moment false 1 6), (-31079418013471299537585723840000, .moment false 1 7), (31079418013471299537585723840000, .moment false 1 8), (727944265672869459868147368987700, .moment false 1 9), (31079418013471299537585723840000, .moment false 2 1), (-31079418013471299537585723840000, .moment false 2 2), (31079418013471299537585723840000, .moment false 2 3), (-31079418013471299537585723840000, .moment false 2 4), (31079418013471299537585723840000, .moment false 2 5), (-31079418013471299537585723840000, .moment false 2 6), (31079418013471299537585723840000, .moment false 2 7), (-31079418013471299537585723840000, .moment false 2 8), (-31079418013471299537585723840000, .moment false 3 1), (31079418013471299537585723840000, .moment false 3 2), (-31079418013471299537585723840000, .moment false 3 3), (31079418013471299537585723840000, .moment false 3 4), (-31079418013471299537585723840000, .moment false 3 5), (31079418013471299537585723840000, .moment false 3 6), (-24747265463754750346877489280000, .moment false 3 7), (35740368425888559973394294918400, .moment false 3 8), (31079418013471299537585723840000, .moment false 4 1), (-31079418013471299537585723840000, .moment false 4 2), (31079418013471299537585723840000, .moment false 4 3), (-31079418013471299537585723840000, .moment false 4 4), (31079418013471299537585723840000, .moment false 4 5), (-30951429173328956861201016384000, .moment false 4 6), (12121716679995748393191383424000, .moment false 4 7), (-31079418013471299537585723840000, .moment false 5 1), (31079418013471299537585723840000, .moment false 5 2), (-31079418013471299537585723840000, .moment false 5 3), (31079418013471299537585723840000, .moment false 5 4), (-31079418013471299537585723840000, .moment false 5 5), (30439473812759586155662186560000, .moment false 5 6), (31079418013471299537585723840000, .moment false 6 1), (-31079418013471299537585723840000, .moment false 6 2), (31079418013471299537585723840000, .moment false 6 3), (-31079418013471299537585723840000, .moment false 6 4), (31079418013471299537585723840000, .moment false 6 5), (-31079418013471299537585723840000, .moment false 7 1), (31079418013471299537585723840000, .moment false 7 2), (-25707939095237363867552053824000, .moment false 7 3), (14982153657614850693221206272000, .moment false 7 4), (31079418013471299537585723840000, .moment false 8 1), (-31079418013471299537585723840000, .moment false 8 2), (41339317593807734075438939712000, .moment false 8 3), (727102498174954562849828398842066, .moment false 9 1), (39967191420667101675477792000, .moment true 1 6), (1958008178674098755942014368000, .moment true 1 7), (-13779772531269244691812979904000, .moment true 1 8), (-427934447284370480490543361119534, .moment true 1 9), (-79934382841334203350955584000, .moment true 2 6), (-3916016357348197511884028736000, .moment true 2 7), (27559545062538489383625959808000, .moment true 2 8), (289209159965795345212310871840000, .moment true 2 9), (119901574262001305026433376000, .moment true 3 6), (5874024536022296267826043104000, .moment true 3 7), (861577083305682403219967232000, .moment true 4 6), (5831917082267231878363022400000, .moment true 5 5), (328369432475141211936436934400, .moment true 6 1), (-656738864950282423872873868800, .moment true 6 2), (985108297425423635809310803200, .moment true 6 3), (-77512631348192855460726528000, .moment true 6 4), (867490247532286111799058739200, .moment true 7 1), (-1734980495064572223598117478400, .moment true 7 2), (2602470742596858335397176217600, .moment true 7 3), (-11913456141962853324464764972800, .moment true 8 1), (23826912283925706648929529945600, .moment true 8 2), (-570978611281492326581403679203320, .moment true 9 1), (327701691641569218286991994472200, .moment true 9 2)], [(.direct, q8), (.inverse, q9), (.trans, q10), (.invTrans, q11)], [⟨.invTrans, 9, true, 0, 135801893228011672871470539787367200⟩, ⟨.invTrans, 10, true, 0, 226341396857509665869678147059334400⟩, ⟨.invTrans, 11, true, 0, 328024799570673062804856852488669600⟩, ⟨.trans, 8, false, 1, -45798603213460571542196322485760000⟩, ⟨.trans, 9, true, 0, 79124113412063168660816202617339040⟩, ⟨.trans, 10, true, 0, 149059988886621033528177527838384480⟩, ⟨.trans, 11, true, 0, 228791217463650706098089497061989920⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem leaf2_checked : leaf2.checked = true := by decide +kernel
end JaegerLP

namespace JaegerLP
open JaegerMatrix JaegerCounting JaegerPairs
def leaf3 : Leaf := ⟨[(244083397306515118371383220165955078125, .marg false false 1), (3797432534131957545999125719641628906250, .zero false 1 1), (1326139930877975085994378441509906250000, .zero false 1 2), (1195327353136202320754774363211214843750, .zero false 2 1), (839162679313266527456712632166556250000, .zero false 2 2), (215083400681057217011805503308284375000, .zero false 2 3), (-219535678082224236840558585406250000, .marg false false 3), (234005623921948421904268044697851562500, .zero false 3 2), (23835114241703808141074932228710937500, .zero false 3 3), (-164651758561668177630418939054687500, .marg false false 4), (-109767839041112118420279292703125000, .marg false false 5), (-54883919520556059210139646351562500, .marg false false 6), (54883919520556059210139646351562500, .marg false false 8), (109767839041112118420279292703125000, .marg false false 9), (164651758561668177630418939054687500, .marg false false 10), (-378379746880733258255714297406250000, .marg false false 11), (-597915424962957495096272882812500000, .marg false true 11), (597915424962957495096272882812500000, .zero false 11 11), (19884665129181695708104697296363916015625, .marg true false 0), (18574604521753633515502980266844583156835, .marg true true 0), (142145858068211760490251699939048945388366, .zero true 0 2), (1745893730584548277514204747596142578125, .marg true false 1), (1389101325703119813440136682267269203825, .marg true true 1), (2757784817592733105188153428498927419616, .zero true 1 2), (141608291647422782323048008102593001953125, .zero true 2 0), (2946784792387976594492781993258174263930, .zero true 2 1), (4603094553496560697040592133904744, .marg true true 3), (2876934095935350435650370083690465, .marg true true 4), (1643962340534485963228782904965980, .marg true true 5), (821981170267242981614391452482990, .marg true true 6), (328792468106897192645756580993196, .marg true true 7), (82198117026724298161439145248299, .marg true true 8), (378379746880733258255714297406250000, .moment false 0 0), (54883919520556059210139646351562500, .moment false 1 0), (-597915424962957495096272882812500000, .moment false 1 1), (597915424962957495096272882812500000, .moment false 1 2), (-597915424962957495096272882812500000, .moment false 1 3), (597915424962957495096272882812500000, .moment false 1 4), (-597915424962957495096272882812500000, .moment false 1 5), (597915424962957495096272882812500000, .moment false 1 6), (-597915424962957495096272882812500000, .moment false 1 7), (597915424962957495096272882812500000, .moment false 1 8), (10184539805006242211788808706591796875, .moment false 1 9), (597915424962957495096272882812500000, .moment false 2 1), (-597915424962957495096272882812500000, .moment false 2 2), (597915424962957495096272882812500000, .moment false 2 3), (-597915424962957495096272882812500000, .moment false 2 4), (597915424962957495096272882812500000, .moment false 2 5), (-597915424962957495096272882812500000, .moment false 2 6), (597915424962957495096272882812500000, .moment false 2 7), (-597915424962957495096272882812500000, .moment false 2 8), (-597915424962957495096272882812500000, .moment false 3 1), (597915424962957495096272882812500000, .moment false 3 2), (-597915424962957495096272882812500000, .moment false 3 3), (597915424962957495096272882812500000, .moment false 3 4), (-597915424962957495096272882812500000, .moment false 3 5), (597915424962957495096272882812500000, .moment false 3 6), (-432110957738020630352357668945312500, .moment false 3 7), (411262898264350669585701568652343750, .moment false 3 8), (597915424962957495096272882812500000, .moment false 4 1), (-597915424962957495096272882812500000, .moment false 4 2), (597915424962957495096272882812500000, .moment false 4 3), (-597915424962957495096272882812500000, .moment false 4 4), (597915424962957495096272882812500000, .moment false 4 5), (-597915424962957495096272882812500000, .moment false 4 6), (106800199634656830629821725000000000, .moment false 4 7), (-597915424962957495096272882812500000, .moment false 5 1), (597915424962957495096272882812500000, .moment false 5 2), (-597915424962957495096272882812500000, .moment false 5 3), (598566064324691199296958053906250000, .moment false 5 4), (-601168621771626016099698738281250000, .moment false 5 5), (607675015388963058106550449218750000, .moment false 5 6), (597915424962957495096272882812500000, .moment false 6 1), (-597915424962957495096272882812500000, .moment false 6 2), (597915424962957495096272882812500000, .moment false 6 3), (-601819261133359720300383909375000000, .moment false 6 4), (617434605814968621116828015625000000, .moment false 6 5), (-597915424962957495096272882812500000, .moment false 7 1), (597915424962957495096272882812500000, .moment false 7 2), (-443473084461787461845092054687500000, .moment false 7 3), (146208155295640240086705815625000000, .moment false 7 4), (597915424962957495096272882812500000, .moment false 8 1), (-597915424962957495096272882812500000, .moment false 8 2), (481003751717875587019858101562500000, .moment false 8 3), (9106229059489047318888991041464453125, .moment false 9 1), (-82198117026724298161439145248299, .moment true 0 3), (12207860019247726178954142187500000, .moment true 1 6), (-8233849884149066627088581250000000, .moment true 1 7), (-160334583905958529006619367187500000, .moment true 1 8), (-8547050178824767184834219847918359375, .moment true 1 9), (-24415720038495452357908284375000000, .moment true 2 6), (16467699768298133254177162500000000, .moment true 2 7), (320669167811917058013238734375000000, .moment true 2 8), (4232201818608155007380762682480468750, .moment true 2 9), (36623580057743178536862426562500000, .moment true 3 6), (-24701549652447199881265743750000000, .moment true 3 7), (-23239503672385689487950834375000000, .moment true 4 6), (131294593503798174631587656250000000, .moment true 5 5), (15859937806020532027305543164062500, .moment true 6 1), (-31719875612041064054611086328125000, .moment true 6 2), (47579813418061596081916629492187500, .moment true 6 3), (-35368730353699506554569955859375000, .moment true 6 4), (-22424236614505380063185948144531250, .moment true 7 1), (44848473229010760126371896289062500, .moment true 7 2), (-67272709843516140189557844433593750, .moment true 7 3), (-137087632754783556528567189550781250, .moment true 8 1), (274175265509567113057134379101562500, .moment true 8 2), (-11799133017411372609081881128066406250, .moment true 9 1), (5288668462019689058982451324511718750, .moment true 9 2)], [(.direct, q12), (.inverse, q13), (.trans, q14), (.invTrans, q15)], [⟨.invTrans, 8, true, 0, 2182325279239893434504579046691406250000⟩, ⟨.invTrans, 9, true, 0, 4023967274123061354569907769414453125000⟩, ⟨.invTrans, 10, true, 0, 6099841829883287387538613633211718750000⟩, ⟨.invTrans, 11, true, 0, 8403389309875568155812719847452343750000⟩, ⟨.trans, 9, false, 1, -839072048629429956526829548471875000000⟩, ⟨.trans, 10, true, 0, 4428444269163935696138864753018587680720⟩, ⟨.trans, 11, true, 0, 6201864444512083553229412916051150180720⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem leaf3_checked : leaf3.checked = true := by decide +kernel
end JaegerLP

namespace JaegerLP
open JaegerMatrix JaegerCounting JaegerPairs
def leaf4 : Leaf := ⟨[(368889757460460520086754369857737226562500, .marg false true 1), (344331812384271350540080845245206807187500000, .zero false 1 1), (118821616718524699595382142808545893535156250, .zero false 1 2), (5741767701473240345292453273627581250000000, .zero false 1 3), (112309958101460334326656367853660794316406250, .zero false 2 1), (62002980157906161639382353233196534835937500, .zero false 2 2), (16097242621178229333680140392447443519531250, .zero false 2 3), (-10641215517175637259575144876944296875000, .marg false false 3), (-7749422795104897197546590261094453125000, .marg false true 3), (1928489023332318594785179456549013671875000, .zero false 3 1), (16347907688847653843328515236900877636718750, .zero false 3 2), (1687662860228375506055809661673256640625000, .zero false 3 3), (-7980911637881727944681358657708222656250, .marg false false 4), (-5812067096328672898159942695820839843750, .marg false true 4), (-5320607758587818629787572438472148437500, .marg false false 5), (-3874711397552448598773295130547226562500, .marg false true 5), (-2660303879293909314893786219236074218750, .marg false false 6), (-1937355698776224299386647565273613281250, .marg false true 6), (2660303879293909314893786219236074218750, .marg false false 8), (1937355698776224299386647565273613281250, .marg false true 8), (5320607758587818629787572438472148437500, .marg false false 9), (3874711397552448598773295130547226562500, .marg false true 9), (7980911637881727944681358657708222656250, .marg false false 10), (5812067096328672898159942695820839843750, .marg false true 10), (-39347567931135549481652862954618203125000, .marg false false 11), (-42239360653206289543681417570468046875000, .marg false true 11), (49988783448311186741228007831562500000000, .zero false 11 11), (1855785921883682946333514000605690395235521945, .marg true false 0), (1861620208344709982438644306498140250945681655, .marg true true 0), (12052591153330493910945855269075542182330639356, .zero true 0 2), (126946895499193056191413218865587392874617735, .marg true false 1), (123409616186393688396680434451355490365930065, .marg true true 1), (268844443498952785122961227918919960557102076, .zero true 1 2), (12052263602027018024819741207446185594754301864, .zero true 2 0), (271301538466754993692208323005346064157139744, .zero true 2 1), (42916020982595779293596648294804561172, .marg true false 3), (108469032746061047365947726168998483388, .marg true true 3), (32187015736946834470197486221103420879, .marg true false 4), (81351774559545785524460794626748862541, .marg true true 4), (22990725526390596050141061586502443485, .marg true false 5), (58108410399675561088900567590534901815, .marg true true 5), (15327150350927064033427374391001628990, .marg true false 6), (38738940266450374059267045060356601210, .marg true true 6), (9196290210556238420056424634600977394, .marg true false 7), (23243364159870224435560227036213960726, .marg true true 7), (4598145105278119210028212317300488697, .marg true false 8), (11621682079935112217780113518106980363, .marg true true 8), (1532715035092706403342737439100162899, .marg true false 9), (3873894026645037405926704506035660121, .marg true true 9), (31598145136030652284106272693523750000000, .moment false 0 0), (1937355698776224299386647565273613281250, .moment false 0 1), (2660303879293909314893786219236074218750, .moment false 1 0), (-49988783448311186741228007831562500000000, .moment false 1 1), (49988783448311186741228007831562500000000, .moment false 1 2), (-49988783448311186741228007831562500000000, .moment false 1 3), (49988783448311186741228007831562500000000, .moment false 1 4), (-49988783448311186741228007831562500000000, .moment false 1 5), (49988783448311186741228007831562500000000, .moment false 1 6), (-49988783448311186741228007831562500000000, .moment false 1 7), (49988783448311186741228007831562500000000, .moment false 1 8), (1122119923307230491669126891521030078125000, .moment false 1 9), (49988783448311186741228007831562500000000, .moment false 2 1), (-49988783448311186741228007831562500000000, .moment false 2 2), (49988783448311186741228007831562500000000, .moment false 2 3), (-49988783448311186741228007831562500000000, .moment false 2 4), (49988783448311186741228007831562500000000, .moment false 2 5), (-49988783448311186741228007831562500000000, .moment false 2 6), (49988783448311186741228007831562500000000, .moment false 2 7), (-49988783448311186741228007831562500000000, .moment false 2 8), (-49988783448311186741228007831562500000000, .moment false 3 1), (49988783448311186741228007831562500000000, .moment false 3 2), (-49988783448311186741228007831562500000000, .moment false 3 3), (49988783448311186741228007831562500000000, .moment false 3 4), (-49988783448311186741228007831562500000000, .moment false 3 5), (49988783448311186741228007831562500000000, .moment false 3 6), (-39476148457719405808667469701250000000000, .moment false 3 7), (55354405321831960275223515816206250000000, .moment false 3 8), (49988783448311186741228007831562500000000, .moment false 4 1), (-49988783448311186741228007831562500000000, .moment false 4 2), (49988783448311186741228007831562500000000, .moment false 4 3), (-49988783448311186741228007831562500000000, .moment false 4 4), (49988783448311186741228007831562500000000, .moment false 4 5), (-49860567661457109082311976525207031250000, .moment false 4 6), (18622504576845691804984705628625000000000, .moment false 4 7), (-49988783448311186741228007831562500000000, .moment false 5 1), (49988783448311186741228007831562500000000, .moment false 5 2), (-49988783448311186741228007831562500000000, .moment false 5 3), (49988783448311186741228007831562500000000, .moment false 5 4), (-49988783448311186741228007831562500000000, .moment false 5 5), (49347704514040798446647851299785156250000, .moment false 5 6), (49988783448311186741228007831562500000000, .moment false 6 1), (-49988783448311186741228007831562500000000, .moment false 6 2), (49988783448311186741228007831562500000000, .moment false 6 3), (-49988783448311186741228007831562500000000, .moment false 6 4), (49988783448311186741228007831562500000000, .moment false 6 5), (-49988783448311186741228007831562500000000, .moment false 7 1), (49988783448311186741228007831562500000000, .moment false 7 2), (-40438525532419982792898154388302734375000, .moment false 7 3), (21488013612040078300403937842261718750000, .moment false 7 4), (49988783448311186741228007831562500000000, .moment false 8 1), (-49988783448311186741228007831562500000000, .moment false 8 2), (60963282410821576192760694122856445312500, .moment false 8 3), (1132526166114396183963458987218426164062500, .moment false 9 1), (-3873894026645037405926704506035660121, .moment true 0 2), (295006115955004981179367039558593750000, .moment true 1 6), (2261330892271295299703247872475585937500, .moment true 1 7), (-20321094136940525397586898040952148437500, .moment true 1 8), (-676512651142142643959806921424398367187500, .moment true 1 9), (-1532715035092706403342737439100162899, .moment true 2 0), (-590012231910009962358734079117187500000, .moment true 2 6), (-4522661784542590599406495744951171875000, .moment true 2 7), (40642188273881050795173796081904296875000, .moment true 2 8), (451679350495637905623255638825575781250000, .moment true 2 9), (885018347865014943538101118675781250000, .moment true 3 6), (6783992676813885899109743617426757812500, .moment true 3 7), (597502685173536804081238463531250000000, .moment true 4 6), (9613109329100004371497507647246093750000, .moment true 5 5), (583919744878855205500977059298046875000, .moment true 6 1), (-1167839489757710411001954118596093750000, .moment true 6 2), (1751759234636565616502931177894140625000, .moment true 6 3), (-343252200619695722876624376000000000000, .moment true 6 4), (1168879281143904027773429650069921875000, .moment true 7 1), (-2337758562287808055546859300139843750000, .moment true 7 2), (3506637843431712083320288950209765625000, .moment true 7 3), (-18451468440610653425074505272068750000000, .moment true 8 1), (36902936881221306850149010544137500000000, .moment true 8 2), (-726147058885133296574967580318695078125000, .moment true 9 1), (465763272587028157459737675321557226562500, .moment true 9 2)], [(.direct, q16), (.inverse, q17), (.trans, q18), (.invTrans, q19)], [⟨.invTrans, 8, false, 1, -70524628550462651802251643466173984375000000⟩, ⟨.invTrans, 9, true, 0, 152105839577159704578920073935477822780850880⟩, ⟨.invTrans, 10, true, 0, 271015177690691360840597161507808769655850880⟩, ⟨.invTrans, 11, true, 0, 405807783826554386277156533880719857155850880⟩, ⟨.trans, 9, false, 1, -53529359391470505677654637487683117187500000⟩, ⟨.trans, 10, true, 0, 245835104634982683647049990384598855736351520⟩, ⟨.trans, 11, true, 0, 374247337400337901850724514765797903080101520⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem leaf4_checked : leaf4.checked = true := by decide +kernel
end JaegerLP

namespace JaegerLP
open JaegerMatrix JaegerCounting JaegerPairs
def leaf5 : Leaf := ⟨[(244083397306515118371383220165955078125, .marg false true 1), (3797432534131957545999125719641628906250, .zero false 1 1), (1195327353136202320754774363211214843750, .zero false 1 2), (1326139930877975085994378441509906250000, .zero false 2 1), (839162679313266527456712632166556250000, .zero false 2 2), (234005623921948421904268044697851562500, .zero false 2 3), (-219535678082224236840558585406250000, .marg false true 3), (215083400681057217011805503308284375000, .zero false 3 2), (23835114241703808141074932228710937500, .zero false 3 3), (-164651758561668177630418939054687500, .marg false true 4), (-109767839041112118420279292703125000, .marg false true 5), (-54883919520556059210139646351562500, .marg false true 6), (54883919520556059210139646351562500, .marg false true 8), (109767839041112118420279292703125000, .marg false true 9), (164651758561668177630418939054687500, .marg false true 10), (-597915424962957495096272882812500000, .marg false false 11), (-378379746880733258255714297406250000, .marg false true 11), (597915424962957495096272882812500000, .zero false 11 11), (18574604521753633515502980266844583156835, .marg true false 0), (19884665129181695708104697296363916015625, .marg true true 0), (141608291647422782323048008102593001953125, .zero true 0 2), (1389101325703119813440136682267269203825, .marg true false 1), (1745893730584548277514204747596142578125, .marg true true 1), (2946784792387976594492781993258174263930, .zero true 1 2), (142145858068211760490251699939048945388366, .zero true 2 0), (2757784817592733105188153428498927419616, .zero true 2 1), (4603094553496560697040592133904744, .marg true false 3), (2876934095935350435650370083690465, .marg true false 4), (1643962340534485963228782904965980, .marg true false 5), (821981170267242981614391452482990, .marg true false 6), (328792468106897192645756580993196, .marg true false 7), (82198117026724298161439145248299, .marg true false 8), (378379746880733258255714297406250000, .moment false 0 0), (54883919520556059210139646351562500, .moment false 0 1), (-597915424962957495096272882812500000, .moment false 1 1), (597915424962957495096272882812500000, .moment false 1 2), (-597915424962957495096272882812500000, .moment false 1 3), (597915424962957495096272882812500000, .moment false 1 4), (-597915424962957495096272882812500000, .moment false 1 5), (597915424962957495096272882812500000, .moment false 1 6), (-597915424962957495096272882812500000, .moment false 1 7), (597915424962957495096272882812500000, .moment false 1 8), (9106229059489047318888991041464453125, .moment false 1 9), (597915424962957495096272882812500000, .moment false 2 1), (-597915424962957495096272882812500000, .moment false 2 2), (597915424962957495096272882812500000, .moment false 2 3), (-597915424962957495096272882812500000, .moment false 2 4), (597915424962957495096272882812500000, .moment false 2 5), (-597915424962957495096272882812500000, .moment false 2 6), (597915424962957495096272882812500000, .moment false 2 7), (-597915424962957495096272882812500000, .moment false 2 8), (-597915424962957495096272882812500000, .moment false 3 1), (597915424962957495096272882812500000, .moment false 3 2), (-597915424962957495096272882812500000, .moment false 3 3), (597915424962957495096272882812500000, .moment false 3 4), (-597915424962957495096272882812500000, .moment false 3 5), (597915424962957495096272882812500000, .moment false 3 6), (-443473084461787461845092054687500000, .moment false 3 7), (481003751717875587019858101562500000, .moment false 3 8), (597915424962957495096272882812500000, .moment false 4 1), (-597915424962957495096272882812500000, .moment false 4 2), (597915424962957495096272882812500000, .moment false 4 3), (-597915424962957495096272882812500000, .moment false 4 4), (598566064324691199296958053906250000, .moment false 4 5), (-601819261133359720300383909375000000, .moment false 4 6), (146208155295640240086705815625000000, .moment false 4 7), (-597915424962957495096272882812500000, .moment false 5 1), (597915424962957495096272882812500000, .moment false 5 2), (-597915424962957495096272882812500000, .moment false 5 3), (597915424962957495096272882812500000, .moment false 5 4), (-601168621771626016099698738281250000, .moment false 5 5), (617434605814968621116828015625000000, .moment false 5 6), (597915424962957495096272882812500000, .moment false 6 1), (-597915424962957495096272882812500000, .moment false 6 2), (597915424962957495096272882812500000, .moment false 6 3), (-597915424962957495096272882812500000, .moment false 6 4), (607675015388963058106550449218750000, .moment false 6 5), (-597915424962957495096272882812500000, .moment false 7 1), (597915424962957495096272882812500000, .moment false 7 2), (-432110957738020630352357668945312500, .moment false 7 3), (106800199634656830629821725000000000, .moment false 7 4), (597915424962957495096272882812500000, .moment false 8 1), (-597915424962957495096272882812500000, .moment false 8 2), (411262898264350669585701568652343750, .moment false 8 3), (10184539805006242211788808706591796875, .moment false 9 1), (15859937806020532027305543164062500, .moment true 1 6), (-22424236614505380063185948144531250, .moment true 1 7), (-137087632754783556528567189550781250, .moment true 1 8), (-11799133017411372609081881128066406250, .moment true 1 9), (-31719875612041064054611086328125000, .moment true 2 6), (44848473229010760126371896289062500, .moment true 2 7), (274175265509567113057134379101562500, .moment true 2 8), (5288668462019689058982451324511718750, .moment true 2 9), (-82198117026724298161439145248299, .moment true 3 0), (47579813418061596081916629492187500, .moment true 3 6), (-67272709843516140189557844433593750, .moment true 3 7), (-35368730353699506554569955859375000, .moment true 4 6), (131294593503798174631587656250000000, .moment true 5 5), (12207860019247726178954142187500000, .moment true 6 1), (-24415720038495452357908284375000000, .moment true 6 2), (36623580057743178536862426562500000, .moment true 6 3), (-23239503672385689487950834375000000, .moment true 6 4), (-8233849884149066627088581250000000, .moment true 7 1), (16467699768298133254177162500000000, .moment true 7 2), (-24701549652447199881265743750000000, .moment true 7 3), (-160334583905958529006619367187500000, .moment true 8 1), (320669167811917058013238734375000000, .moment true 8 2), (-8547050178824767184834219847918359375, .moment true 9 1), (4232201818608155007380762682480468750, .moment true 9 2)], [(.direct, q13), (.inverse, q12), (.trans, q15), (.invTrans, q14)], [⟨.invTrans, 9, false, 1, -839072048629429956526829548471875000000⟩, ⟨.invTrans, 10, true, 0, 4428444269163935696138864753018587680720⟩, ⟨.invTrans, 11, true, 0, 6201864444512083553229412916051150180720⟩, ⟨.trans, 8, true, 0, 2182325279239893434504579046691406250000⟩, ⟨.trans, 9, true, 0, 4023967274123061354569907769414453125000⟩, ⟨.trans, 10, true, 0, 6099841829883287387538613633211718750000⟩, ⟨.trans, 11, true, 0, 8403389309875568155812719847452343750000⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem leaf5_checked : leaf5.checked = true := by decide +kernel
end JaegerLP

namespace JaegerLP
open JaegerMatrix JaegerCounting JaegerPairs
def leaf6 : Leaf := ⟨[(15975540677421518586434244363917753906250, .marg false true 1), (14912007622940885259609800384634940468750000, .zero false 1 1), (4922832193424800580323152121282204414062500, .zero false 1 2), (120343611096915211534434810770759765625000, .zero false 1 3), (5086802936574551282442295190860604902343750, .zero false 2 1), (2685168432035306212729157029784101902343750, .zero false 2 2), (704782440953967323384902168516365820312500, .zero false 2 3), (-796444966279865665465901915426875000000, .marg false true 3), (211832861237183797681525661795943164062500, .zero false 3 1), (700322493732192971682401815431789820312500, .zero false 3 2), (73087761663433584907928764875613476562500, .zero false 3 3), (-597333724709899249099426436570156250000, .marg false true 4), (-398222483139932832732950957713437500000, .marg false true 5), (-199111241569966416366475478856718750000, .marg false true 6), (199111241569966416366475478856718750000, .marg false true 8), (398222483139932832732950957713437500000, .marg false true 9), (597333724709899249099426436570156250000, .marg false true 10), (-2164868574533161630525622386406250000000, .marg false false 11), (-1368423608253295965059720470979375000000, .marg false true 11), (2164868574533161630525622386406250000000, .zero false 11 11), (80273178412867524197636643314966233104560335, .marg true false 0), (80716850848992012087771787307640605903287065, .marg true true 0), (521620153407951288517966283505856499164040738, .zero true 0 2), (5369349460521468735240315767491145981682955, .marg true false 1), (5472861675468508392590511738360711166529745, .marg true true 1), (11681484673854036430044186132223759740563398, .zero true 1 2), (522290879304381905550622540280517538426251992, .zero true 2 0), (11710664151432520920219062136149965739187232, .zero true 2 1), (3579386436723336174364478760821980716, .marg true false 3), (2976659197194872854198466589972639324, .marg true true 3), (2684539827542502130773359070616485537, .marg true false 4), (2232494397896154640648849942479479493, .marg true true 4), (1917528448244644379123827907583203955, .marg true false 5), (1594638855640110457606321387485342495, .marg true true 5), (1278352298829762919415885271722135970, .marg true false 6), (1063092570426740305070880924990228330, .marg true true 6), (767011379297857751649531163033281582, .marg true false 7), (637855542256044183042528554994136998, .marg true true 7), (383505689648928875824765581516640791, .marg true false 8), (318927771128022091521264277497068499, .marg true true 8), (127835229882976291941588527172213597, .marg true false 9), (106309257042674030507088092499022833, .marg true true 9), (1368423608253295965059720470979375000000, .moment false 0 0), (199111241569966416366475478856718750000, .moment false 0 1), (-2164868574533161630525622386406250000000, .moment false 1 1), (2164868574533161630525622386406250000000, .moment false 1 2), (-2164868574533161630525622386406250000000, .moment false 1 3), (2164868574533161630525622386406250000000, .moment false 1 4), (-2164868574533161630525622386406250000000, .moment false 1 5), (2164868574533161630525622386406250000000, .moment false 1 6), (-2164868574533161630525622386406250000000, .moment false 1 7), (2164868574533161630525622386406250000000, .moment false 1 8), (48594243838394527419030319122233621093750, .moment false 1 9), (2164868574533161630525622386406250000000, .moment false 2 1), (-2164868574533161630525622386406250000000, .moment false 2 2), (2164868574533161630525622386406250000000, .moment false 2 3), (-2164868574533161630525622386406250000000, .moment false 2 4), (2164868574533161630525622386406250000000, .moment false 2 5), (-2164868574533161630525622386406250000000, .moment false 2 6), (2164868574533161630525622386406250000000, .moment false 2 7), (-2164868574533161630525622386406250000000, .moment false 2 8), (-2164868574533161630525622386406250000000, .moment false 3 1), (2164868574533161630525622386406250000000, .moment false 3 2), (-2164868574533161630525622386406250000000, .moment false 3 3), (2164868574533161630525622386406250000000, .moment false 3 4), (-2164868574533161630525622386406250000000, .moment false 3 5), (2164868574533161630525622386406250000000, .moment false 3 6), (-1751274727781967758747557867209960937500, .moment false 3 7), (2640142151649753299686486753352050781250, .moment false 3 8), (2164868574533161630525622386406250000000, .moment false 4 1), (-2164868574533161630525622386406250000000, .moment false 4 2), (2164868574533161630525622386406250000000, .moment false 4 3), (-2164868574533161630525622386406250000000, .moment false 4 4), (2164868574533161630525622386406250000000, .moment false 4 5), (-2164868574533161630525622386406250000000, .moment false 4 6), (930583266663152997261587859310546875000, .moment false 4 7), (-2164868574533161630525622386406250000000, .moment false 5 1), (2164868574533161630525622386406250000000, .moment false 5 2), (-2164868574533161630525622386406250000000, .moment false 5 3), (2164868574533161630525622386406250000000, .moment false 5 4), (-2164868574533161630525622386406250000000, .moment false 5 5), (2164868574533161630525622386406250000000, .moment false 5 6), (2164868574533161630525622386406250000000, .moment false 6 1), (-2164868574533161630525622386406250000000, .moment false 6 2), (2164868574533161630525622386406250000000, .moment false 6 3), (-2159315922346567716163117093611328125000, .moment false 6 4), (2137105313600192058713095922431640625000, .moment false 6 5), (-2164868574533161630525622386406250000000, .moment false 7 1), (2164868574533161630525622386406250000000, .moment false 7 2), (-1709596980452415212186386483125000000000, .moment false 7 3), (806486418682293739585951818562500000000, .moment false 7 4), (2164868574533161630525622386406250000000, .moment false 8 1), (-2164868574533161630525622386406250000000, .moment false 8 2), (2397238025748628200895506590465625000000, .moment false 8 3), (49047909640494816801278518146010546875000, .moment false 9 1), (-106309257042674030507088092499022833, .moment true 0 2), (25287862967194516773664360835742187500, .moment true 1 6), (50620756270011591753967425790429687500, .moment true 1 7), (-799079341916209400298502196821875000000, .moment true 1 8), (-30995148643426449618741321185631093750000, .moment true 1 9), (-127835229882976291941588527172213597, .moment true 2 0), (-50575725934389033547328721671484375000, .moment true 2 6), (-101241512540023183507934851580859375000, .moment true 2 7), (1598158683832418800597004393643750000000, .moment true 2 8), (20170850387627203669516198537547753906250, .moment true 2 9), (75863588901583550320993082507226562500, .moment true 3 6), (151862268810034775261902277371289062500, .moment true 3 7), (-14865252782742728156074284000000000000, .moment true 4 6), (416315758346850583017608598896484375000, .moment true 5 5), (12775855415374231468397785177734375000, .moment true 6 1), (-25551710830748462936795570355468750000, .moment true 6 2), (38327566246122694405193355533203125000, .moment true 6 3), (25876100539011436397218988578125000000, .moment true 6 4), (97931652814898615341479238571777343750, .moment true 7 1), (-195863305629797230682958477143554687500, .moment true 7 2), (293794958444695846024437715715332031250, .moment true 7 3), (-880047383883251099895495584450683593750, .moment true 8 1), (1760094767766502199790991168901367187500, .moment true 8 2), (-29749956908935894262685921015841457031250, .moment true 9 1), (19560916753748098275022881996383203125000, .moment true 9 2)], [(.direct, q20), (.inverse, q21), (.trans, q22), (.invTrans, q23)], [⟨.invTrans, 9, false, 1, -2318200603567620324622838631356355468750000⟩, ⟨.invTrans, 10, true, 0, 10972075922758410404267003775928315743590640⟩, ⟨.invTrans, 11, true, 0, 16605581998301288710198954234865501602965640⟩, ⟨.trans, 8, false, 1, -3054216197067280196160504244598085937500000⟩, ⟨.trans, 9, true, 0, 6333933404416983138850974003196484064240960⟩, ⟨.trans, 10, true, 0, 11411204020479441916064172093427920001740960⟩, ⟨.trans, 11, true, 0, 17176332700501133216599043934865582501740960⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem leaf6_checked : leaf6.checked = true := by decide +kernel
end JaegerLP

namespace JaegerLP
open JaegerMatrix JaegerCounting JaegerPairs
def leaf7 : Leaf := ⟨[(354305993995301702787680367288281250, .marg false false 1), (256957030078624779714850159783593750, .marg false true 1), (4491041828135976736146505278145312500, .zero false 1 1), (1332805901475815415873974403623437500, .zero false 1 2), (1586647893875495642686636224389062500, .zero false 2 1), (948316276809038633060824040907187500, .zero false 2 2), (257833190632130577908203872494062500, .zero false 2 3), (-253248397242123846411113475000000, .marg false true 3), (244332938297067284388490242407812500, .zero false 3 2), (27895758087471606203036668945312500, .zero false 3 3), (-189936297931592884808335106250000, .marg false true 4), (-126624198621061923205556737500000, .marg false true 5), (-63312099310530961602778368750000, .marg false true 6), (63312099310530961602778368750000, .marg false true 8), (126624198621061923205556737500000, .marg false true 9), (189936297931592884808335106250000, .marg false true 10), (-689979471385022580039227929687500, .marg false false 11), (-436731074142898733628114454687500, .marg false true 11), (689979471385022580039227929687500, .zero false 11 11), (21732365048204487192249022809996093750, .marg true false 0), (20463408397921843105947175966626976170, .marg true true 0), (163848116323080380763245905775762042982, .zero true 0 2), (1561095000205870258607993354343750000, .marg true false 1), (1651445854402956969197325008995563900, .marg true true 1), (3511205320611925257405073451659855482, .zero true 1 2), (162651709683337865083584989385724218750, .zero true 2 0), (3264292385288671233503235324463046610, .zero true 2 1), (10773494055128239491514850000000, .marg true false 3), (1843759171939288934944537299488, .marg true true 3), (6733433784455149682196781250000, .marg true false 4), (1152349482462055584340335812180, .marg true true 4), (3847676448260085532683875000000, .marg true false 5), (658485418549746048194477606960, .marg true true 5), (1923838224130042766341937500000, .marg true false 6), (329242709274873024097238803480, .marg true true 6), (769535289652017106536775000000, .marg true false 7), (131697083709949209638895521392, .marg true true 7), (192383822413004276634193750000, .marg true false 8), (32924270927487302409723880348, .marg true true 8), (436731074142898733628114454687500, .moment false 0 0), (63312099310530961602778368750000, .moment false 0 1), (-689979471385022580039227929687500, .moment false 1 1), (689979471385022580039227929687500, .moment false 1 2), (-689979471385022580039227929687500, .moment false 1 3), (689979471385022580039227929687500, .moment false 1 4), (-689979471385022580039227929687500, .moment false 1 5), (689979471385022580039227929687500, .moment false 1 6), (-689979471385022580039227929687500, .moment false 1 7), (689979471385022580039227929687500, .moment false 1 8), (10916232217300961228633265707812500, .moment false 1 9), (689979471385022580039227929687500, .moment false 2 1), (-689979471385022580039227929687500, .moment false 2 2), (689979471385022580039227929687500, .moment false 2 3), (-689979471385022580039227929687500, .moment false 2 4), (689979471385022580039227929687500, .moment false 2 5), (-689979471385022580039227929687500, .moment false 2 6), (689979471385022580039227929687500, .moment false 2 7), (-689979471385022580039227929687500, .moment false 2 8), (-689979471385022580039227929687500, .moment false 3 1), (689979471385022580039227929687500, .moment false 3 2), (-689979471385022580039227929687500, .moment false 3 3), (689979471385022580039227929687500, .moment false 3 4), (-689979471385022580039227929687500, .moment false 3 5), (689979471385022580039227929687500, .moment false 3 6), (-500799406106616628692230859375000, .moment false 3 7), (487402393868050041845202832031250, .moment false 3 8), (689979471385022580039227929687500, .moment false 4 1), (-689979471385022580039227929687500, .moment false 4 2), (689979471385022580039227929687500, .moment false 4 3), (-689979471385022580039227929687500, .moment false 4 4), (690406195406370927230611054687500, .moment false 4 5), (-692539815513112663187526679687500, .moment false 4 6), (133526529584728343765256796875000, .moment false 4 7), (-689979471385022580039227929687500, .moment false 5 1), (689979471385022580039227929687500, .moment false 5 2), (-689979471385022580039227929687500, .moment false 5 3), (690406195406370927230611054687500, .moment false 5 4), (-694246711598506051953059179687500, .moment false 5 5), (709182052345698203651468554687500, .moment false 5 6), (689979471385022580039227929687500, .moment false 6 1), (-689979471385022580039227929687500, .moment false 6 2), (689979471385022580039227929687500, .moment false 6 3), (-692539815513112663187526679687500, .moment false 6 4), (709182052345698203651468554687500, .moment false 6 5), (-689979471385022580039227929687500, .moment false 7 1), (689979471385022580039227929687500, .moment false 7 2), (-500799406106616628692230859375000, .moment false 7 3), (133526529584728343765256796875000, .moment false 7 4), (689979471385022580039227929687500, .moment false 8 1), (-689979471385022580039227929687500, .moment false 8 2), (487402393868050041845202832031250, .moment false 8 3), (9268270737487131389670798427500000, .moment false 9 1), (-32924270927487302409723880348, .moment true 0 3), (17132992975412847131609707031250, .moment true 1 6), (-21607083001888916323167070312500, .moment true 1 7), (-162467464622683347281734277343750, .moment true 1 8), (-10879297746630017944988666024062500, .moment true 1 9), (-34265985950825694263219414062500, .moment true 2 6), (43214166003777832646334140625000, .moment true 2 7), (324934929245366694563468554687500, .moment true 2 8), (4830529132517704351986742347656250, .moment true 2 9), (-192383822413004276634193750000, .moment true 3 0), (51398978926238541394829121093750, .moment true 3 6), (-64821249005666748969501210937500, .moment true 3 7), (-37109848817039387232449531250000, .moment true 4 6), (153357959045545014897638085937500, .moment true 5 5), (17132992975412847131609707031250, .moment true 6 1), (-34265985950825694263219414062500, .moment true 6 2), (51398978926238541394829121093750, .moment true 6 3), (-37109848817039387232449531250000, .moment true 6 4), (-21607083001888916323167070312500, .moment true 7 1), (43214166003777832646334140625000, .moment true 7 2), (-64821249005666748969501210937500, .moment true 7 3), (-162467464622683347281734277343750, .moment true 8 1), (324934929245366694563468554687500, .moment true 8 2), (-9231336266816188106026198743750000, .moment true 9 1), (4830529132517704351986742347656250, .moment true 9 2)], [(.direct, q24), (.inverse, q25), (.trans, q26), (.invTrans, q27)], [⟨.invTrans, 9, false, 1, -953273002968128461501357202812500000⟩, ⟨.invTrans, 10, true, 0, 4727267273116866618625866772406250000⟩, ⟨.invTrans, 11, true, 0, 6683251692994864869409255861171875000⟩, ⟨.trans, 9, false, 1, -953273002968128461501357202812500000⟩, ⟨.trans, 10, true, 0, 5914871106768806776745631651755311440⟩, ⟨.trans, 11, true, 0, 8134529363417017801763015505370936440⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem leaf7_checked : leaf7.checked = true := by decide +kernel
end JaegerLP

namespace JaegerLP
open JaegerMatrix JaegerCounting JaegerPairs
def leaf8 : Leaf := ⟨[(615989864600633720581565479799994140625, .marg false true 1), (3598478092996171725026757913395863281250, .zero false 1 1), (1309171339141458866620763482830460937500, .zero false 1 2), (1027860201810658364803734396151632812500, .zero false 2 1), (800161828577070581097669482120660937500, .zero false 2 2), (213653156265477485572134827205468750000, .zero false 2 3), (-211671560046804914508326653250000000, .marg false true 3), (215647663429559897043932015016759375000, .zero false 3 2), (23005054887435978023533061081250000000, .zero false 3 3), (-158753670035103685881244989937500000, .marg false true 4), (-105835780023402457254163326625000000, .marg false true 5), (-52917890011701228627081663312500000, .marg false true 6), (52917890011701228627081663312500000, .marg false true 8), (105835780023402457254163326625000000, .marg false true 9), (158753670035103685881244989937500000, .marg false true 10), (-577092982640312672559411750000000000, .marg false false 11), (-365421422593507758051085096750000000, .marg false true 11), (577092982640312672559411750000000000, .zero false 11 11), (13931261578802747746604278800860627791355, .marg true false 0), (19689150495554075169621803211343212890625, .marg true true 0), (133887302446960909866402858744890177734375, .zero true 0 2), (1182240058035979592580182868049572887225, .marg true false 1), (1552955935447895124643307745954931640625, .marg true true 1), (2531381329936212606193277257973853326090, .zero true 1 2), (137875812256053703110859886605171992685258, .zero true 2 0), (2887369914080237263877570824551348935258, .zero true 2 1), (8871420276222124750936466985227672, .marg true false 3), (5544637672638827969335291865767295, .marg true false 4), (3168364384365044553905881066152740, .marg true false 5), (1584182192182522276952940533076370, .marg true false 6), (633672876873008910781176213230548, .marg true false 7), (158418219218252227695294053307637, .marg true false 8), (365421422593507758051085096750000000, .moment false 0 0), (52917890011701228627081663312500000, .moment false 0 1), (-577092982640312672559411750000000000, .moment false 1 1), (577092982640312672559411750000000000, .moment false 1 2), (-577092982640312672559411750000000000, .moment false 1 3), (577092982640312672559411750000000000, .moment false 1 4), (-577092982640312672559411750000000000, .moment false 1 5), (577092982640312672559411750000000000, .moment false 1 6), (-577092982640312672559411750000000000, .moment false 1 7), (577092982640312672559411750000000000, .moment false 1 8), (4551506516703668186476400306616015625, .moment false 1 9), (577092982640312672559411750000000000, .moment false 2 1), (-577092982640312672559411750000000000, .moment false 2 2), (577092982640312672559411750000000000, .moment false 2 3), (-577092982640312672559411750000000000, .moment false 2 4), (577092982640312672559411750000000000, .moment false 2 5), (-577092982640312672559411750000000000, .moment false 2 6), (577092982640312672559411750000000000, .moment false 2 7), (-577092982640312672559411750000000000, .moment false 2 8), (-577092982640312672559411750000000000, .moment false 3 1), (577092982640312672559411750000000000, .moment false 3 2), (-577092982640312672559411750000000000, .moment false 3 3), (577092982640312672559411750000000000, .moment false 3 4), (-577092982640312672559411750000000000, .moment false 3 5), (577092982640312672559411750000000000, .moment false 3 6), (-428029106371703820148142250000000000, .moment false 3 7), (464252765777444742029772750000000000, .moment false 3 8), (577092982640312672559411750000000000, .moment false 4 1), (-577092982640312672559411750000000000, .moment false 4 2), (577092982640312672559411750000000000, .moment false 4 3), (-577092982640312672559411750000000000, .moment false 4 4), (577720963445305878174924675000000000, .moment false 4 5), (-580860867470271906252489300000000000, .moment false 4 6), (141116447081334887958732300000000000, .moment false 4 7), (-577092982640312672559411750000000000, .moment false 5 1), (577092982640312672559411750000000000, .moment false 5 2), (-577092982640312672559411750000000000, .moment false 5 3), (577092982640312672559411750000000000, .moment false 5 4), (-580232886665278700636976375000000000, .moment false 5 5), (595932406790108841024799500000000000, .moment false 5 6), (577092982640312672559411750000000000, .moment false 6 1), (-577092982640312672559411750000000000, .moment false 6 2), (577092982640312672559411750000000000, .moment false 6 3), (-577092982640312672559411750000000000, .moment false 6 4), (586512694715210756792105625000000000, .moment false 6 5), (-577092982640312672559411750000000000, .moment false 7 1), (577092982640312672559411750000000000, .moment false 7 2), (-417062666426519216167180593750000000, .moment false 7 3), (103080875957604398725653600000000000, .moment false 7 4), (577092982640312672559411750000000000, .moment false 8 1), (-577092982640312672559411750000000000, .moment false 8 2), (396940641936737580223014403125000000, .moment false 8 3), (10611871878775090016777535502294921875, .moment false 9 1), (15307614473289893680623018750000000, .moment true 1 6), (-21643311162441978432507459375000000, .moment true 1 7), (-132313547312245860074338134375000000, .moment true 1 8), (-9695838132348491067730502375800781250, .moment true 1 9), (-30615228946579787361246037500000000, .moment true 2 6), (43286622324883956865014918750000000, .moment true 2 7), (264627094624491720148676268750000000, .moment true 2 8), (4892092658432956185092750088574218750, .moment true 2 9), (-158418219218252227695294053307637, .moment true 3 0), (45922843419869681041869056250000000, .moment true 3 6), (-64929933487325935297522378125000000, .moment true 3 7), (-34137012092106387228823012500000000, .moment true 4 6), (126722251017940235591115000000000000, .moment true 5 5), (11782720525397980250014650000000000, .moment true 6 1), (-23565441050795960500029300000000000, .moment true 6 2), (35348161576193940750043950000000000, .moment true 6 3), (-22430186493697545266258100000000000, .moment true 6 4), (-7947105543481435544467800000000000, .moment true 7 1), (15894211086962871088935600000000000, .moment true 7 2), (-23841316630444306633403400000000000, .moment true 7 3), (-154750921925814914009924250000000000, .moment true 8 1), (309501843851629828019848500000000000, .moment true 8 2), (-7812419126859572356831435479383984375, .moment true 9 1), (3161725906401988575349630035000000000, .moment true 9 2)], [(.direct, q28), (.inverse, q29), (.trans, q30), (.invTrans, q31)], [⟨.invTrans, 10, false, 1, -1547832092093029760084900191800000000000⟩, ⟨.invTrans, 11, true, 0, 7911899110798124749838808233169678929360⟩, ⟨.trans, 9, true, 0, 3063093444489561434184206921344921875000⟩, ⟨.trans, 10, true, 0, 4800727120787820905914196480896875000000⟩, ⟨.trans, 11, true, 0, 6747851320570345895659925557093359375000⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem leaf8_checked : leaf8.checked = true := by decide +kernel
end JaegerLP

namespace JaegerLP
open JaegerMatrix JaegerCounting JaegerPairs
def leaf9 : Leaf := ⟨[(581391180221132920226399962619213657171484375, .marg false false 1), (958765167432639107437717927157243172868359375, .marg false true 1), (6042583566989999006717543178960105204482812500, .zero false 1 1), (1947893528067898301262143648601273693100781250, .zero false 1 2), (1839805468456825258296200171468869909811718750, .zero false 2 1), (1345063592169626982657504643575210643324687500, .zero false 2 2), (358895883834153708558008913269078620074375000, .zero false 2 3), (-375910383239495034340590872114586112500000, .marg false true 3), (360578268342631459065236211265714642368750000, .zero false 3 2), (37411929745117580562849653307554833031250000, .zero false 3 3), (-281932787429621275755443154085939584375000, .marg false true 4), (-187955191619747517170295436057293056250000, .marg false true 5), (-93977595809873758585147718028646528125000, .marg false true 6), (93977595809873758585147718028646528125000, .marg false true 8), (187955191619747517170295436057293056250000, .marg false true 9), (281932787429621275755443154085939584375000, .marg false true 10), (-1024862954841965756641570885494168750000000, .marg false false 11), (-648952571602470722300980013379582637500000, .marg false true 11), (1024862954841965756641570885494168750000000, .zero false 11 11), (26457852010917595229680506137274888431899491885, .marg true false 0), (32644249959719230560769617783269241409454296875, .marg true true 0), (238685631799639541101600440783677056916318437500, .zero true 0 2), (2102630482565703564395837892091326303648043575, .marg true false 1), (2372130739462990976444271462445459039737890625, .marg true true 1), (4656987658385899781027878360642320416792971830, .zero true 1 2), (244088006597409434635272420505342134027185124846, .zero true 2 0), (5368009944213308650281132312528259773714812346, .zero true 2 1), (5126247030506495460307076043561343729064, .marg true false 3), (10302182075764338497109786520015888125000, .marg true true 3), (3203904394066559662691922527225839830665, .marg true false 4), (6438863797352711560693616575009930078125, .marg true true 4), (1830802510895176950109670015557622760380, .marg true false 5), (3679350741344406606110638042862817187500, .marg true true 5), (915401255447588475054835007778811380190, .marg true false 6), (1839675370672203303055319021431408593750, .marg true true 6), (366160502179035390021934003111524552076, .marg true false 7), (735870148268881321222127608572563437500, .marg true true 7), (91540125544758847505483500777881138019, .marg true false 8), (183967537067220330305531902143140859375, .marg true true 8), (648952571602470722300980013379582637500000, .moment false 0 0), (93977595809873758585147718028646528125000, .moment false 0 1), (-1024862954841965756641570885494168750000000, .moment false 1 1), (1024862954841965756641570885494168750000000, .moment false 1 2), (-1024862954841965756641570885494168750000000, .moment false 1 3), (1024862954841965756641570885494168750000000, .moment false 1 4), (-1024862954841965756641570885494168750000000, .moment false 1 5), (1024862954841965756641570885494168750000000, .moment false 1 6), (-1024862954841965756641570885494168750000000, .moment false 1 7), (1024862954841965756641570885494168750000000, .moment false 1 8), (10431260585643358143056437550589873127734375, .moment false 1 9), (1024862954841965756641570885494168750000000, .moment false 2 1), (-1024862954841965756641570885494168750000000, .moment false 2 2), (1024862954841965756641570885494168750000000, .moment false 2 3), (-1024862954841965756641570885494168750000000, .moment false 2 4), (1024862954841965756641570885494168750000000, .moment false 2 5), (-1024862954841965756641570885494168750000000, .moment false 2 6), (1024862954841965756641570885494168750000000, .moment false 2 7), (-1024862954841965756641570885494168750000000, .moment false 2 8), (-1024862954841965756641570885494168750000000, .moment false 3 1), (1024862954841965756641570885494168750000000, .moment false 3 2), (-1024862954841965756641570885494168750000000, .moment false 3 3), (1024862954841965756641570885494168750000000, .moment false 3 4), (-1024862954841965756641570885494168750000000, .moment false 3 5), (1024862954841965756641570885494168750000000, .moment false 3 6), (-818516505109826753271512010758058750000000, .moment false 3 7), (1300581942025598805669956489574945000000000, .moment false 3 8), (1024862954841965756641570885494168750000000, .moment false 4 1), (-1024862954841965756641570885494168750000000, .moment false 4 2), (1024862954841965756641570885494168750000000, .moment false 4 3), (-1024862954841965756641570885494168750000000, .moment false 4 4), (1026341356239520669234465901636461875000000, .moment false 4 5), (-1033733363227295232198940982347927500000000, .moment false 4 6), (407197464409294598573138958923115000000000, .moment false 4 7), (-1024862954841965756641570885494168750000000, .moment false 5 1), (1024862954841965756641570885494168750000000, .moment false 5 2), (-1024862954841965756641570885494168750000000, .moment false 5 3), (1024862954841965756641570885494168750000000, .moment false 5 4), (-1032254961829740319606045966205634375000000, .moment false 5 5), (1069214996768613134428421369762962500000000, .moment false 5 6), (1024862954841965756641570885494168750000000, .moment false 6 1), (-1024862954841965756641570885494168750000000, .moment false 6 2), (1024862954841965756641570885494168750000000, .moment false 6 3), (-1024470423766609798915358114740661250000000, .moment false 6 4), (1045076320428509656903932273861028125000000, .moment false 6 5), (-1024862954841965756641570885494168750000000, .moment false 7 1), (1024862954841965756641570885494168750000000, .moment false 7 2), (-723574462545901174332556048382177343750000, .moment false 7 3), (132405158830560377074229701503810000000000, .moment false 7 4), (1024862954841965756641570885494168750000000, .moment false 8 1), (-1024862954841965756641570885494168750000000, .moment false 8 2), (730288982172033695658464730277890328125000, .moment false 8 3), (16726639701184361412544420502135774396953125, .moment false 9 1), (-183967537067220330305531902143140859375, .moment true 0 3), (30822143434078222035387827686106718750000, .moment true 1 6), (-52174745661909777905375984001686484375000, .moment true 1 7), (-243429660724011231886154910092630109375000, .moment true 1 8), (-14959318442997789818787860323888618219453125, .moment true 1 9), (-61644286868156444070775655372213437500000, .moment true 2 6), (104349491323819555810751968003372968750000, .moment true 2 7), (486859321448022463772309820185260218750000, .moment true 2 8), (8184645504624514550408665578302703398437500, .moment true 2 9), (-91540125544758847505483500777881138019, .moment true 3 0), (92466430302234666106163483058320156250000, .moment true 3 6), (-156524236985729333716127952005059453125000, .moment true 3 7), (-74559410667998675470732219671490312500000, .moment true 4 6), (230406222898313704821786155399587500000000, .moment true 5 5), (54003864394287518552681143360021875000000, .moment true 7 1), (-108007728788575037105362286720043750000000, .moment true 7 2), (209807094890898686748647026450822500000000, .moment true 7 3), (-306072642787103252315042572869630000000000, .moment true 8 1), (612145285574206504630085145739260000000000, .moment true 8 2), (-14066610955314924063887276078147544359765625, .moment true 9 1), (7052971604092678010703795055471498781250000, .moment true 9 2)], [(.direct, q32), (.inverse, q33), (.trans, q34), (.invTrans, q35)], [⟨.direct, 5, true, 0, 515696964750920154794647163759444375156250000⟩, ⟨.invTrans, 10, false, 1, -2835508861458406729224610565935692127500000000⟩, ⟨.invTrans, 11, true, 0, 12665938254714002755745099106191024484096262320⟩, ⟨.trans, 9, false, 1, -2709824106941286863255547443803286731406250000⟩, ⟨.trans, 10, true, 0, 6801606701383352896968506080954390585181250000⟩, ⟨.trans, 11, true, 0, 9637751791907628281283999816359137016700000000⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem leaf9_checked : leaf9.checked = true := by decide +kernel
end JaegerLP

namespace JaegerLP
open JaegerMatrix JaegerCounting JaegerPairs
def leaf10 : Leaf := ⟨[(92374144808538068256613282607355468750, .marg false false 1), (1498662717106629458120938632260156250000, .marg false true 1), (8554100238169337967632825768029898437500, .zero false 1 1), (3219273564700513080358035920845476562500, .zero false 1 2), (2310486370341696048255277103347781250000, .zero false 2 1), (1875386457927586777090656688923065625000, .zero false 2 2), (489224371920685658663352828586045312500, .zero false 2 3), (-499675853014166000376377067937500000, .marg false false 3), (514252332685798423543903269333164062500, .zero false 3 2), (54308455117389611394069978564257812500, .zero false 3 3), (-374756889760624500282282800953125000, .marg false false 4), (-249837926507083000188188533968750000, .marg false false 5), (-124918963253541500094094266984375000, .marg false false 6), (124918963253541500094094266984375000, .marg false false 8), (249837926507083000188188533968750000, .marg false false 9), (374756889760624500282282800953125000, .marg false false 10), (-862678138299220016389983955500000000, .marg false false 11), (-1362353991313386016766361023437500000, .marg false true 11), (1362353991313386016766361023437500000, .zero false 11 11), (32450386282065804388108424983029138106920, .marg true false 0), (46219123056191351867271964245438155226480, .marg true true 0), (315668211191996483604185994539092855799958, .zero true 0 2), (2822089956548482356797843316088758041400, .marg true false 1), (3448269670559498433265923193181113124100, .marg true true 1), (5897605935387341146586300408885834492568, .zero true 1 2), (325672546775487914940512266643188092823182, .zero true 2 0), (7014474922880365315135807103057988542772, .zero true 2 1), (18204782913870532767919810158236288, .marg true false 3), (6026345632907501071654926241887472, .marg true true 3), (11377989321169082979949881348897680, .marg true false 4), (3766466020567188169784328901179670, .marg true true 4), (6501708183525190274257075056512960, .marg true false 5), (2152266297466964668448187943531240, .marg true true 5), (3250854091762595137128537528256480, .marg true false 6), (1076133148733482334224093971765620, .marg true true 6), (1300341636705038054851415011302592, .marg true false 7), (430453259493392933689637588706248, .marg true true 7), (325085409176259513712853752825648, .marg true false 8), (107613314873348233422409397176562, .marg true true 8), (862678138299220016389983955500000000, .moment false 0 0), (124918963253541500094094266984375000, .moment false 1 0), (-1362353991313386016766361023437500000, .moment false 1 1), (1362353991313386016766361023437500000, .moment false 1 2), (-1362353991313386016766361023437500000, .moment false 1 3), (1362353991313386016766361023437500000, .moment false 1 4), (-1362353991313386016766361023437500000, .moment false 1 5), (1362353991313386016766361023437500000, .moment false 1 6), (-1362353991313386016766361023437500000, .moment false 1 7), (1362353991313386016766361023437500000, .moment false 1 8), (10176785404197205061114148861562500000, .moment false 1 9), (1362353991313386016766361023437500000, .moment false 2 1), (-1362353991313386016766361023437500000, .moment false 2 2), (1362353991313386016766361023437500000, .moment false 2 3), (-1362353991313386016766361023437500000, .moment false 2 4), (1362353991313386016766361023437500000, .moment false 2 5), (-1362353991313386016766361023437500000, .moment false 2 6), (1362353991313386016766361023437500000, .moment false 2 7), (-1362353991313386016766361023437500000, .moment false 2 8), (-1362353991313386016766361023437500000, .moment false 3 1), (1362353991313386016766361023437500000, .moment false 3 2), (-1362353991313386016766361023437500000, .moment false 3 3), (1362353991313386016766361023437500000, .moment false 3 4), (-1362353991313386016766361023437500000, .moment false 3 5), (1362353991313386016766361023437500000, .moment false 3 6), (-1010456163919845898820882789062500000, .moment false 3 7), (1095970021228601414161895179687500000, .moment false 3 8), (1362353991313386016766361023437500000, .moment false 4 1), (-1362353991313386016766361023437500000, .moment false 4 2), (1362353991313386016766361023437500000, .moment false 4 3), (-1362353991313386016766361023437500000, .moment false 4 4), (1363836477120502334032673149218750000, .moment false 4 5), (-1371248906156083920364233778125000000, .moment false 4 6), (333136185509719967793994996875000000, .moment false 4 7), (-1362353991313386016766361023437500000, .moment false 5 1), (1362353991313386016766361023437500000, .moment false 5 2), (-1362353991313386016766361023437500000, .moment false 5 3), (1362353991313386016766361023437500000, .moment false 5 4), (-1369766420348967603097921652343750000, .moment false 5 5), (1406828565526875534755724796875000000, .moment false 5 6), (1362353991313386016766361023437500000, .moment false 6 1), (-1362353991313386016766361023437500000, .moment false 6 2), (1362353991313386016766361023437500000, .moment false 6 3), (-1362353991313386016766361023437500000, .moment false 6 4), (1384591278420130775761042910156250000, .moment false 6 5), (-1362353991313386016766361023437500000, .moment false 7 1), (1362353991313386016766361023437500000, .moment false 7 2), (-984567487953857547742754616210937500, .moment false 7 3), (243344914967455923190616775000000000, .moment false 7 4), (1362353991313386016766361023437500000, .moment false 8 1), (-1362353991313386016766361023437500000, .moment false 8 2), (937065055587519566301820851269531250, .moment false 8 3), (25046663138266537879662521157510937500, .moment false 9 1), (-107613314873348233422409397176562, .moment true 0 3), (36136966316520003013000601367187500, .moment true 1 6), (-51093761723608010498969905371093750, .moment true 1 7), (-312355018529173188767273617089843750, .moment true 1 8), (-20664408248101317113300582401492968750, .moment true 1 9), (-72273932633040006026001202734375000, .moment true 2 6), (102187523447216020997939810742187500, .moment true 2 7), (624710037058346377534547234179687500, .moment true 2 8), (11028646502391937251015611428710937500, .moment true 2 9), (-325085409176259513712853752825648, .moment true 3 0), (108410898949560009039001804101562500, .moment true 3 6), (-153281285170824031496909716113281250, .moment true 3 7), (-80587870714381731311074348828125000, .moment true 4 6), (299155542790770914146890468750000000, .moment true 5 5), (27815684506964529025148451562500000, .moment true 6 1), (-55631369013929058050296903125000000, .moment true 6 2), (83447053520893587075445354687500000, .moment true 6 3), (-52951352753908609728137353125000000, .moment true 6 4), (-18760877851981644203300043750000000, .moment true 7 1), (37521755703963288406600087500000000, .moment true 7 2), (-56282633555944932609900131250000000, .moment true 7 3), (-365323340409533804720631726562500000, .moment true 8 1), (730646680819067609441263453125000000, .moment true 8 2), (-19010960687854598677356842626500000000, .moment true 9 1), (7463944351425892263548729201718750000, .moment true 9 2)], [(.direct, q36), (.inverse, q37), (.trans, q38), (.invTrans, q39)], [⟨.direct, 5, false, 1, -457647667563893691234137642613281250000⟩, ⟨.invTrans, 10, false, 1, -3653995615919979897706532862918750000000⟩, ⟨.invTrans, 11, true, 0, 19177968744312257536278270767711949145440⟩, ⟨.trans, 10, true, 0, 10053519157499195474093065498054817253360⟩, ⟨.trans, 11, true, 0, 14280899192132945706182347438756582878360⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem leaf10_checked : leaf10.checked = true := by decide +kernel
end JaegerLP

namespace JaegerLP
open JaegerMatrix JaegerCounting JaegerPairs
def leaf11 : Leaf := ⟨[(92374144808538068256613282607355468750, .marg false false 1), (1498662717106629458120938632260156250000, .marg false true 1), (8554100238169337967632825768029898437500, .zero false 1 1), (3219273564700513080358035920845476562500, .zero false 1 2), (2310486370341696048255277103347781250000, .zero false 2 1), (1875386457927586777090656688923065625000, .zero false 2 2), (489224371920685658663352828586045312500, .zero false 2 3), (-499675853014166000376377067937500000, .marg false false 3), (514252332685798423543903269333164062500, .zero false 3 2), (54308455117389611394069978564257812500, .zero false 3 3), (-374756889760624500282282800953125000, .marg false false 4), (-249837926507083000188188533968750000, .marg false false 5), (-124918963253541500094094266984375000, .marg false false 6), (124918963253541500094094266984375000, .marg false false 8), (249837926507083000188188533968750000, .marg false false 9), (374756889760624500282282800953125000, .marg false false 10), (-862678138299220016389983955500000000, .marg false false 11), (-1362353991313386016766361023437500000, .marg false true 11), (1362353991313386016766361023437500000, .zero false 11 11), (32450386282065804388108424983029138106920, .marg true false 0), (46219123056191351867271964245438155226480, .marg true true 0), (315668211191996483604185994539092855799958, .zero true 0 2), (2822089956548482356797843316088758041400, .marg true false 1), (3448269670559498433265923193181113124100, .marg true true 1), (5897605935387341146586300408885834492568, .zero true 1 2), (325672546775487914940512266643188092823182, .zero true 2 0), (7014474922880365315135807103057988542772, .zero true 2 1), (18204782913870532767919810158236288, .marg true false 3), (6026345632907501071654926241887472, .marg true true 3), (11377989321169082979949881348897680, .marg true false 4), (3766466020567188169784328901179670, .marg true true 4), (6501708183525190274257075056512960, .marg true false 5), (2152266297466964668448187943531240, .marg true true 5), (3250854091762595137128537528256480, .marg true false 6), (1076133148733482334224093971765620, .marg true true 6), (1300341636705038054851415011302592, .marg true false 7), (430453259493392933689637588706248, .marg true true 7), (325085409176259513712853752825648, .marg true false 8), (107613314873348233422409397176562, .marg true true 8), (862678138299220016389983955500000000, .moment false 0 0), (124918963253541500094094266984375000, .moment false 1 0), (-1362353991313386016766361023437500000, .moment false 1 1), (1362353991313386016766361023437500000, .moment false 1 2), (-1362353991313386016766361023437500000, .moment false 1 3), (1362353991313386016766361023437500000, .moment false 1 4), (-1362353991313386016766361023437500000, .moment false 1 5), (1362353991313386016766361023437500000, .moment false 1 6), (-1362353991313386016766361023437500000, .moment false 1 7), (1362353991313386016766361023437500000, .moment false 1 8), (10176785404197205061114148861562500000, .moment false 1 9), (1362353991313386016766361023437500000, .moment false 2 1), (-1362353991313386016766361023437500000, .moment false 2 2), (1362353991313386016766361023437500000, .moment false 2 3), (-1362353991313386016766361023437500000, .moment false 2 4), (1362353991313386016766361023437500000, .moment false 2 5), (-1362353991313386016766361023437500000, .moment false 2 6), (1362353991313386016766361023437500000, .moment false 2 7), (-1362353991313386016766361023437500000, .moment false 2 8), (-1362353991313386016766361023437500000, .moment false 3 1), (1362353991313386016766361023437500000, .moment false 3 2), (-1362353991313386016766361023437500000, .moment false 3 3), (1362353991313386016766361023437500000, .moment false 3 4), (-1362353991313386016766361023437500000, .moment false 3 5), (1362353991313386016766361023437500000, .moment false 3 6), (-1010456163919845898820882789062500000, .moment false 3 7), (1095970021228601414161895179687500000, .moment false 3 8), (1362353991313386016766361023437500000, .moment false 4 1), (-1362353991313386016766361023437500000, .moment false 4 2), (1362353991313386016766361023437500000, .moment false 4 3), (-1362353991313386016766361023437500000, .moment false 4 4), (1363836477120502334032673149218750000, .moment false 4 5), (-1371248906156083920364233778125000000, .moment false 4 6), (333136185509719967793994996875000000, .moment false 4 7), (-1362353991313386016766361023437500000, .moment false 5 1), (1362353991313386016766361023437500000, .moment false 5 2), (-1362353991313386016766361023437500000, .moment false 5 3), (1362353991313386016766361023437500000, .moment false 5 4), (-1369766420348967603097921652343750000, .moment false 5 5), (1406828565526875534755724796875000000, .moment false 5 6), (1362353991313386016766361023437500000, .moment false 6 1), (-1362353991313386016766361023437500000, .moment false 6 2), (1362353991313386016766361023437500000, .moment false 6 3), (-1362353991313386016766361023437500000, .moment false 6 4), (1384591278420130775761042910156250000, .moment false 6 5), (-1362353991313386016766361023437500000, .moment false 7 1), (1362353991313386016766361023437500000, .moment false 7 2), (-984567487953857547742754616210937500, .moment false 7 3), (243344914967455923190616775000000000, .moment false 7 4), (1362353991313386016766361023437500000, .moment false 8 1), (-1362353991313386016766361023437500000, .moment false 8 2), (937065055587519566301820851269531250, .moment false 8 3), (25046663138266537879662521157510937500, .moment false 9 1), (-107613314873348233422409397176562, .moment true 0 3), (36136966316520003013000601367187500, .moment true 1 6), (-51093761723608010498969905371093750, .moment true 1 7), (-312355018529173188767273617089843750, .moment true 1 8), (-20664408248101317113300582401492968750, .moment true 1 9), (-72273932633040006026001202734375000, .moment true 2 6), (102187523447216020997939810742187500, .moment true 2 7), (624710037058346377534547234179687500, .moment true 2 8), (11028646502391937251015611428710937500, .moment true 2 9), (-325085409176259513712853752825648, .moment true 3 0), (108410898949560009039001804101562500, .moment true 3 6), (-153281285170824031496909716113281250, .moment true 3 7), (-80587870714381731311074348828125000, .moment true 4 6), (299155542790770914146890468750000000, .moment true 5 5), (27815684506964529025148451562500000, .moment true 6 1), (-55631369013929058050296903125000000, .moment true 6 2), (83447053520893587075445354687500000, .moment true 6 3), (-52951352753908609728137353125000000, .moment true 6 4), (-18760877851981644203300043750000000, .moment true 7 1), (37521755703963288406600087500000000, .moment true 7 2), (-56282633555944932609900131250000000, .moment true 7 3), (-365323340409533804720631726562500000, .moment true 8 1), (730646680819067609441263453125000000, .moment true 8 2), (-19010960687854598677356842626500000000, .moment true 9 1), (7463944351425892263548729201718750000, .moment true 9 2)], [(.direct, q36), (.inverse, q37), (.trans, q38), (.invTrans, q40)], [⟨.invTrans, 11, false, 1, -4035348734296407582093386884031250000000⟩, ⟨.trans, 10, true, 0, 10053519157499195474093065498054817253360⟩, ⟨.trans, 11, true, 0, 14280899192132945706182347438756582878360⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem leaf11_checked : leaf11.checked = true := by decide +kernel
end JaegerLP

namespace JaegerLP
open JaegerMatrix JaegerCounting JaegerPairs
def leaf12 : Leaf := ⟨[(615989864600633720581565479799994140625, .marg false false 1), (3598478092996171725026757913395863281250, .zero false 1 1), (1027860201810658364803734396151632812500, .zero false 1 2), (1309171339141458866620763482830460937500, .zero false 2 1), (800161828577070581097669482120660937500, .zero false 2 2), (215647663429559897043932015016759375000, .zero false 2 3), (-211671560046804914508326653250000000, .marg false false 3), (213653156265477485572134827205468750000, .zero false 3 2), (23005054887435978023533061081250000000, .zero false 3 3), (-158753670035103685881244989937500000, .marg false false 4), (-105835780023402457254163326625000000, .marg false false 5), (-52917890011701228627081663312500000, .marg false false 6), (52917890011701228627081663312500000, .marg false false 8), (105835780023402457254163326625000000, .marg false false 9), (158753670035103685881244989937500000, .marg false false 10), (-365421422593507758051085096750000000, .marg false false 11), (-577092982640312672559411750000000000, .marg false true 11), (577092982640312672559411750000000000, .zero false 11 11), (19689150495554075169621803211343212890625, .marg true false 0), (13931261578802747746604278800860627791355, .marg true true 0), (137875812256053703110859886605171992685258, .zero true 0 2), (1552955935447895124643307745954931640625, .marg true false 1), (1182240058035979592580182868049572887225, .marg true true 1), (2887369914080237263877570824551348935258, .zero true 1 2), (133887302446960909866402858744890177734375, .zero true 2 0), (2531381329936212606193277257973853326090, .zero true 2 1), (8871420276222124750936466985227672, .marg true true 3), (5544637672638827969335291865767295, .marg true true 4), (3168364384365044553905881066152740, .marg true true 5), (1584182192182522276952940533076370, .marg true true 6), (633672876873008910781176213230548, .marg true true 7), (158418219218252227695294053307637, .marg true true 8), (365421422593507758051085096750000000, .moment false 0 0), (52917890011701228627081663312500000, .moment false 1 0), (-577092982640312672559411750000000000, .moment false 1 1), (577092982640312672559411750000000000, .moment false 1 2), (-577092982640312672559411750000000000, .moment false 1 3), (577092982640312672559411750000000000, .moment false 1 4), (-577092982640312672559411750000000000, .moment false 1 5), (577092982640312672559411750000000000, .moment false 1 6), (-577092982640312672559411750000000000, .moment false 1 7), (577092982640312672559411750000000000, .moment false 1 8), (10611871878775090016777535502294921875, .moment false 1 9), (577092982640312672559411750000000000, .moment false 2 1), (-577092982640312672559411750000000000, .moment false 2 2), (577092982640312672559411750000000000, .moment false 2 3), (-577092982640312672559411750000000000, .moment false 2 4), (577092982640312672559411750000000000, .moment false 2 5), (-577092982640312672559411750000000000, .moment false 2 6), (577092982640312672559411750000000000, .moment false 2 7), (-577092982640312672559411750000000000, .moment false 2 8), (-577092982640312672559411750000000000, .moment false 3 1), (577092982640312672559411750000000000, .moment false 3 2), (-577092982640312672559411750000000000, .moment false 3 3), (577092982640312672559411750000000000, .moment false 3 4), (-577092982640312672559411750000000000, .moment false 3 5), (577092982640312672559411750000000000, .moment false 3 6), (-417062666426519216167180593750000000, .moment false 3 7), (396940641936737580223014403125000000, .moment false 3 8), (577092982640312672559411750000000000, .moment false 4 1), (-577092982640312672559411750000000000, .moment false 4 2), (577092982640312672559411750000000000, .moment false 4 3), (-577092982640312672559411750000000000, .moment false 4 4), (577092982640312672559411750000000000, .moment false 4 5), (-577092982640312672559411750000000000, .moment false 4 6), (103080875957604398725653600000000000, .moment false 4 7), (-577092982640312672559411750000000000, .moment false 5 1), (577092982640312672559411750000000000, .moment false 5 2), (-577092982640312672559411750000000000, .moment false 5 3), (577720963445305878174924675000000000, .moment false 5 4), (-580232886665278700636976375000000000, .moment false 5 5), (586512694715210756792105625000000000, .moment false 5 6), (577092982640312672559411750000000000, .moment false 6 1), (-577092982640312672559411750000000000, .moment false 6 2), (577092982640312672559411750000000000, .moment false 6 3), (-580860867470271906252489300000000000, .moment false 6 4), (595932406790108841024799500000000000, .moment false 6 5), (-577092982640312672559411750000000000, .moment false 7 1), (577092982640312672559411750000000000, .moment false 7 2), (-428029106371703820148142250000000000, .moment false 7 3), (141116447081334887958732300000000000, .moment false 7 4), (577092982640312672559411750000000000, .moment false 8 1), (-577092982640312672559411750000000000, .moment false 8 2), (464252765777444742029772750000000000, .moment false 8 3), (4551506516703668186476400306616015625, .moment false 9 1), (-158418219218252227695294053307637, .moment true 0 3), (11782720525397980250014650000000000, .moment true 1 6), (-7947105543481435544467800000000000, .moment true 1 7), (-154750921925814914009924250000000000, .moment true 1 8), (-7812419126859572356831435479383984375, .moment true 1 9), (-23565441050795960500029300000000000, .moment true 2 6), (15894211086962871088935600000000000, .moment true 2 7), (309501843851629828019848500000000000, .moment true 2 8), (3161725906401988575349630035000000000, .moment true 2 9), (35348161576193940750043950000000000, .moment true 3 6), (-23841316630444306633403400000000000, .moment true 3 7), (-22430186493697545266258100000000000, .moment true 4 6), (126722251017940235591115000000000000, .moment true 5 5), (15307614473289893680623018750000000, .moment true 6 1), (-30615228946579787361246037500000000, .moment true 6 2), (45922843419869681041869056250000000, .moment true 6 3), (-34137012092106387228823012500000000, .moment true 6 4), (-21643311162441978432507459375000000, .moment true 7 1), (43286622324883956865014918750000000, .moment true 7 2), (-64929933487325935297522378125000000, .moment true 7 3), (-132313547312245860074338134375000000, .moment true 8 1), (264627094624491720148676268750000000, .moment true 8 2), (-9695838132348491067730502375800781250, .moment true 9 1), (4892092658432956185092750088574218750, .moment true 9 2)], [(.direct, q29), (.inverse, q28), (.trans, q31), (.invTrans, q30)], [⟨.invTrans, 9, true, 0, 3063093444489561434184206921344921875000⟩, ⟨.invTrans, 10, true, 0, 4800727120787820905914196480896875000000⟩, ⟨.invTrans, 11, true, 0, 6747851320570345895659925557093359375000⟩, ⟨.trans, 10, false, 1, -1547832092093029760084900191800000000000⟩, ⟨.trans, 11, true, 0, 7911899110798124749838808233169678929360⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem leaf12_checked : leaf12.checked = true := by decide +kernel
end JaegerLP

namespace JaegerLP
open JaegerMatrix JaegerCounting JaegerPairs
def leaf13 : Leaf := ⟨[(20752014232265151870984232778906250000, .marg false false 1), (8963553442448866345252455542203125000, .marg false true 1), (112086722686592656320710151103523437500, .zero false 1 1), (32535860605366444722288892442250000000, .zero false 1 2), (38363449537387165131928060813265625000, .zero false 2 1), (26242890496341186243096549348876562500, .zero false 2 2), (7137133755595237085924141479335937500, .zero false 2 3), (-6927835895161570957367859750000000, .marg false true 3), (6973564916148001882398829136010937500, .zero false 3 2), (764231872560271916589848452148437500, .zero false 3 3), (-5195876921371178218025894812500000, .marg false true 4), (-3463917947580785478683929875000000, .marg false true 5), (-1731958973790392739341964937500000, .marg false true 6), (1731958973790392739341964937500000, .marg false true 8), (3463917947580785478683929875000000, .marg false true 9), (5195876921371178218025894812500000, .marg false true 10), (-18902669781953065143207313476562500, .marg false false 11), (-11974833886791494185839453726562500, .marg false true 11), (18902669781953065143207313476562500, .zero false 11 11), (568447256707020306534203323073498818740, .marg true false 0), (449079818043121116501272828324009900460, .marg true true 0), (4465005956612080962739399735939957952166, .zero true 0 2), (44684065162226226741635951169693434550, .marg true false 1), (38816598491283510647466181408270291950, .marg true true 1), (92274256162216816707496120284820121586, .zero true 1 2), (4382928301480837394828454494922074469654, .zero true 2 0), (83155018390059536280925930585026363834, .zero true 2 1), (65916174742158054753367266833936, .marg true false 3), (286324348029711210947506984988944, .marg true true 3), (41197609213848784220854541771210, .marg true false 4), (178952717518569506842191865618090, .marg true true 4), (23541490979342162411916881012120, .marg true false 5), (102258695724896861052681066067480, .marg true true 5), (11770745489671081205958440506060, .marg true false 6), (51129347862448430526340533033740, .marg true true 6), (4708298195868432482383376202424, .marg true false 7), (20451739144979372210536213213496, .marg true true 7), (1177074548967108120595844050606, .marg true false 8), (5112934786244843052634053303374, .marg true true 8), (11974833886791494185839453726562500, .moment false 0 0), (1731958973790392739341964937500000, .moment false 0 1), (-18902669781953065143207313476562500, .moment false 1 1), (18902669781953065143207313476562500, .moment false 1 2), (-18902669781953065143207313476562500, .moment false 1 3), (18902669781953065143207313476562500, .moment false 1 4), (-18902669781953065143207313476562500, .moment false 1 5), (18902669781953065143207313476562500, .moment false 1 6), (-18902669781953065143207313476562500, .moment false 1 7), (18902669781953065143207313476562500, .moment false 1 8), (264084747482623470112967496138281250, .moment false 1 9), (18902669781953065143207313476562500, .moment false 2 1), (-18902669781953065143207313476562500, .moment false 2 2), (18902669781953065143207313476562500, .moment false 2 3), (-18902669781953065143207313476562500, .moment false 2 4), (18902669781953065143207313476562500, .moment false 2 5), (-18902669781953065143207313476562500, .moment false 2 6), (18902669781953065143207313476562500, .moment false 2 7), (-18902669781953065143207313476562500, .moment false 2 8), (-18902669781953065143207313476562500, .moment false 3 1), (18902669781953065143207313476562500, .moment false 3 2), (-18902669781953065143207313476562500, .moment false 3 3), (18902669781953065143207313476562500, .moment false 3 4), (-18902669781953065143207313476562500, .moment false 3 5), (18902669781953065143207313476562500, .moment false 3 6), (-13719894856624095347131751953125000, .moment false 3 7), (13352870461098137257235790527343750, .moment false 3 8), (18902669781953065143207313476562500, .moment false 4 1), (-18902669781953065143207313476562500, .moment false 4 2), (18902669781953065143207313476562500, .moment false 4 3), (-18902669781953065143207313476562500, .moment false 4 4), (18914360308407980177138347851562500, .moment false 4 5), (-18972812940682555346793519726562500, .moment false 4 6), (3658091291910130869090847265625000, .moment false 4 7), (-18902669781953065143207313476562500, .moment false 5 1), (18902669781953065143207313476562500, .moment false 5 2), (-18902669781953065143207313476562500, .moment false 5 3), (18914360308407980177138347851562500, .moment false 5 4), (-19019575046502215482517657226562500, .moment false 5 5), (19428743472424241670103860351562500, .moment false 5 6), (18902669781953065143207313476562500, .moment false 6 1), (-18902669781953065143207313476562500, .moment false 6 2), (18902669781953065143207313476562500, .moment false 6 3), (-18972812940682555346793519726562500, .moment false 6 4), (19428743472424241670103860351562500, .moment false 6 5), (-18902669781953065143207313476562500, .moment false 7 1), (18902669781953065143207313476562500, .moment false 7 2), (-13719894856624095347131751953125000, .moment false 7 3), (3658091291910130869090847265625000, .moment false 7 4), (18902669781953065143207313476562500, .moment false 8 1), (-18902669781953065143207313476562500, .moment false 8 2), (13352870461098137257235790527343750, .moment false 8 3), (139953577094989124872169425253906250, .moment false 9 1), (-5112934786244843052634053303374, .moment true 0 3), (469375281471280872353406152343750, .moment true 1 6), (-591947401153974661539511523437500, .moment true 1 7), (-4450956820366045752411930175781250, .moment true 1 8), (-260423591197501426746501259769531250, .moment true 1 9), (-938750562942561744706812304687500, .moment true 2 6), (1183894802307949323079023046875000, .moment true 2 7), (8901913640732091504823860351562500, .moment true 2 8), (102403538589670649516819060683593750, .moment true 2 9), (-1177074548967108120595844050606, .moment true 3 0), (1408125844413842617060218457031250, .moment true 3 6), (-1775842203461923984618534570312500, .moment true 3 7), (-1016660997809976415806639843750000, .moment true 4 6), (4201392908767554250158700195312500, .moment true 5 5), (469375281471280872353406152343750, .moment true 6 1), (-938750562942561744706812304687500, .moment true 6 2), (1408125844413842617060218457031250, .moment true 6 3), (-1016660997809976415806639843750000, .moment true 6 4), (-591947401153974661539511523437500, .moment true 7 1), (1183894802307949323079023046875000, .moment true 7 2), (-1775842203461923984618534570312500, .moment true 7 3), (-4450956820366045752411930175781250, .moment true 8 1), (8901913640732091504823860351562500, .moment true 8 2), (-287877810475906160233789619978906250, .moment true 9 1), (132337121394056061020311276699218750, .moment true 9 2)], [(.direct, q41), (.inverse, q42), (.trans, q43), (.invTrans, q44)], [⟨.invTrans, 9, false, 1, -26115856390605717077910336660937500000⟩, ⟨.invTrans, 10, true, 0, 154718551997060216814435666155761177680⟩, ⟨.invTrans, 11, true, 0, 213900875275875928713673106947308052680⟩, ⟨.trans, 10, false, 1, -50186053495498999880023874268750000000⟩, ⟨.trans, 11, true, 0, 264657799983816575899534917071879451720⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem leaf13_checked : leaf13.checked = true := by decide +kernel
end JaegerLP

namespace JaegerLP
open JaegerMatrix JaegerCounting JaegerPairs
def leaf14 : Leaf := ⟨[(2338270576745757823460791021875000, .marg false false 1), (2273828879365226164248467325000000, .marg false true 1), (10927813541247680652836272064062500, .zero false 1 1), (3268995177021385280236874840625000, .zero false 1 2), (3410345415062352159441313715625000, .zero false 2 1), (2863935063833724165792854453437500, .zero false 2 2), (785131960516424014551330261562500, .zero false 2 3), (-747453437956176010115325000000, .marg false true 3), (777705399169932540728610820312500, .zero false 3 2), (82575026748813821349524414062500, .zero false 3 3), (-560590078467132007586493750000, .marg false true 4), (-373726718978088005057662500000, .marg false true 5), (-186863359489044002528831250000, .marg false true 6), (186863359489044002528831250000, .marg false true 8), (373726718978088005057662500000, .marg false true 9), (560590078467132007586493750000, .marg false true 10), (-2042427853263432214284960937500, .marg false false 11), (-1294974415307256204169635937500, .marg false true 11), (2042427853263432214284960937500, .zero false 11 11), (47803489330072338264202058742687060, .marg true false 0), (47178597991955583064192778678717580, .marg true true 0), (473070540280635464316609458480742018, .zero true 0 2), (4245207858462627905616571792026450, .marg true false 1), (4289702400416739764675015201279850, .marg true true 1), (8987705645812927737032002156933998, .zero true 1 2), (472481375604311143903019798161831026, .zero true 2 0), (8866112907052479991261198254803166, .zero true 2 1), (21557306002323086387505283184, .marg true false 3), (17212971584243303272975390512, .marg true true 3), (13473316251451928992190801990, .marg true false 4), (10758107240152064545609619070, .marg true true 4), (7699037857972530852680458280, .marg true false 5), (6147489851515465454634068040, .marg true true 5), (3849518928986265426340229140, .marg true false 6), (3073744925757732727317034020, .marg true true 6), (1539807571594506170536091656, .marg true false 7), (1229497970303093090926813608, .marg true true 7), (384951892898626542634022914, .marg true false 8), (307374492575773272731703402, .marg true true 8), (1294974415307256204169635937500, .moment false 0 0), (186863359489044002528831250000, .moment false 0 1), (-2042427853263432214284960937500, .moment false 1 1), (2042427853263432214284960937500, .moment false 1 2), (-2042427853263432214284960937500, .moment false 1 3), (2042427853263432214284960937500, .moment false 1 4), (-2042427853263432214284960937500, .moment false 1 5), (2042427853263432214284960937500, .moment false 1 6), (-2042427853263432214284960937500, .moment false 1 7), (2042427853263432214284960937500, .moment false 1 8), (14187625622326700557012183593750, .moment false 1 9), (2042427853263432214284960937500, .moment false 2 1), (-2042427853263432214284960937500, .moment false 2 2), (2042427853263432214284960937500, .moment false 2 3), (-2042427853263432214284960937500, .moment false 2 4), (2042427853263432214284960937500, .moment false 2 5), (-2042427853263432214284960937500, .moment false 2 6), (2042427853263432214284960937500, .moment false 2 7), (-2042427853263432214284960937500, .moment false 2 8), (-2042427853263432214284960937500, .moment false 3 1), (2042427853263432214284960937500, .moment false 3 2), (-2042427853263432214284960937500, .moment false 3 3), (2042427853263432214284960937500, .moment false 3 4), (-2042427853263432214284960937500, .moment false 3 5), (2042427853263432214284960937500, .moment false 3 6), (-1482430562574186423244921875000, .moment false 3 7), (1442773685694018072094628906250, .moment false 3 8), (2042427853263432214284960937500, .moment false 4 1), (-2042427853263432214284960937500, .moment false 4 2), (2042427853263432214284960937500, .moment false 4 3), (-2042427853263432214284960937500, .moment false 4 4), (2043691011173201531835585937500, .moment false 4 5), (-2050006800722048119588710937500, .moment false 4 6), (395255677137777511517109375000, .moment false 4 7), (-2042427853263432214284960937500, .moment false 5 1), (2042427853263432214284960937500, .moment false 5 2), (-2042427853263432214284960937500, .moment false 5 3), (2043691011173201531835585937500, .moment false 5 4), (-2055059432361125389791210937500, .moment false 5 5), (2099269959203051504063085937500, .moment false 5 6), (2042427853263432214284960937500, .moment false 6 1), (-2042427853263432214284960937500, .moment false 6 2), (2042427853263432214284960937500, .moment false 6 3), (-2050006800722048119588710937500, .moment false 6 4), (2099269959203051504063085937500, .moment false 6 5), (-2042427853263432214284960937500, .moment false 7 1), (2042427853263432214284960937500, .moment false 7 2), (-1482430562574186423244921875000, .moment false 7 3), (395255677137777511517109375000, .moment false 7 4), (2042427853263432214284960937500, .moment false 8 1), (-2042427853263432214284960937500, .moment false 8 2), (1442773685694018072094628906250, .moment false 8 3), (13376095053695918830752772968750, .moment false 9 1), (-307374492575773272731703402, .moment true 0 3), (50715859694357738774003906250, .moment true 1 6), (-63959740805399747330039062500, .moment true 1 7), (-480924561898006024031542968750, .moment true 1 8), (-29884539013564000306866966093750, .moment true 1 9), (-101431719388715477548007812500, .moment true 2 6), (127919481610799494660078125000, .moment true 2 7), (961849123796012048063085937500, .moment true 2 8), (11064671916766142573400222656250, .moment true 2 9), (-384951892898626542634022914, .moment true 3 0), (152147579083073216322011718750, .moment true 3 6), (-191879222416199241990117187500, .moment true 3 7), (-109849918726091454976406250000, .moment true 4 6), (453959255404381874679492187500, .moment true 5 5), (50715859694357738774003906250, .moment true 6 1), (-101431719388715477548007812500, .moment true 6 2), (152147579083073216322011718750, .moment true 6 3), (-109849918726091454976406250000, .moment true 6 4), (-63959740805399747330039062500, .moment true 7 1), (127919481610799494660078125000, .moment true 7 2), (-191879222416199241990117187500, .moment true 7 3), (-480924561898006024031542968750, .moment true 8 1), (961849123796012048063085937500, .moment true 8 2), (-29073008444933218580607555468750, .moment true 9 1), (11064671916766142573400222656250, .moment true 9 2)], [(.direct, q45), (.inverse, q46), (.trans, q47), (.invTrans, q48)], [⟨.invTrans, 10, false, 1, -5422588168071204741223541250000000⟩, ⟨.invTrans, 11, true, 0, 29419521025029369108167014662892920⟩, ⟨.trans, 10, false, 1, -5422588168071204741223541250000000⟩, ⟨.trans, 11, true, 0, 30134189245554626601249039600013560⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem leaf14_checked : leaf14.checked = true := by decide +kernel
end JaegerLP

namespace JaegerLP
open JaegerMatrix JaegerCounting JaegerPairs
def leaf15 : Leaf := ⟨[(33633734574173665917316422656250000, .marg false false 1), (35547757267491093898322452546875000, .marg false true 1), (163917203118715209792544080960937500, .zero false 1 1), (52963084228991783116086148078125000, .zero false 1 2), (47227024652264278479086680265625000, .zero false 2 1), (42959025957505862486892816801562500, .zero false 2 2), (11567477723817240009601525898437500, .zero false 2 3), (-11211801569342640151729875000000, .marg false true 3), (11875082671478108319597590329687500, .zero false 3 2), (1238625401232207320242866210937500, .zero false 3 3), (-8408851177006980113797406250000, .marg false true 4), (-5605900784671320075864937500000, .marg false true 5), (-2802950392335660037932468750000, .marg false true 6), (2802950392335660037932468750000, .marg false true 8), (5605900784671320075864937500000, .marg false true 9), (8408851177006980113797406250000, .marg false true 10), (-30636417798951483214274414062500, .marg false false 11), (-19424616229608843062544539062500, .marg false true 11), (30636417798951483214274414062500, .zero false 11 11), (696887383757805164209413235588177620, .marg true false 0), (727843926072613655716509325732891980, .marg true true 0), (7077046039760652642371388952998463758, .zero true 0 2), (65113869789202050899410039779054150, .marg true false 1), (62909784093988464154963765120540350, .marg true true 1), (130891908834977979879992307063013218, .zero true 1 2), (7106232698513546480923049896640131902, .zero true 2 0), (136915369458003136044405699113044242, .zero true 2 1), (181114464477140357866541858768, .marg true false 3), (400439699321355487040668246672, .marg true true 3), (113196540298212723666588661730, .marg true false 4), (250274812075847179400417654170, .marg true true 4), (64683737313264413523764949560, .marg true false 5), (143014178329055531085952945240, .marg true true 5), (32341868656632206761882474780, .marg true false 6), (71507089164527765542976472620, .marg true true 6), (12936747462652882704752989912, .marg true false 7), (28602835665811106217190589048, .marg true true 7), (3234186865663220676188247478, .marg true false 8), (7150708916452776554297647262, .marg true true 8), (19424616229608843062544539062500, .moment false 0 0), (2802950392335660037932468750000, .moment false 0 1), (-30636417798951483214274414062500, .moment false 1 1), (30636417798951483214274414062500, .moment false 1 2), (-30636417798951483214274414062500, .moment false 1 3), (30636417798951483214274414062500, .moment false 1 4), (-30636417798951483214274414062500, .moment false 1 5), (30636417798951483214274414062500, .moment false 1 6), (-30636417798951483214274414062500, .moment false 1 7), (30636417798951483214274414062500, .moment false 1 8), (186626673843760482271629250781250, .moment false 1 9), (30636417798951483214274414062500, .moment false 2 1), (-30636417798951483214274414062500, .moment false 2 2), (30636417798951483214274414062500, .moment false 2 3), (-30636417798951483214274414062500, .moment false 2 4), (30636417798951483214274414062500, .moment false 2 5), (-30636417798951483214274414062500, .moment false 2 6), (30636417798951483214274414062500, .moment false 2 7), (-30636417798951483214274414062500, .moment false 2 8), (-30636417798951483214274414062500, .moment false 3 1), (30636417798951483214274414062500, .moment false 3 2), (-30636417798951483214274414062500, .moment false 3 3), (30636417798951483214274414062500, .moment false 3 4), (-30636417798951483214274414062500, .moment false 3 5), (30636417798951483214274414062500, .moment false 3 6), (-22236458438612796348673828125000, .moment false 3 7), (21641605285410271081419433593750, .moment false 3 8), (30636417798951483214274414062500, .moment false 4 1), (-30636417798951483214274414062500, .moment false 4 2), (30636417798951483214274414062500, .moment false 4 3), (-30636417798951483214274414062500, .moment false 4 4), (30655365167598022977533789062500, .moment false 4 5), (-30750102010830721793830664062500, .moment false 4 6), (5928835157066662672756640625000, .moment false 4 7), (-30636417798951483214274414062500, .moment false 5 1), (30636417798951483214274414062500, .moment false 5 2), (-30636417798951483214274414062500, .moment false 5 3), (30655365167598022977533789062500, .moment false 5 4), (-30825891485416880846868164062500, .moment false 5 5), (31489049388045772560946289062500, .moment false 5 6), (30636417798951483214274414062500, .moment false 6 1), (-30636417798951483214274414062500, .moment false 6 2), (30636417798951483214274414062500, .moment false 6 3), (-30750102010830721793830664062500, .moment false 6 4), (31489049388045772560946289062500, .moment false 6 5), (-30636417798951483214274414062500, .moment false 7 1), (30636417798951483214274414062500, .moment false 7 2), (-22236458438612796348673828125000, .moment false 7 3), (5928835157066662672756640625000, .moment false 7 4), (30636417798951483214274414062500, .moment false 8 1), (-30636417798951483214274414062500, .moment false 8 2), (21641605285410271081419433593750, .moment false 8 3), (226829136296578808544845097656250, .moment false 9 1), (-7150708916452776554297647262, .moment true 0 3), (760737895415366081610058593750, .moment true 1 6), (-959396112080996209950585937500, .moment true 1 7), (-7213868428470090360473144531250, .moment true 1 8), (-422080374712319978519450988281250, .moment true 1 9), (-1521475790830732163220117187500, .moment true 2 6), (1918792224161992419901171875000, .moment true 2 7), (14427736856940180720946289062500, .moment true 2 8), (165970078751492138601003339843750, .moment true 2 9), (-3234186865663220676188247478, .moment true 3 0), (2282213686246098244830175781250, .moment true 3 6), (-2878188336242988629851757812500, .moment true 3 7), (-1647748780891371824646093750000, .moment true 4 6), (6809388831065728120192382812500, .moment true 5 5), (760737895415366081610058593750, .moment true 6 1), (-1521475790830732163220117187500, .moment true 6 2), (2282213686246098244830175781250, .moment true 6 3), (-1647748780891371824646093750000, .moment true 6 4), (-959396112080996209950585937500, .moment true 7 1), (1918792224161992419901171875000, .moment true 7 2), (-2878188336242988629851757812500, .moment true 7 3), (-7213868428470090360473144531250, .moment true 8 1), (14427736856940180720946289062500, .moment true 8 2), (-462282837165138304792666835156250, .moment true 9 1), (165970078751492138601003339843750, .moment true 9 2)], [(.direct, q49), (.inverse, q50), (.trans, q51), (.invTrans, q52)], [⟨.invTrans, 11, false, 1, -89950650150280385193764326171875000⟩, ⟨.trans, 10, false, 1, -81338822521068071118353118750000000⟩, ⟨.trans, 11, true, 0, 428950584036049251352654986763524360⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem leaf15_checked : leaf15.checked = true := by decide +kernel
end JaegerLP

namespace JaegerLP
open JaegerMatrix JaegerCounting JaegerPairs
def leaf16 : Leaf := ⟨[(3142261081699822748437508333707031250000, .marg false false 1), (902844660374516215171789850417466796875, .marg false true 1), (13647094473971793031939247101798113281250, .zero false 1 1), (3701455207518868124373079800332660156250, .zero false 1 2), (4876364078799443916914971802237660156250, .zero false 2 1), (3257445618327787315186772708236778906250, .zero false 2 2), (896853637824432003622346973028945312500, .zero false 2 3), (-864843656956505153482914296156250000, .marg false true 3), (861237930302116522057716421484081250000, .zero false 3 2), (94091434867285557880786378349414062500, .zero false 3 3), (-648632742717378865112185722117187500, .marg false true 4), (-432421828478252576741457148078125000, .marg false true 5), (-216210914239126288370728574039062500, .marg false true 6), (216210914239126288370728574039062500, .marg false true 8), (432421828478252576741457148078125000, .marg false true 9), (648632742717378865112185722117187500, .marg false true 10), (-2360329373442345711916041492187500000, .marg false false 11), (-1495485716485840558433127196031250000, .marg false true 11), (2360329373442345711916041492187500000, .zero false 11 11), (73521967692345123414317806221810315546540, .marg true false 0), (50862514359045588224118266730425194772160, .marg true true 0), (559554066847118948603638780893473403844236, .zero true 0 2), (5694692400061461618569550678555476416800, .marg true false 1), (4616630305045022926605433472421109162200, .marg true true 1), (11771255087383350144105209667994017001056, .zero true 1 2), (543371070494558236797986035593991344342159, .zero true 2 0), (9954096761640629760735093633834075660564, .zero true 2 1), (6122005767380183654145740664196856, .marg true false 3), (36794680875984163782388217274437824, .marg true true 3), (3826253604612614783841087915123035, .marg true false 4), (22996675547490102363992635796523640, .marg true true 4), (2186430631207208447909193094356020, .marg true false 5), (13140957455708629922281506169442080, .marg true true 5), (1093215315603604223954596547178010, .marg true false 6), (6570478727854314961140753084721040, .marg true true 6), (437286126241441689581838618871204, .marg true false 7), (2628191491141725984456301233888416, .marg true true 7), (109321531560360422395459654717801, .marg true false 8), (657047872785431496114075308472104, .marg true true 8), (1495485716485840558433127196031250000, .moment false 0 0), (216210914239126288370728574039062500, .moment false 0 1), (-2360329373442345711916041492187500000, .moment false 1 1), (2360329373442345711916041492187500000, .moment false 1 2), (-2360329373442345711916041492187500000, .moment false 1 3), (2360329373442345711916041492187500000, .moment false 1 4), (-2360329373442345711916041492187500000, .moment false 1 5), (2360329373442345711916041492187500000, .moment false 1 6), (-2360329373442345711916041492187500000, .moment false 1 7), (2360329373442345711916041492187500000, .moment false 1 8), (35938779026165340597883895593239843750, .moment false 1 9), (2360329373442345711916041492187500000, .moment false 2 1), (-2360329373442345711916041492187500000, .moment false 2 2), (2360329373442345711916041492187500000, .moment false 2 3), (-2360329373442345711916041492187500000, .moment false 2 4), (2360329373442345711916041492187500000, .moment false 2 5), (-2360329373442345711916041492187500000, .moment false 2 6), (2360329373442345711916041492187500000, .moment false 2 7), (-2360329373442345711916041492187500000, .moment false 2 8), (-2360329373442345711916041492187500000, .moment false 3 1), (2360329373442345711916041492187500000, .moment false 3 2), (-2360329373442345711916041492187500000, .moment false 3 3), (2360329373442345711916041492187500000, .moment false 3 4), (-2360329373442345711916041492187500000, .moment false 3 5), (2360329373442345711916041492187500000, .moment false 3 6), (-1705800090704368883195624440429687500, .moment false 3 7), (1623500345455239766093133126660156250, .moment false 3 8), (2360329373442345711916041492187500000, .moment false 4 1), (-2360329373442345711916041492187500000, .moment false 4 2), (2360329373442345711916041492187500000, .moment false 4 3), (-2360329373442345711916041492187500000, .moment false 4 4), (2360329373442345711916041492187500000, .moment false 4 5), (-2360329373442345711916041492187500000, .moment false 4 6), (421604189761125951412744275000000000, .moment false 4 7), (-2360329373442345711916041492187500000, .moment false 5 1), (2360329373442345711916041492187500000, .moment false 5 2), (-2360329373442345711916041492187500000, .moment false 5 3), (2362897835691187985948502133593750000, .moment false 5 4), (-2373171684686557082078344699218750000, .moment false 5 5), (2398856307174979822402951113281250000, .moment false 5 6), (2360329373442345711916041492187500000, .moment false 6 1), (-2360329373442345711916041492187500000, .moment false 6 2), (2360329373442345711916041492187500000, .moment false 6 3), (-2375740146935399356110805340625000000, .moment false 6 4), (2437383240907613932889860734375000000, .moment false 6 5), (-2360329373442345711916041492187500000, .moment false 7 1), (2360329373442345711916041492187500000, .moment false 7 2), (-1750653192549905931942958570312500000, .moment false 7 3), (577170932833016584526750934375000000, .moment false 7 4), (2360329373442345711916041492187500000, .moment false 8 1), (-2360329373442345711916041492187500000, .moment false 8 2), (1898809156806763350674178773437500000, .moment false 8 3), (11987724193239448973112600574687500000, .moment false 9 1), (-657047872785431496114075308472104, .moment true 0 3), (48191716398833480313465482812500000, .moment true 1 6), (-32503924345614472207716918750000000, .moment true 1 7), (-632936385602254450224726257812500000, .moment true 1 8), (-31743149248030775325936396324187500000, .moment true 1 9), (-96383432797666960626930965625000000, .moment true 2 6), (65007848691228944415433837500000000, .moment true 2 7), (1265872771204508900449452515625000000, .moment true 2 8), (11529445027809339626310170464218750000, .moment true 2 9), (-109321531560360422395459654717801, .moment true 3 0), (144575149196500440940396448437500000, .moment true 3 6), (-97511773036843416623150756250000000, .moment true 3 7), (-91740204135980425059916415625000000, .moment true 4 6), (518298195167630074967499843750000000, .moment true 5 5), (62608649152742956343936128710937500, .moment true 6 1), (-125217298305485912687872257421875000, .moment true 6 2), (187825947458228869031808386132812500, .moment true 6 3), (-139621507774901042452030325390625000, .moment true 6 4), (-88521858022842382263313762792968750, .moment true 7 1), (177043716045684764526627525585937500, .moment true 7 2), (-265565574068527146789941288378906250, .moment true 7 3), (-541166781818413255364377708886718750, .moment true 8 1), (1082333563636826510728755417773437500, .moment true 8 2), (-36214707288622865567035033888449609375, .moment true 9 1), (17464445393864072982957680388574218750, .moment true 9 2)], [(.direct, q53), (.inverse, q54), (.trans, q55), (.invTrans, q56)], [⟨.direct, 11, true, 0, 49585548937075709976890964604153125000000⟩, ⟨.trans, 11, false, 1, -9611732570366540165913966592968750000000⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem leaf16_checked : leaf16.checked = true := by decide +kernel
end JaegerLP

namespace JaegerLP
open JaegerMatrix JaegerCounting JaegerPairs
def leaf17 : Leaf := ⟨[(5593644661284419661073860356169702391683593750, .marg false false 1), (5147728262961484519647424688158562288640625000, .marg false true 1), (134381790447901323309283420822477997596812500000, .zero false 1 1), (44577373266006003811067461712869149975554687500, .zero false 1 2), (43814444637982029647145529746863940850925781250, .zero false 2 1), (26856024188402555548445304626832332586360546875, .zero false 2 2), (7169438898799150377424368650672213399443750000, .zero false 2 3), (-7476918359988999965278274582457483406250000, .marg false true 3), (7006700370171554543725338321413335059617187500, .zero false 3 2), (750891174629899021374803141054740456054687500, .zero false 3 3), (-5607688769991749973958705936843112554687500, .marg false true 4), (-3738459179994499982639137291228741703125000, .marg false true 5), (-1869229589997249991319568645614370851562500, .marg false true 6), (1869229589997249991319568645614370851562500, .marg false true 8), (3738459179994499982639137291228741703125000, .marg false true 9), (5607688769991749973958705936843112554687500, .marg false true 10), (-20354052164414312404822860279728244140625000, .marg false false 11), (-12877133804425312439544585697270760734375000, .marg false true 11), (20354052164414312404822860279728244140625000, .zero false 11 11), (678948488892883461965712520764615724507246093750, .marg true false 0), (678111853942127450193063707471200337136772422610, .marg true true 0), (4854287862595760853677989914875095607429569222072, .zero true 0 2), (49163550232723807266080174185405466244726562500, .marg true false 1), (49845855592410680706354585903110546267556906530, .marg true true 1), (103932596017068333898610979199205131271123128322, .zero true 1 2), (4847246954165015869620502461460030894169869140625, .zero true 2 0), (102576507939573325956546227001176959252189777310, .zero true 2 1), (45208852609658938972272618023980281250000, .marg true false 3), (35505662500891429923107224173684862693556, .marg true true 3), (33906639457244204229204463517985210937500, .marg true false 4), (26629246875668572442330418130263647020167, .marg true true 4), (24219028183745860163717473941418007812500, .marg true false 5), (19020890625477551744521727235902605014405, .marg true true 5), (16146018789163906775811649294278671875000, .marg true false 6), (12680593750318367829681151490601736676270, .marg true true 6), (9687611273498344065486989576567203125000, .marg true false 7), (7608356250191020697808690894361042005762, .marg true true 7), (4843805636749172032743494788283601562500, .marg true false 8), (3804178125095510348904345447180521002881, .marg true true 8), (1614601878916390677581164929427867187500, .marg true false 9), (1268059375031836782968115149060173667627, .marg true true 9), (12877133804425312439544585697270760734375000, .moment false 0 0), (1869229589997249991319568645614370851562500, .moment false 0 1), (-20354052164414312404822860279728244140625000, .moment false 1 1), (20354052164414312404822860279728244140625000, .moment false 1 2), (-20354052164414312404822860279728244140625000, .moment false 1 3), (20354052164414312404822860279728244140625000, .moment false 1 4), (-20354052164414312404822860279728244140625000, .moment false 1 5), (20354052164414312404822860279728244140625000, .moment false 1 6), (-20354052164414312404822860279728244140625000, .moment false 1 7), (20354052164414312404822860279728244140625000, .moment false 1 8), (365591038562467833574886985641927523070312500, .moment false 1 9), (20354052164414312404822860279728244140625000, .moment false 2 1), (-20354052164414312404822860279728244140625000, .moment false 2 2), (20354052164414312404822860279728244140625000, .moment false 2 3), (-20354052164414312404822860279728244140625000, .moment false 2 4), (20354052164414312404822860279728244140625000, .moment false 2 5), (-20354052164414312404822860279728244140625000, .moment false 2 6), (20354052164414312404822860279728244140625000, .moment false 2 7), (-20354052164414312404822860279728244140625000, .moment false 2 8), (-20354052164414312404822860279728244140625000, .moment false 3 1), (20354052164414312404822860279728244140625000, .moment false 3 2), (-20354052164414312404822860279728244140625000, .moment false 3 3), (20354052164414312404822860279728244140625000, .moment false 3 4), (-20354052164414312404822860279728244140625000, .moment false 3 5), (20354052164414312404822860279728244140625000, .moment false 3 6), (-15309549556514933759531095259844439453125000, .moment false 3 7), (17624634837397807372349426265650062500000000, .moment false 3 8), (20354052164414312404822860279728244140625000, .moment false 4 1), (-20354052164414312404822860279728244140625000, .moment false 4 2), (20354052164414312404822860279728244140625000, .moment false 4 3), (-20354052164414312404822860279728244140625000, .moment false 4 4), (20360261841855647253729141780057672070312500, .moment false 4 5), (-20391310229062321498260549281704811718750000, .moment false 4 6), (5545108399055015190389962874722882031250000, .moment false 4 7), (-20354052164414312404822860279728244140625000, .moment false 5 1), (20354052164414312404822860279728244140625000, .moment false 5 2), (-20354052164414312404822860279728244140625000, .moment false 5 3), (20354052164414312404822860279728244140625000, .moment false 5 4), (-20385100551620986649354267781375383789062500, .moment false 5 5), (20540342487654357872011305289611082031250000, .moment false 5 6), (20354052164414312404822860279728244140625000, .moment false 6 1), (-20354052164414312404822860279728244140625000, .moment false 6 2), (20354052164414312404822860279728244140625000, .moment false 6 3), (-20354052164414312404822860279728244140625000, .moment false 6 4), (20447197326034335138417082784669663085937500, .moment false 6 5), (-20354052164414312404822860279728244140625000, .moment false 7 1), (20354052164414312404822860279728244140625000, .moment false 7 2), (-15774300407413443765634481841543101074218750, .moment false 7 3), (6697508517272353988644386087973988671875000, .moment false 7 4), (20354052164414312404822860279728244140625000, .moment false 8 1), (-20354052164414312404822860279728244140625000, .moment false 8 2), (18839641698719176490395468813691951660156250, .moment false 8 3), (359736211360201043899202514706438830684765625, .moment false 9 1), (-1268059375031836782968115149060173667627, .moment true 0 2), (325704072092514586128943275511858886718750, .moment true 1 6), (64282051464512144621549418392053710937500, .moment true 1 7), (-6894923133545043997535858557924606054687500, .moment true 1 8), (-295962667026515340545963394084599379129687500, .moment true 1 9), (-1614601878916390677581164929427867187500, .moment true 2 0), (-651408144185029172257886551023717773437500, .moment true 2 6), (-128564102929024289243098836784107421875000, .moment true 2 7), (13789846267090087995071717115849212109375000, .moment true 2 8), (151931327665253640340590520029599663964843750, .moment true 2 9), (977112216277543758386829826535576660156250, .moment true 3 6), (192846154393536433864648255176161132812500, .moment true 3 7), (-382761958168014714493174757132325000000000, .moment true 4 6), (4182584626826889761277639061875351562500000, .moment true 5 5), (383651060794269127068659780678712011718750, .moment true 6 1), (-767302121588538254137319561357424023437500, .moment true 6 2), (1150953182382807381205979342036136035156250, .moment true 6 3), (-649128116677677442884795309292103906250000, .moment true 6 4), (-163306121610194566834735954809081738281250, .moment true 7 1), (326612243220389133669471909618163476562500, .moment true 7 2), (-489918364830583700504207864427245214843750, .moment true 7 3), (-5874878279132602457449808755216687500000000, .moment true 8 1), (11749756558265204914899617510433375000000000, .moment true 8 2), (-297095370899656574712496656696803812277343750, .moment true 9 1), (162802055709570565673003127773891015625000000, .moment true 9 2)], [(.direct, q57), (.inverse, q58), (.trans, q59), (.invTrans, q60)], [⟨.direct, 11, false, 1, -65906479226418160814080954978695122882812500000⟩]⟩
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem leaf17_checked : leaf17.checked = true := by decide +kernel
end JaegerLP

namespace JaegerLP
open JaegerMatrix JaegerPairs JaegerCounting
theorem leaf0_scores : ∀ z ∈ leaf0.scores, passes z.2 = true := by
  intro z hz
  simp only [leaf0, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact score0_ok
  · exact score1_ok
  · exact score2_ok
  · exact score3_ok
theorem leaf1_scores : ∀ z ∈ leaf1.scores, passes z.2 = true := by
  intro z hz
  simp only [leaf1, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact score4_ok
  · exact score5_ok
  · exact score6_ok
  · exact score7_ok
theorem leaf2_scores : ∀ z ∈ leaf2.scores, passes z.2 = true := by
  intro z hz
  simp only [leaf2, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact score8_ok
  · exact score9_ok
  · exact score10_ok
  · exact score11_ok
theorem leaf3_scores : ∀ z ∈ leaf3.scores, passes z.2 = true := by
  intro z hz
  simp only [leaf3, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact score12_ok
  · exact score13_ok
  · exact score14_ok
  · exact score15_ok
theorem leaf4_scores : ∀ z ∈ leaf4.scores, passes z.2 = true := by
  intro z hz
  simp only [leaf4, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact score16_ok
  · exact score17_ok
  · exact score18_ok
  · exact score19_ok
theorem leaf5_scores : ∀ z ∈ leaf5.scores, passes z.2 = true := by
  intro z hz
  simp only [leaf5, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact score13_ok
  · exact score12_ok
  · exact score15_ok
  · exact score14_ok
theorem leaf6_scores : ∀ z ∈ leaf6.scores, passes z.2 = true := by
  intro z hz
  simp only [leaf6, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact score20_ok
  · exact score21_ok
  · exact score22_ok
  · exact score23_ok
theorem leaf7_scores : ∀ z ∈ leaf7.scores, passes z.2 = true := by
  intro z hz
  simp only [leaf7, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact score24_ok
  · exact score25_ok
  · exact score26_ok
  · exact score27_ok
theorem leaf8_scores : ∀ z ∈ leaf8.scores, passes z.2 = true := by
  intro z hz
  simp only [leaf8, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact score28_ok
  · exact score29_ok
  · exact score30_ok
  · exact score31_ok
theorem leaf9_scores : ∀ z ∈ leaf9.scores, passes z.2 = true := by
  intro z hz
  simp only [leaf9, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact score32_ok
  · exact score33_ok
  · exact score34_ok
  · exact score35_ok
theorem leaf10_scores : ∀ z ∈ leaf10.scores, passes z.2 = true := by
  intro z hz
  simp only [leaf10, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact score36_ok
  · exact score37_ok
  · exact score38_ok
  · exact score39_ok
theorem leaf11_scores : ∀ z ∈ leaf11.scores, passes z.2 = true := by
  intro z hz
  simp only [leaf11, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact score36_ok
  · exact score37_ok
  · exact score38_ok
  · exact score40_ok
theorem leaf12_scores : ∀ z ∈ leaf12.scores, passes z.2 = true := by
  intro z hz
  simp only [leaf12, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact score29_ok
  · exact score28_ok
  · exact score31_ok
  · exact score30_ok
theorem leaf13_scores : ∀ z ∈ leaf13.scores, passes z.2 = true := by
  intro z hz
  simp only [leaf13, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact score41_ok
  · exact score42_ok
  · exact score43_ok
  · exact score44_ok
theorem leaf14_scores : ∀ z ∈ leaf14.scores, passes z.2 = true := by
  intro z hz
  simp only [leaf14, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact score45_ok
  · exact score46_ok
  · exact score47_ok
  · exact score48_ok
theorem leaf15_scores : ∀ z ∈ leaf15.scores, passes z.2 = true := by
  intro z hz
  simp only [leaf15, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact score49_ok
  · exact score50_ok
  · exact score51_ok
  · exact score52_ok
theorem leaf16_scores : ∀ z ∈ leaf16.scores, passes z.2 = true := by
  intro z hz
  simp only [leaf16, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact score53_ok
  · exact score54_ok
  · exact score55_ok
  · exact score56_ok
theorem leaf17_scores : ∀ z ∈ leaf17.scores, passes z.2 = true := by
  intro z hz
  simp only [leaf17, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact score57_ok
  · exact score58_ok
  · exact score59_ok
  · exact score60_ok
private theorem impossible_tree (w v : Table) (multiple : ∀ o k, 4 ∣ cellOf w v o 1 k)
    (exclude : ∀ l : Leaf, l.checked = true → (∀ z ∈ l.scores, passes z.2 = true) →
      (∀ b ∈ l.limits, b.holds w v) → False) : False := by
  by_cases h0 : cellOf w v .trans 1 11 ≤ 4*0
  · by_cases h1 : cellOf w v .trans 1 10 ≤ 4*0
    · by_cases h2 : cellOf w v .invTrans 1 11 ≤ 4*0
      · by_cases h3 : cellOf w v .invTrans 1 10 ≤ 4*0
        · by_cases h4 : cellOf w v .invTrans 1 9 ≤ 4*0
          · by_cases h5 : cellOf w v .trans 1 9 ≤ 4*0
            · by_cases h6 : cellOf w v .trans 1 8 ≤ 4*0
              · by_cases h7 : cellOf w v .invTrans 1 8 ≤ 4*0
                · apply exclude leaf0 leaf0_checked leaf0_scores
                  intro b hb
                  simp only [leaf0, List.mem_cons, List.not_mem_nil, or_false] at hb
                  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                  · exact h7
                  · exact h4
                  · exact h3
                  · exact h2
                  · exact h6
                  · exact h5
                  · exact h1
                  · exact h0
                · have g7 : 4*1 ≤ cellOf w v .invTrans 1 8 := by
                    obtain ⟨m,hm⟩ := multiple .invTrans 8
                    omega
                  apply exclude leaf1 leaf1_checked leaf1_scores
                  intro b hb
                  simp only [leaf1, List.mem_cons, List.not_mem_nil, or_false] at hb
                  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                  · exact g7
                  · exact h4
                  · exact h3
                  · exact h2
                  · exact h6
                  · exact h5
                  · exact h1
                  · exact h0
              · have g6 : 4*1 ≤ cellOf w v .trans 1 8 := by
                  obtain ⟨m,hm⟩ := multiple .trans 8
                  omega
                apply exclude leaf2 leaf2_checked leaf2_scores
                intro b hb
                simp only [leaf2, List.mem_cons, List.not_mem_nil, or_false] at hb
                rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl
                · exact h4
                · exact h3
                · exact h2
                · exact g6
                · exact h5
                · exact h1
                · exact h0
            · have g5 : 4*1 ≤ cellOf w v .trans 1 9 := by
                obtain ⟨m,hm⟩ := multiple .trans 9
                omega
              by_cases h8 : cellOf w v .invTrans 1 8 ≤ 4*0
              · apply exclude leaf3 leaf3_checked leaf3_scores
                intro b hb
                simp only [leaf3, List.mem_cons, List.not_mem_nil, or_false] at hb
                rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl
                · exact h8
                · exact h4
                · exact h3
                · exact h2
                · exact g5
                · exact h1
                · exact h0
              · have g8 : 4*1 ≤ cellOf w v .invTrans 1 8 := by
                  obtain ⟨m,hm⟩ := multiple .invTrans 8
                  omega
                apply exclude leaf4 leaf4_checked leaf4_scores
                intro b hb
                simp only [leaf4, List.mem_cons, List.not_mem_nil, or_false] at hb
                rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl
                · exact g8
                · exact h4
                · exact h3
                · exact h2
                · exact g5
                · exact h1
                · exact h0
          · have g4 : 4*1 ≤ cellOf w v .invTrans 1 9 := by
              obtain ⟨m,hm⟩ := multiple .invTrans 9
              omega
            by_cases h9 : cellOf w v .trans 1 9 ≤ 4*0
            · by_cases h10 : cellOf w v .trans 1 8 ≤ 4*0
              · apply exclude leaf5 leaf5_checked leaf5_scores
                intro b hb
                simp only [leaf5, List.mem_cons, List.not_mem_nil, or_false] at hb
                rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl
                · exact g4
                · exact h3
                · exact h2
                · exact h10
                · exact h9
                · exact h1
                · exact h0
              · have g10 : 4*1 ≤ cellOf w v .trans 1 8 := by
                  obtain ⟨m,hm⟩ := multiple .trans 8
                  omega
                apply exclude leaf6 leaf6_checked leaf6_scores
                intro b hb
                simp only [leaf6, List.mem_cons, List.not_mem_nil, or_false] at hb
                rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl
                · exact g4
                · exact h3
                · exact h2
                · exact g10
                · exact h9
                · exact h1
                · exact h0
            · have g9 : 4*1 ≤ cellOf w v .trans 1 9 := by
                obtain ⟨m,hm⟩ := multiple .trans 9
                omega
              apply exclude leaf7 leaf7_checked leaf7_scores
              intro b hb
              simp only [leaf7, List.mem_cons, List.not_mem_nil, or_false] at hb
              rcases hb with rfl|rfl|rfl|rfl|rfl|rfl
              · exact g4
              · exact h3
              · exact h2
              · exact g9
              · exact h1
              · exact h0
        · have g3 : 4*1 ≤ cellOf w v .invTrans 1 10 := by
            obtain ⟨m,hm⟩ := multiple .invTrans 10
            omega
          by_cases h11 : cellOf w v .direct 1 5 ≤ 4*0
          · by_cases h12 : cellOf w v .trans 1 9 ≤ 4*0
            · apply exclude leaf8 leaf8_checked leaf8_scores
              intro b hb
              simp only [leaf8, List.mem_cons, List.not_mem_nil, or_false] at hb
              rcases hb with rfl|rfl|rfl|rfl|rfl
              · exact g3
              · exact h2
              · exact h12
              · exact h1
              · exact h0
            · have g12 : 4*1 ≤ cellOf w v .trans 1 9 := by
                obtain ⟨m,hm⟩ := multiple .trans 9
                omega
              apply exclude leaf9 leaf9_checked leaf9_scores
              intro b hb
              simp only [leaf9, List.mem_cons, List.not_mem_nil, or_false] at hb
              rcases hb with rfl|rfl|rfl|rfl|rfl|rfl
              · exact h11
              · exact g3
              · exact h2
              · exact g12
              · exact h1
              · exact h0
          · have g11 : 4*1 ≤ cellOf w v .direct 1 5 := by
              obtain ⟨m,hm⟩ := multiple .direct 5
              omega
            apply exclude leaf10 leaf10_checked leaf10_scores
            intro b hb
            simp only [leaf10, List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl|rfl|rfl|rfl|rfl
            · exact g11
            · exact g3
            · exact h2
            · exact h1
            · exact h0
      · have g2 : 4*1 ≤ cellOf w v .invTrans 1 11 := by
          obtain ⟨m,hm⟩ := multiple .invTrans 11
          omega
        apply exclude leaf11 leaf11_checked leaf11_scores
        intro b hb
        simp only [leaf11, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl|rfl|rfl
        · exact g2
        · exact h1
        · exact h0
    · have g1 : 4*1 ≤ cellOf w v .trans 1 10 := by
        obtain ⟨m,hm⟩ := multiple .trans 10
        omega
      by_cases h13 : cellOf w v .invTrans 1 11 ≤ 4*0
      · by_cases h14 : cellOf w v .invTrans 1 10 ≤ 4*0
        · by_cases h15 : cellOf w v .invTrans 1 9 ≤ 4*0
          · apply exclude leaf12 leaf12_checked leaf12_scores
            intro b hb
            simp only [leaf12, List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl|rfl|rfl|rfl|rfl
            · exact h15
            · exact h14
            · exact h13
            · exact g1
            · exact h0
          · have g15 : 4*1 ≤ cellOf w v .invTrans 1 9 := by
              obtain ⟨m,hm⟩ := multiple .invTrans 9
              omega
            apply exclude leaf13 leaf13_checked leaf13_scores
            intro b hb
            simp only [leaf13, List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl|rfl|rfl|rfl|rfl
            · exact g15
            · exact h14
            · exact h13
            · exact g1
            · exact h0
        · have g14 : 4*1 ≤ cellOf w v .invTrans 1 10 := by
            obtain ⟨m,hm⟩ := multiple .invTrans 10
            omega
          apply exclude leaf14 leaf14_checked leaf14_scores
          intro b hb
          simp only [leaf14, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl|rfl|rfl|rfl
          · exact g14
          · exact h13
          · exact g1
          · exact h0
      · have g13 : 4*1 ≤ cellOf w v .invTrans 1 11 := by
          obtain ⟨m,hm⟩ := multiple .invTrans 11
          omega
        apply exclude leaf15 leaf15_checked leaf15_scores
        intro b hb
        simp only [leaf15, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl|rfl|rfl
        · exact g13
        · exact g1
        · exact h0
  · have g0 : 4*1 ≤ cellOf w v .trans 1 11 := by
      obtain ⟨m,hm⟩ := multiple .trans 11
      omega
    by_cases h16 : cellOf w v .direct 1 11 ≤ 4*0
    · apply exclude leaf16 leaf16_checked leaf16_scores
      intro b hb
      simp only [leaf16, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl|rfl
      · exact h16
      · exact g0
    · have g16 : 4*1 ≤ cellOf w v .direct 1 11 := by
        obtain ⟨m,hm⟩ := multiple .direct 11
        omega
      apply exclude leaf17 leaf17_checked leaf17_scores
      intro b hb
      simp only [leaf17, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl
      exact g16

theorem f5_eleven (A : Mat 11) (ha : IsUnit A.det) : Witness A := by
  classical
  by_contra no
  exact impossible_tree (W A) (V A) (column_multiple A ha) (leaf_impossible A ha no (all_dense A ha no))
end JaegerLP

namespace JaegerMatrix
/-- Every invertible matrix of dimension at most eleven over the five-element field admits a nowhere-zero input and output. -/
theorem f5_through_eleven (n : ℕ) (hn : n ≤ 11) : Good n := by
  by_cases h : n ≤ 10
  · exact f5_through_ten n h
  obtain rfl : n = 11 := by omega
  exact JaegerLP.f5_eleven
end JaegerMatrix

theorem OMA.solution : OMA.R_opg_a_nowhere_zero_point_in_a_linear_mapping_R1_H1_R1_H2_R1.H1 := by
  intro n _ hn
  exact JaegerMatrix.f5_through_eleven n hn
