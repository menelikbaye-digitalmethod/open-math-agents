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
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Module

-- Credit: @menelikbaye-digitalmethod

namespace JaegerFieldCounting
open Finset
abbrev Table := ℕ × ℕ → ℕ
def grid (n : ℕ) := (range (n+1)) ×ˢ (range (n+1))

inductive Rule where
  | marg (dual flip : Bool) (k : ℕ)
  | zero (dual : Bool) (i j : ℕ)
  | moment (reverse : Bool) (s t : ℕ)
  deriving DecidableEq, Repr

def extCount (n k w : ℕ) : ℕ := if w ≤ k then (n-w).choose (k-w) else 0
def coef (q n : ℕ) (r : Rule) (b : Bool) (w : ℕ × ℕ) : ℤ :=
  match r with
  | .marg d flip k => if b = d ∧ (if flip then w.2 else w.1) = k then 1 else 0
  | .zero d i j => if b = d ∧ w = (i,j) then 1 else 0
  | .moment d s t =>
    if b = d then ↑((n-w.1).choose s * (n-w.2).choose t)
    else -(↑(q^(n-(s+t)) * (extCount n s w.1 * extCount n t w.2)) : ℤ)
def rhs (q n : ℕ) : Rule → ℤ
  | .marg _ _ k => ↑(n.choose k * (q-1)^k)
  | _ => 0

def eval (n : ℕ) (f : Bool → ℕ × ℕ → ℤ) (W V : Table) : ℤ :=
  (∑ p ∈ grid n, f false p * ↑(W p)) + ∑ p ∈ grid n, f true p * ↑(V p)
def Valid (q n : ℕ) (W V : Table) (r : Rule) := eval n (coef q n r) W V = rhs q n r
abbrev Certificate := List (ℤ × Rule)
def combined (q n : ℕ) : Certificate → Bool → ℕ × ℕ → ℤ
  | [],_,_ => 0
  | (a,r)::rs,b,p => a * coef q n r b p + combined q n rs b p
def total (q n : ℕ) : Certificate → ℤ
  | [] => 0
  | (a,r)::rs => a * rhs q n r + total q n rs

theorem sum_valid {q n : ℕ} (W V : Table) (c : Certificate)
    (h : ∀ z ∈ c, Valid q n W V z.2) : eval n (combined q n c) W V = total q n c := by
  induction c with
  | nil => simp [eval,combined,total]
  | cons z c ih =>
    obtain ⟨a,r⟩ := z
    have hr := h (a,r) (List.mem_cons_self ..)
    have hi := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    change eval n (coef q n r) W V = rhs q n r at hr
    simp only [eval] at hi hr ⊢
    simp only [combined,total,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
    linear_combination a*hr + hi

def check (q n : ℕ) (c : Certificate) : Bool :=
  decide (total q n c < 0) && decide (∀ p ∈ grid n,
    0 ≤ combined q n c false p ∧ 0 ≤ combined q n c true p)

theorem impossible {q n : ℕ} (W V : Table) (c : Certificate) (hc : check q n c = true)
    (h : ∀ z ∈ c, Valid q n W V z.2) : False := by
  obtain ⟨bad,pos⟩ := Bool.and_eq_true_iff.mp hc
  have neg : total q n c < 0 := of_decide_eq_true bad
  have positive (p) (hp : p ∈ grid n) :
      0 ≤ combined q n c false p ∧ 0 ≤ combined q n c true p := by
    exact (of_decide_eq_true pos) p hp
  have hn : 0 ≤ eval n (combined q n c) W V := by
    exact add_nonneg
      (sum_nonneg fun p hp => mul_nonneg (positive p hp).1 (Int.natCast_nonneg _))
      (sum_nonneg fun p hp => mul_nonneg (positive p hp).2 (Int.natCast_nonneg _))
  rw [sum_valid W V c h] at hn
  exact (not_lt_of_ge hn) neg

end JaegerFieldCounting

namespace JaegerFieldCounting

def allowed (q n : ℕ) : Rule → Bool
  | .marg _ _ _ => true
  | .moment _ s t => decide (s + t ≤ n)
  | .zero d i j => decide (¬ (i = 0 ↔ j = 0) ∨ (d = false ∧
      (i = n ∧ j = n ∨ 0 < i + j ∧ i + j < q ∨ i + j ≤ q ∧ i + j < i * j ∨
       2 < i ∧ 2 < j ∧ i + j ≤ q + 1)) ∨ d = true ∧ ((i = 2 ∧ j = 1) ∨ (i = 1 ∧ j = 2)))

def verified (q n : ℕ) (c : Certificate) : Bool := check q n c && c.all (fun z => allowed q n z.2)

end JaegerFieldCounting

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

namespace JaegerFieldMatrix
open JaegerFieldCounting JaegerMoment Finset Matrix
variable {q : ℕ} [Fact q.Prime]
abbrev Mat (q n : ℕ) := Matrix (Fin n) (Fin n) (ZMod q)
abbrev W {n} (A : Mat q n) := weightTable (graphWord A)
abbrev V {n} (A : Mat q n) := weightTable (dualWord A)
abbrev Witness {n} (A : Mat q n) :=
  ∃ x y, (∀ k, x k ≠ 0) ∧ (∀ k, y k ≠ 0) ∧ A.mulVec x = y
abbrev Good (q n : ℕ) [Fact q.Prime] := ∀ A : Mat q n, IsUnit A.det → Witness A

private theorem weighted_indicator (P : Prop) [Decidable P] (x : ℕ) :
    ((if P then 1 else 0) : ℤ) * (x : ℤ) = ↑(x * (if P then 1 else 0 : ℕ)) := by
  by_cases h : P <;> simp [h]

theorem marg_valid {n} (A : Mat q n) (ha : IsUnit A.det) (d f : Bool) (k : ℕ) :
    Valid q n (W A) (V A) (.marg d f k) := by
  have h := four_matrix_marginals A ha k
  simp only [Fintype.card_fin,ZMod.card] at h
  obtain ⟨h0,h1,h2,h3⟩ := h
  simp [marginal,weightPairs,mul_ite] at h0 h1 h2 h3
  cases d <;> cases f <;>
    simp [Valid,eval,coef,rhs,grid] <;>
    first | exact_mod_cast h0 | exact_mod_cast h1 | exact_mod_cast h2 | exact_mod_cast h3

private theorem moment_nat {n s t} (W V : Table)
    (h : (∑ p ∈ grid n, W p * ((n-p.1).choose s * (n-p.2).choose t)) =
      q^(n-(s+t)) * ∑ p ∈ grid n, V p * (extCount n s p.1 * extCount n t p.2)) :
    (∑ p ∈ grid n, (↑((n-p.1).choose s * (n-p.2).choose t) : ℤ) * ↑(W p)) +
    (∑ p ∈ grid n, -(↑(q^(n-(s+t))*(extCount n s p.1 * extCount n t p.2)) : ℤ) * ↑(V p)) = 0 := by
  rw [Finset.mul_sum] at h
  have hc := congrArg (fun a : ℕ => (a : ℤ)) h
  push_cast at hc ⊢
  simp only [neg_mul,Finset.sum_neg_distrib]
  rw [← sub_eq_add_neg,sub_eq_zero]
  convert hc using 1 <;> apply Finset.sum_congr rfl <;> intro p _ <;> ring

theorem moment_valid {n} (A : Mat q n) (d : Bool) (s t : ℕ) (hst : s+t ≤ n) :
    Valid q n (W A) (V A) (.moment d s t) := by
  have hst' : s+t ≤ Fintype.card (Fin n) := by simpa using hst
  cases d with
  | false =>
    have h := matrix_table_moments A s t hst'
    simp only [Fintype.card_fin,ZMod.card] at h
    have got := moment_nat (q:=q) (n:=n) (s:=s) (t:=t) (W A) (V A)
      (by simpa only [grid,weightPairs,Fintype.card_fin,extCount,extensions] using h)
    simpa only [Valid,eval,coef,rhs,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] using got
  | true =>
    have h := dual_matrix_table_moments A s t hst'
    simp only [Fintype.card_fin,ZMod.card] at h
    have got := moment_nat (q:=q) (n:=n) (s:=s) (t:=t) (V A) (W A)
      (by simpa only [grid,weightPairs,Fintype.card_fin,extCount,extensions] using h)
    rw [add_comm] at got
    simpa only [Valid,eval,coef,rhs,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] using got

theorem zero_valid {n} (A : Mat q n) (d : Bool) (i j : ℕ)
    (h : (if d then V A else W A) (i,j) = 0) :
    Valid q n (W A) (V A) (.zero d i j) := by
  have hz (T : Table) (ht : T (i,j) = 0) :
      ∑ p ∈ grid n, ((if p = (i,j) then 1 else 0 : ℤ) * ↑(T p)) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    by_cases hp : p = (i,j) <;> simp [hp,ht]
  cases d <;> simpa [Valid,eval,coef,rhs] using hz _ h

end JaegerFieldMatrix

namespace JaegerFieldMatrix
open JaegerFieldCounting JaegerMoment Finset Matrix
variable {q : ℕ} [Fact q.Prime]

private theorem empty_cell {I T : Type*} [Fintype I] [Fintype T]
    (f : T → I ⊕ I → (ZMod q)) (p : ℕ × ℕ) (h : ∀ x, blockWeights (f x) ≠ p) :
    weightTable f p = 0 := by
  classical
  simp [weightTable,h]

private theorem support_zero {I : Type*} [Fintype I] (v : I → (ZMod q)) :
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

private theorem axes_of_iff {I T : Type*} [Fintype I] [Fintype T] (f g : T → I → (ZMod q))
    (h : ∀ x, f x = 0 ↔ g x = 0) (i j : ℕ) (mismatch : ¬ (i=0 ↔ j=0)) :
    weightTable (fun x => Sum.elim (f x) (g x)) (i,j) = 0 := by
  apply empty_cell
  intro x eqn
  apply mismatch
  change ((supportPositions (f x)).card,(supportPositions (g x)).card) = (i,j) at eqn
  rw [← (Prod.mk.inj eqn).1,← (Prod.mk.inj eqn).2,support_zero,support_zero]
  exact h x

theorem axes {n} (A : Mat q n) (ha : IsUnit A.det) (d : Bool) (i j : ℕ)
    (h : ¬ (i=0 ↔ j=0)) : Valid q n (W A) (V A) (.zero d i j) := by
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

theorem full {n} (A : Mat q n) (no : ¬ Witness A) : Valid q n (W A) (V A) (.zero false n n) := by
  apply zero_valid
  exact Nat.eq_zero_of_not_pos (fun h => no ((full_cell_positive_iff A).mp (by simpa using h)))

theorem sparse {n} (A : Mat q n) (ha : IsUnit A.det) (no : ¬ Witness A)
    (smaller : ∀ m < n, Good q m) (i j : ℕ) (pos : 0 < i+j) (low : i+j<q) :
    Valid q n (W A) (V A) (.zero false i j) := by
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
    change (supportPositions x).card + (supportPositions (A.mulVec x)).card < Fintype.card (ZMod q)
    simpa only [hx,hy,ZMod.card] using low

theorem collision {n} (A : Mat q n) (ha : IsUnit A.det) (no : ¬ Witness A)
    (smaller : ∀ m < n, Good q m) (i j : ℕ) (low : i+j ≤ q) (wide : i+j < i*j) :
    Valid q n (W A) (V A) (.zero false i j) := by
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

end JaegerFieldMatrix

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

namespace JaegerFieldMatrix
open JaegerMoment JaegerFieldCounting Finset Matrix
variable {q : ℕ} [Fact q.Prime]

private theorem dot_support {n} (u x : Fin n → (ZMod q)) :
    u ⬝ᵥ x = ∑ k ∈ supportPositions u, u k*x k := by
  classical
  symm
  apply Finset.sum_subset (subset_univ _)
  intro k _ h
  have hz : u k = 0 := by simpa [supportPositions] using h
  simp [hz]

private theorem one_two (hq : 4 ≤ q) {n} (A B : Mat q n) (hab : A*B=1) (hba : B*A=1)
    (u : Fin n → (ZMod q)) (hu : (supportPositions u).card = 1)
    (hv : (supportPositions (A.vecMul u)).card = 2)
    (smaller : ∀ m < n, Good q m) : Witness A := by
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
      (by simpa only [ZMod.card] using hq) (smaller m (by omega))
    intro x
    have eqn := Matrix.dotProduct_mulVec u A x
    rw [dot_support u,hs,sum_singleton,dot_support (A.vecMul u),hp,sum_pair hij] at eqn
    rw [hk]
    field_simp [hr]
    linear_combination eqn

theorem dual_one_two (hq : 4 ≤ q) {n} (A : Mat q n) (ha : IsUnit A.det) (no : ¬ Witness A)
    (smaller : ∀ m < n, Good q m) (i j : ℕ) (shape : (i=2 ∧ j=1) ∨ (i=1 ∧ j=2)) :
    Valid q n (W A) (V A) (.zero true i j) := by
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
  · exact one_two hq A A⁻¹ hab hba y hy hz smaller
  · have restore : (A⁻¹).vecMul (A.vecMul y) = y := by
      rw [Matrix.vecMul_vecMul,hab,Matrix.vecMul_one]
    obtain ⟨v,w,hv,hw,he⟩ := one_two hq A⁻¹ A hba hab (A.vecMul y) hz (by rw [restore]; exact hy) smaller
    refine ⟨w,v,hw,hv,?_⟩
    rw [← he,Matrix.mulVec_mulVec,hab,Matrix.one_mulVec]

end JaegerFieldMatrix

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

namespace JaegerFieldMatrix
open JaegerFieldCounting JaegerMoment Finset Matrix
variable {q : ℕ} [Fact q.Prime]

theorem rectangle {n} (A : Mat q n) (ha : IsUnit A.det) (no : ¬ Witness A)
    (smaller : ∀ m < n, Good q m) (i j : ℕ) (left : 2 < i) (right : 2 < j) (few : i+j ≤ q+1) : Valid q n (W A) (V A) (.zero false i j) := by
  apply zero_valid
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hm
  have eqn := (Finset.mem_filter.mp hm).2
  change ((supportPositions x).card,(supportPositions (A.mulVec x)).card) = (i,j) at eqn
  obtain ⟨hx,hy⟩ := Prod.mk.inj eqn
  have cx : Fintype.card (JaegerMoving.Moving x) = i := by
    simpa [JaegerMoving.Moving,Fintype.card_subtype,supportPositions] using hx
  have cy : Fintype.card (JaegerMoving.Moving (A.mulVec x)) = j := by
    simpa [JaegerMoving.Moving,Fintype.card_subtype,supportPositions] using hy
  apply no
  exact JaegerRectangle.transfer_rectangle A A⁻¹ (Matrix.mul_nonsing_inv A ha) x
    (by omega) (by omega) (by simpa only [cx,cy,ZMod.card] using few) smaller

end JaegerFieldMatrix

namespace JaegerFieldMatrix
open JaegerFieldCounting
variable {q : ℕ} [Fact q.Prime]

theorem valid_of_allowed {n} (hq : 4 ≤ q) (A : Mat q n) (ha : IsUnit A.det) (no : ¬ Witness A)
    (smaller : ∀ m < n, Good q m) (r : Rule) (ok : allowed q n r = true) :
    Valid q n (W A) (V A) r := by
  cases r with
  | marg d f k => exact marg_valid A ha d f k
  | moment d s t => exact moment_valid A d s t (of_decide_eq_true ok)
  | zero d i j =>
    rcases of_decide_eq_true ok with h | ⟨rfl,h|h|h|h⟩ | ⟨rfl,h⟩
    · exact axes A ha d i j h
    · obtain ⟨rfl,rfl⟩ := h
      exact full A no
    · exact sparse A ha no smaller i j h.1 h.2
    · exact collision A ha no smaller i j h.1 h.2
    · exact rectangle A ha no smaller i j h.1 h.2.1 h.2.2
    · exact dual_one_two hq A ha no smaller i j h

theorem good_of_verified {n} (hq : 4 ≤ q) (small : ∀ m < n, Good q m) (c : Certificate)
    (verifiedRows : verified q n c = true) : Good q n := by
  intro A ha
  by_contra no
  obtain ⟨h,hs⟩ := Bool.and_eq_true_iff.mp verifiedRows
  apply impossible (W A) (V A) c h
  intro z hz
  exact valid_of_allowed hq A ha no small z.2 (List.all_eq_true.mp hs z hz)

end JaegerFieldMatrix

namespace JaegerOrder11
open JaegerFieldCounting
def cert1 : Certificate := [
  (-1, .marg false false 1),
  (1, .zero false 1 0),
  (1, .zero false 1 1)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checked1 : verified 11 1 cert1 = true := by decide +kernel

end JaegerOrder11

namespace JaegerOrder11
open JaegerFieldCounting
def cert2 : Certificate := [
  (-1, .marg false false 2),
  (1, .zero false 2 0),
  (1, .zero false 2 1),
  (1, .zero false 2 2)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checked2 : verified 11 2 cert2 = true := by decide +kernel

end JaegerOrder11

namespace JaegerOrder11
open JaegerFieldCounting
def cert3 : Certificate := [
  (-1, .marg false false 3),
  (1, .zero false 3 0),
  (1, .zero false 3 1),
  (1, .zero false 3 2),
  (1, .zero false 3 3)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checked3 : verified 11 3 cert3 = true := by decide +kernel

end JaegerOrder11

namespace JaegerOrder11
open JaegerFieldCounting
def cert4 : Certificate := [
  (1, .zero false 0 4),
  (1, .zero false 1 4),
  (1, .zero false 2 4),
  (1, .zero false 3 4),
  (-1, .marg false true 4),
  (1, .zero false 4 4)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checked4 : verified 11 4 cert4 = true := by decide +kernel

end JaegerOrder11

namespace JaegerOrder11
open JaegerFieldCounting
def cert5 : Certificate := [
  (-1, .marg false false 5),
  (1, .zero false 5 0),
  (1, .zero false 5 1),
  (1, .zero false 5 2),
  (1, .zero false 5 3),
  (1, .zero false 5 4),
  (1, .zero false 5 5)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checked5 : verified 11 5 cert5 = true := by decide +kernel

end JaegerOrder11

namespace JaegerOrder11
open JaegerFieldCounting
def cert6 : Certificate := [
  (1, .zero false 0 4),
  (1, .zero false 1 4),
  (1, .zero false 2 4),
  (1, .zero false 3 4),
  (-1, .marg false true 4),
  (1, .zero false 4 4),
  (1, .zero false 5 4),
  (1, .zero false 6 4)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checked6 : verified 11 6 cert6 = true := by decide +kernel

end JaegerOrder11

namespace JaegerOrder11
open JaegerFieldCounting
def cert7 : Certificate := [
  (1, .zero false 0 3),
  (1, .zero false 1 3),
  (1, .zero false 2 3),
  (-1, .marg false true 3),
  (1, .zero false 3 3),
  (1, .zero false 4 3),
  (1, .zero false 5 3),
  (1, .zero false 6 3),
  (1, .zero false 7 3)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checked7 : verified 11 7 cert7 = true := by decide +kernel

end JaegerOrder11

namespace JaegerOrder11
open JaegerFieldCounting
def cert8 : Certificate := [
  (1, .zero false 0 2),
  (1, .zero false 1 2),
  (-1, .marg false true 2),
  (1, .zero false 2 2),
  (1, .zero false 3 2),
  (1, .zero false 4 2),
  (1, .zero false 5 2),
  (1, .zero false 6 2),
  (1, .zero false 7 2),
  (1, .zero false 8 2)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checked8 : verified 11 8 cert8 = true := by decide +kernel

end JaegerOrder11

namespace JaegerOrder11
open JaegerFieldCounting
def cert9 : Certificate := [
  (1, .zero false 0 1),
  (-1, .marg false true 1),
  (1, .zero false 1 1),
  (1, .zero false 2 1),
  (1, .zero false 3 1),
  (1, .zero false 4 1),
  (1, .zero false 5 1),
  (1, .zero false 6 1),
  (1, .zero false 7 1),
  (1, .zero false 8 1),
  (1, .zero false 9 1)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checked9 : verified 11 9 cert9 = true := by decide +kernel

end JaegerOrder11

namespace JaegerOrder11
open JaegerFieldCounting
def cert10 : Certificate := [
  (42649787906371082975173491600, .marg false false 0),
  (42646202450703479083629207600, .marg false true 0),
  (3592400505394425820437888, .zero false 1 0),
  (7851902196655240904331966906, .zero false 1 1),
  (3490315516120894316493943032, .zero false 1 2),
  (3014910584705715844868548101, .zero false 1 3),
  (2567357351362015664052839238, .zero false 1 4),
  (2125625468557472621353885635, .zero false 1 5),
  (1689516696748689379660153428, .zero false 1 6),
  (1258937954886925054573069329, .zero false 1 7),
  (833843730630106712213011314, .zero false 1 8),
  (414207910008841075664696523, .zero false 1 9),
  (1179441641387253234960, .marg false false 2),
  (533756750485192979472, .marg false true 2),
  (3490315516120894316493943032, .zero false 2 1),
  (35359420085651265461227552, .zero false 2 2),
  (13405549833585813544426968, .zero false 2 3),
  (9377579980749051043381500, .zero false 2 4),
  (6178062962532886993299368, .zero false 2 5),
  (3679859928222833358378648, .zero false 2 6),
  (1829783164372185253833420, .zero false 2 7),
  (606271962177365503581380, .zero false 2 8),
  (-228998246451800819580, .marg false false 3),
  (-732973915801894343256, .marg false true 3),
  (3014910584705715844868548101, .zero false 3 1),
  (13405549833585813544426968, .zero false 3 2),
  (296418908240486745664860, .zero false 3 3),
  (106990096223336311872432, .zero false 3 4),
  (38948517266075337755016, .zero false 3 5),
  (14157899648374741396956, .zero false 3 6),
  (4112832576890745558396, .zero false 3 7),
  (-406927756719812073888, .marg false false 4),
  (-769194204517938865752, .marg false true 4),
  (2567357351362015664052839238, .zero false 4 1),
  (9377579980749051043381500, .zero false 4 2),
  (106990096223336311872432, .zero false 4 3),
  (24433209251437523348448, .zero false 4 4),
  (4053109435560699706920, .zero false 4 5),
  (560356767470597544720, .zero false 4 6),
  (-305195817539859055416, .marg false false 5),
  (-525753043786019115468, .marg false true 5),
  (2125625468557472621353885635, .zero false 5 1),
  (6178062962532886993299368, .zero false 5 2),
  (38948517266075337755016, .zero false 5 3),
  (4053109435560699706920, .zero false 5 4),
  (-203463878359906036944, .marg false false 6),
  (-282311883054099365184, .marg false true 6),
  (1689516696748689379660153428, .zero false 6 1),
  (3679859928222833358378648, .zero false 6 2),
  (14157899648374741396956, .zero false 6 3),
  (560356767470597544720, .zero false 6 4),
  (-101731939179953018472, .marg false false 7),
  (-38870722322179614900, .marg false true 7),
  (1258937954886925054573069329, .zero false 7 1),
  (1829783164372185253833420, .zero false 7 2),
  (4112832576890745558396, .zero false 7 3),
  (204570438409740135384, .marg false true 8),
  (833843730630106712213011314, .zero false 8 1),
  (606271962177365503581380, .zero false 8 2),
  (101731939179953018472, .marg false false 9),
  (448011599141659885668, .marg false true 9),
  (414207910008841075664696523, .zero false 9 1),
  (-691452759873579635952, .marg false false 10),
  (-203463878359906036944, .marg false true 10),
  (894916638233485672896, .zero false 10 10),
  (14277383135433674780161597740, .zero true 0 2),
  (14277452426115570734536480140, .zero true 2 0),
  (243441160731919750284, .moment false 0 1),
  (-1499517686713698116604, .moment false 0 9),
  (101731939179953018472, .moment false 1 0),
  (-727119768564707109228, .moment false 1 1),
  (559322898895928545560, .moment false 1 2),
  (-391526029227149981892, .moment false 1 3),
  (223729159558371418224, .moment false 1 4),
  (-55932289889592854556, .moment false 1 5),
  (-111864579779185709112, .moment false 1 6),
  (559322898895928545560, .moment false 2 1),
  (-223729159558371418224, .moment false 2 2),
  (90566887141004326416, .moment false 2 4),
  (-69200269931178343776, .moment false 2 6),
  (-727809014281153108668, .moment false 2 7),
  (-391526029227149981892, .moment false 3 1),
  (99871704313025318856, .moment false 3 3),
  (-287725624330382466228, .moment false 3 5),
  (223729159558371418224, .moment false 4 1),
  (90566887141004326416, .moment false 4 2),
  (-55932289889592854556, .moment false 5 1),
  (-287725624330382466228, .moment false 5 3),
  (-111864579779185709112, .moment false 6 1),
  (-69200269931178343776, .moment false 6 2),
  (-727809014281153108668, .moment false 7 2),
  (-712123574259671129304, .moment false 9 0),
  (414201254066344214115004359, .moment true 1 9),
  (600376981413746159570948, .moment true 2 8),
  (600376981413746159570948, .moment true 8 2),
  (414201254066344214115004359, .moment true 9 1)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checked10 : verified 11 10 cert10 = true := by decide +kernel

end JaegerOrder11

namespace JaegerOrder11
open JaegerFieldCounting
def cert11 : Certificate := [
  (14123031290474470137741100, .marg false false 0),
  (14346424791000965749239350, .marg false true 0),
  (112702425592726112699970, .marg false false 1),
  (112681828333216724118805, .marg false true 1),
  (2207175241450449509776350, .zero false 1 1),
  (981888571140735131568068, .zero false 1 2),
  (844439651164991835245215, .zero false 1 3),
  (717776682438119726379210, .zero false 1 4),
  (593151845348161991071400, .zero false 1 5),
  (470540618941535093008420, .zero false 1 6),
  (349929772056551461495710, .zero false 1 7),
  (231308495026847977365110, .zero false 1 8),
  (114667849140590917314220, .zero false 1 9),
  (196307333653702977642, .marg false false 2),
  (197169097877453490402, .marg false true 2),
  (981733890735002732757188, .zero false 2 1),
  (14061770220676416566790, .zero false 2 2),
  (5446612791223502836905, .zero false 2 3),
  (4005365883474642861372, .zero false 2 4),
  (2789603750330223888138, .zero false 2 5),
  (1785926399255959377483, .zero false 2 6),
  (988824300910546159455, .zero false 2 7),
  (394400259647513158182, .zero false 2 8),
  (-41090158033029350, .marg false false 3),
  (-23913693467911530, .marg false true 3),
  (844307248100302417784815, .zero false 3 1),
  (5435263957107267054585, .zero false 3 2),
  (42886734770637966516, .zero false 3 3),
  (18694184754974733312, .zero false 3 4),
  (7965692834975789760, .zero false 3 5),
  (2838736620639575040, .zero false 3 6),
  (712510976033353728, .zero false 3 7),
  (-33171162250077475, .marg false false 4),
  (-19928077889926275, .marg false true 4),
  (717680532593523839890110, .zero false 4 1),
  (3997353396424985653947, .zero false 4 2),
  (16487467010151108972, .zero false 4 3),
  (5665701291181530984, .zero false 4 4),
  (1836918591973264800, .zero false 4 5),
  (386762652969997920, .zero false 4 6),
  (-25252166467125600, .marg false false 5),
  (-15942462311941020, .marg false true 5),
  (593086169224804145108900, .zero false 5 1),
  (2787186868990655156718, .zero false 5 2),
  (6783522614534562435, .zero false 5 3),
  (1836918591973264800, .zero false 5 4),
  (417130378328664000, .zero false 5 5),
  (-17333170684173725, .marg false false 6),
  (-11956846733955765, .marg false true 6),
  (470494908359678032218520, .zero false 6 1),
  (1786399267344135868413, .zero false 6 2),
  (2313327633776807340, .zero false 6 3),
  (386762652969997920, .zero false 6 4),
  (-9414174901221850, .marg false false 7),
  (-7971231155970510, .marg false true 7),
  (349897065347119254206385, .zero false 7 1),
  (990190364276389355475, .zero false 7 2),
  (554888279974523418, .zero false 7 3),
  (-1495179118269975, .marg false false 8),
  (-3985615577985255, .marg false true 8),
  (231285377031426015586310, .zero false 8 1),
  (395372266273209278427, .zero false 8 2),
  (6423816664681900, .marg false false 9),
  (114654451211425916737870, .zero false 9 1),
  (14342812447633775, .marg false false 10),
  (3985615577985255, .marg false true 10),
  (-7971231155970510, .marg false false 11),
  (-22261808230585650, .marg false true 11),
  (30233039386556160, .zero false 11 11),
  (5985950255784232641633660, .zero true 0 2),
  (5985383864896394578053060, .zero true 2 0),
  (3985615577985255, .moment false 0 1),
  (7918995782951875, .moment false 1 0),
  (-24588112614302160, .moment false 1 1),
  (18943185842048160, .moment false 1 2),
  (-13298259069794160, .moment false 1 3),
  (7653332297540160, .moment false 1 4),
  (-2008405525286160, .moment false 1 5),
  (-3636521246967840, .moment false 1 6),
  (9281448019221840, .moment false 1 7),
  (-14926374791475840, .moment false 1 8),
  (18943185842048160, .moment false 2 1),
  (-7653332297540160, .moment false 2 2),
  (2410086630343392, .moment false 2 4),
  (3547786959460128, .moment false 2 7),
  (-26270449343138385, .moment false 2 8),
  (-13298259069794160, .moment false 3 1),
  (4217651603100936, .moment false 3 3),
  (-5918260068594720, .moment false 3 5),
  (7653332297540160, .moment false 4 1),
  (2410086630343392, .moment false 4 2),
  (-2662028625231360, .moment false 4 4),
  (-2008405525286160, .moment false 5 1),
  (-5918260068594720, .moment false 5 3),
  (-3636521246967840, .moment false 6 1),
  (9281448019221840, .moment false 7 1),
  (3547786959460128, .moment false 7 2),
  (-14926374791475840, .moment false 8 1),
  (112702303024088410318510, .moment true 1 10),
  (196611327120835762707, .moment true 2 9),
  (140935401215820288, .moment true 3 8),
  (62124053186405133, .moment true 8 3),
  (197215547455727945562, .moment true 9 2),
  (112681680721354046686285, .moment true 10 1)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checked11 : verified 11 11 cert11 = true := by decide +kernel

end JaegerOrder11

namespace JaegerOrder11
open JaegerFieldCounting
def cert12 : Certificate := [
  (1752639124874950203804273596666238173896733560, .marg false false 0),
  (1802374991031446134814111397793303237496966120, .marg false true 0),
  (23330940746474726735224639108929461918028560, .marg false false 1),
  (23327901772201704657144472543128126553131836, .marg false true 1),
  (234456916149218421784209151254545240278452210, .zero false 1 1),
  (104189543696784358162348755313943459159283864, .zero false 1 2),
  (89403529498961394567244476258164294148167941, .zero false 1 3),
  (75874508446504998708787843365168582088499964, .zero false 1 4),
  (62604095390783646678162175803835315625923205, .zero false 1 5),
  (49587079497342954871516277816586747787699516, .zero false 1 6),
  (36820412508692517919235195995088605036553469, .zero false 1 7),
  (24301668135875325198420728133963341902071140, .zero false 1 8),
  (12028787684727349043397933234499482241359985, .zero false 1 9),
  (104175567690243391268946873856723977253017816, .zero false 2 1),
  (1586251112078351837620339410057478595939260, .zero false 2 2),
  (610454345762195030321051976979009886662602, .zero false 2 3),
  (448843033385924444030573381975224635359200, .zero false 2 4),
  (312702532692850359163890985525655000754956, .zero false 2 5),
  (200251975909314996264219735812932520980302, .zero false 2 6),
  (110884208065632651176740474220830161904630, .zero false 2 7),
  (44226124221408420117763571391023253859892, .zero false 2 8),
  (-573669987739918767809824573085911644, .marg false false 3),
  (-389780115813355126737310856189118240, .marg false true 3),
  (89390273002757533757256253527571320338085769, .zero false 3 1),
  (609956267582743794820418021738518200167274, .zero false 3 2),
  (1928391188202173232343788663686147604000, .zero false 3 3),
  (583885293578425631042621453092645581408, .zero false 3 4),
  (224051834904052200269557065300337786632, .zero false 3 5),
  (81454917914634953670328434861273842496, .zero false 3 6),
  (20996669874105073670488070487240959640, .zero false 3 7),
  (-481744287118857673971445442403996768, .marg false false 4),
  (-334097242125732965774837876733529920, .marg false true 4),
  (75862863887054164891625406299341376228116548, .zero false 4 1),
  (448432239585871083794025810401071506615160, .zero false 4 2),
  (536337776624061477420834482058864022368, .zero false 4 3),
  (67195919074170089843256124820115663552, .zero false 4 4),
  (10825345675732928342151650941533555000, .zero false 4 5),
  (2285237334442092959823808544538836544, .zero false 4 6),
  (-389818586497796580133066311722081892, .marg false false 5),
  (-278414368438110804812364897277941600, .marg false true 5),
  (62594260010091935760282240178785165173164265, .zero false 5 1),
  (312442421676745749136668429228099434098556, .zero false 5 2),
  (201466764350729227299208254059291546088, .zero false 5 3),
  (13004606869474618716483553780581876456, .zero false 5 4),
  (-297892885876735486294687181040167016, .marg false false 6),
  (-222731494750488643849891917822353280, .marg false true 6),
  (49579103237149653116956788239708553913946644, .zero false 6 1),
  (200087780798503527824065048679832729944790, .zero false 6 2),
  (69398226115492614716232452920564947168, .zero false 6 3),
  (2738070829245561089555113030574851392, .zero false 6 4),
  (-205967185255674392456308050358252140, .marg false false 7),
  (-167048621062866482887418938366764960, .marg false true 7),
  (36814390808373670729773953023503888228144369, .zero false 7 1),
  (110792553046223484688532526640308499481110, .zero false 7 2),
  (16751355860322559954257090930653320440, .zero false 7 3),
  (-114041484634613298617928919676337264, .marg false false 8),
  (-111365747375244321924945958911176640, .marg false true 8),
  (24297669883400188918914032811610053015794348, .zero false 8 1),
  (44188097123959492989374299466850142328684, .zero false 8 2),
  (-22115784013552204779549788994422388, .marg false false 9),
  (-55682873687622160962472979455588320, .marg false true 9),
  (12026826196904739605597541141793176401806909, .zero false 9 1),
  (69809916607508889058829341687492488, .marg false false 10),
  (161735617228569982897208472369407364, .marg false false 11),
  (55682873687622160962472979455588320, .marg false true 11),
  (-111365747375244321924945958911176640, .marg false false 12),
  (-253661317849631076735587603051322240, .marg false true 12),
  (365027065224875398660533561962498880, .zero false 12 12),
  (938628488875556069909846150192550224850219768, .zero true 0 2),
  (938609078790447374603233896206299959373280664, .zero true 2 0),
  (55682873687622160962472979455588320, .moment false 0 1),
  (91925700621061093838379130681914876, .moment false 1 0),
  (-307601108896231742663587210581458880, .moment false 1 1),
  (250175152567588086666640859200418880, .moment false 1 2),
  (-192749196238944430669694507819378880, .moment false 1 3),
  (135323239910300774672748156438338880, .moment false 1 4),
  (-67140983438807887394723435119970040, .moment false 1 5),
  (90126959923362216035039536719296640, .moment false 1 7),
  (-178898152187296471713966448912999584, .moment false 1 8),
  (247384339700845016925697746220187040, .moment false 1 9),
  (21947636435442547961067374453292427288990, .moment false 1 10),
  (250175152567588086666640859200418880, .moment false 2 1),
  (-135323239910300774672748156438338880, .moment false 2 2),
  (46738370148994271205481083034379328, .moment false 2 3),
  (-21512600285698462562156739874657680, .moment false 2 5),
  (-192749196238944430669694507819378880, .moment false 3 1),
  (46738370148994271205481083034379328, .moment false 3 2),
  (30377958658149097557844757374120452, .moment false 3 3),
  (-28035094334607847820416863427723152, .moment false 3 4),
  (52404693193799020962108089032224060, .moment false 3 6),
  (135323239910300774672748156438338880, .moment false 4 1),
  (-28035094334607847820416863427723152, .moment false 4 3),
  (-90681823189220560051081933279482732, .moment false 4 7),
  (-67140983438807887394723435119970040, .moment false 5 1),
  (-21512600285698462562156739874657680, .moment false 5 2),
  (33974691764561757750737826464844240, .moment false 5 5),
  (54426271295600217969837126916313412, .moment false 6 3),
  (90126959923362216035039536719296640, .moment false 7 1),
  (-133134963327045697213391728845359124, .moment false 7 4),
  (-178898152187296471713966448912999584, .moment false 8 1),
  (56604186850433516216413060754501856, .moment false 8 3),
  (247384339700845016925697746220187040, .moment false 9 1),
  (21980452418314177361782227444163224415078, .moment false 10 1),
  (11786556146490609931378660716966896830387035, .moment true 1 11),
  (10165560255511274832329204506061897808, .moment true 2 9),
  (21945880996460423615041519216823296375062, .moment true 2 10),
  (389110449526657606065202027551591120, .moment true 3 8),
  (62501852349716497313296051367630460, .moment true 5 7),
  (133257085912758392583812377310757780, .moment true 7 5),
  (281047910994011802379322547929360304, .moment true 8 3),
  (11932051956830648072173887428049793392, .moment true 9 2),
  (21905523926514453925055465686719298809366, .moment true 10 2),
  (11784897519239450905504883933419212691439775, .moment true 11 1)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checked12 : verified 11 12 cert12 = true := by decide +kernel

end JaegerOrder11

namespace JaegerOrder11
open JaegerFieldCounting
def cert13 : Certificate := [
  (1889777388315397310598164445195805332438957, .marg false false 0),
  (1959283169399412108546687341241084688199523, .marg false true 0),
  (32187901548703990896657860087818500262431, .marg false false 1),
  (32187901569216910066239661696055783296467, .marg false true 1),
  (219318082937496601061672371099935076590942, .zero false 1 1),
  (97437596932448016167806963940569427862144, .zero false 1 2),
  (83459721064456880698922334612895500026007, .zero false 1 3),
  (70766852983010038437485475181650179419116, .zero false 1 4),
  (58350340401402823018049116639201538880315, .zero false 1 5),
  (46191861971329655798785186536555708481356, .zero false 1 6),
  (34283446879736095033071094028675390812743, .zero false 1 7),
  (22618556000974532853966537013182414246288, .zero false 1 8),
  (11192022118690265357705360661024265374831, .zero false 1 9),
  (-75860492916443046898872069435429, .marg false false 2),
  (-58075605749258912315028055811049, .marg false true 2),
  (97437596932448016167806963940569427862144, .zero false 2 1),
  (1618792968342557982417624005699098754068, .zero false 2 2),
  (626778942823089230403021691503920449860, .zero false 2 3),
  (458302427365915069606144655011228425381, .zero false 2 4),
  (321360128565789901237908395927896463720, .zero false 2 5),
  (208367417798344506796055899683086042394, .zero false 2 6),
  (117868601426464937684275036370293081575, .zero false 2 7),
  (48708703287530387047473945759945309365, .zero false 2 8),
  (-66679615830794389617253460491212, .marg false false 3),
  (-51622760666007922057802716276488, .marg false true 3),
  (83459721064456880698922334612895500026007, .zero false 3 1),
  (626778942823089230403021691503920449860, .zero false 3 2),
  (8107320059011474656534959220291289230, .zero false 3 3),
  (2434725041998179249412906413143265624, .zero false 3 4),
  (1188955296712212352248546463116700272, .zero false 3 5),
  (494579142942537533432199309998378889, .zero false 3 6),
  (145431885463010877919442334375855615, .zero false 3 7),
  (1383708034412967713958410797005, .marg false false 4),
  (13712531196801768249015885602073, .marg false true 4),
  (70766852983010038437485475181650179419116, .zero false 4 1),
  (458302427365915069606144655011228425381, .zero false 4 2),
  (2434725041998179249412906413143265624, .zero false 4 3),
  (138749269256439971536589886380912004, .zero false 4 4),
  (40195135052460437522193358472053296, .zero false 4 5),
  (7237345451753631528602857815412320, .zero false 4 6),
  (-48317861659497075054016242602778, .marg false false 5),
  (-38717070499505941543352037207366, .marg false true 5),
  (58350340401402823018049116639201538880315, .zero false 5 1),
  (321360128565789901237908395927896463720, .zero false 5 2),
  (1188955296712212352248546463116700272, .zero false 5 3),
  (40195135052460437522193358472053296, .zero false 5 4),
  (8580127904775793390475469910417680, .zero false 5 5),
  (-39136984573848417772397633658561, .marg false false 6),
  (-32264225416254951286126697672805, .marg false true 6),
  (46191861971329655798785186536555708481356, .zero false 6 1),
  (208367417798344506796055899683086042394, .zero false 6 2),
  (494579142942537533432199309998378889, .zero false 6 3),
  (7237345451753631528602857815412320, .zero false 6 4),
  (-29956107488199760490779024714344, .marg false false 7),
  (-25811380333003961028901358138244, .marg false true 7),
  (34283446879736095033071094028675390812743, .zero false 7 1),
  (117868601426464937684275036370293081575, .zero false 7 2),
  (145431885463010877919442334375855615, .zero false 7 3),
  (-20775230402551103209160415770127, .marg false false 8),
  (-19358535249752970771676018603683, .marg false true 8),
  (22618556000974532853966537013182414246288, .zero false 8 1),
  (48708703287530387047473945759945309365, .zero false 8 2),
  (-11594353316902445927541806825910, .marg false false 9),
  (-12905690166501980514450679069122, .marg false true 9),
  (11192022118690265357705360661024265374831, .zero false 9 1),
  (-2413476231253788645923197881693, .marg false false 10),
  (-6452845083250990257225339534561, .marg false true 10),
  (6767400854394868635695411062524, .marg false false 11),
  (15948277940043525917314020006741, .marg false false 12),
  (6452845083250990257225339534561, .marg false true 12),
  (-12905690166501980514450679069122, .marg false false 13),
  (-25129155025692183198932628950958, .marg false true 13),
  (38034845192194163713383308020080, .zero false 13 13),
  (1131196276350526267938870107303362730007774, .zero true 0 2),
  (1131196276350526267938870107303362730007774, .zero true 2 0),
  (6452845083250990257225339534561, .moment false 0 1),
  (9180877085648657281618608944217, .moment false 1 0),
  (-32703600900480888107764105408260, .moment false 1 1),
  (27372356608767612502144902796440, .moment false 1 2),
  (-22041112317054336896525700184620, .moment false 1 3),
  (16709868025341061290906497572800, .moment false 1 4),
  (-11378623733627785685287294960980, .moment false 1 5),
  (6951258961531521897949300070184, .moment false 1 6),
  (3670227828529302917334265103604, .moment false 1 7),
  (24987841749454266546581522762496, .moment false 1 8),
  (-1964125110053406239292778369227360, .moment false 1 10),
  (28834737184651799367443992893184852683, .moment false 1 11),
  (27372356608767612502144902796440, .moment false 2 1),
  (-16709868025341061290906497572800, .moment false 2 2),
  (7201156727292520362560670567780, .moment false 2 3),
  (-3739824871158489513882935911920, .moment false 2 5),
  (1056781561570914259633143507312, .moment false 2 6),
  (-4993095861022409646811600575588, .moment false 2 7),
  (-76552366287882945221764117747632, .moment false 2 8),
  (9776701979327008866088332211157121, .moment false 2 10),
  (-22041112317054336896525700184620, .moment false 3 1),
  (7201156727292520362560670567780, .moment false 3 2),
  (3023689720957255039834046174580, .moment false 3 3),
  (-5172095171560958461980715386600, .moment false 3 4),
  (10337628481903106725958680061988, .moment false 3 6),
  (109935548932684596251496638768496, .moment false 3 8),
  (29717193622929920596637848072296, .moment false 3 9),
  (16709868025341061290906497572800, .moment false 4 1),
  (-5172095171560958461980715386600, .moment false 4 3),
  (5251007092379024384853346904376, .moment false 4 5),
  (-51036127384717711712963857002864, .moment false 4 7),
  (-11378623733627785685287294960980, .moment false 5 1),
  (-3739824871158489513882935911920, .moment false 5 2),
  (5251007092379024384853346904376, .moment false 5 4),
  (-670328997913984555485224717040, .moment false 5 6),
  (6951258961531521897949300070184, .moment false 6 1),
  (1056781561570914259633143507312, .moment false 6 2),
  (10337628481903106725958680061988, .moment false 6 3),
  (-670328997913984555485224717040, .moment false 6 5),
  (3670227828529302917334265103604, .moment false 7 1),
  (-4993095861022409646811600575588, .moment false 7 2),
  (-51036127384717711712963857002864, .moment false 7 4),
  (24987841749454266546581522762496, .moment false 8 1),
  (-76552366287882945221764117747632, .moment false 8 2),
  (109935548932684596251496638768496, .moment false 8 3),
  (29717193622929920596637848072296, .moment false 9 3),
  (-1964125110053406239292778369227360, .moment false 10 1),
  (9776701979327008866088332211157121, .moment false 10 2),
  (28834737184651799367443992893184852683, .moment false 11 1),
  (10844429147308397770959094403915549039685, .moment true 1 12),
  (19283443939183008836912559232803733748, .moment true 2 11),
  (1748918771228583235761110426890182, .moment true 3 9),
  (1748918771228583235761110426890182, .moment true 9 3),
  (19283443939183008836912559232803733748, .moment true 11 2),
  (10844429147308397770959094403915549039685, .moment true 12 1)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checked13 : verified 11 13 cert13 = true := by decide +kernel

end JaegerOrder11

namespace JaegerOrder11
open JaegerFieldCounting
def cert14 : Certificate := [
  (9427373445914407322593190763966995004574494164097989667710, .marg false false 0),
  (9116465288287885439048745369899471012835635508574946800790, .marg false true 0),
  (238784912217856857768724037505704440015736959893804282410, .marg false false 1),
  (238637313803860873509780633555557311629772471326206916615, .marg false true 1),
  (159751458072318049017726299929671407891422949193563585700, .zero false 1 0),
  (1896437603415219931284281499893359608565067276185569200100, .zero false 1 1),
  (890154769684495047311470724305323226148368410042274639450, .zero false 1 2),
  (684880819033453385778191545060656013377204830036578965050, .zero false 1 3),
  (563002137031283440011944229019482679093846869575229810900, .zero false 1 4),
  (450039348484607325882692102293108154858117480649273318250, .zero false 1 5),
  (345121049085818989934711230780017754688011469348085095600, .zero false 1 6),
  (247939776620654385950468312611439714615245475503353786450, .zero false 1 7),
  (158209055398815687497284957958413411208718685027379846800, .zero false 1 8),
  (75652320854469507138524186657471252931103567599154242650, .zero false 1 9),
  (18367748015185091798900642989254253172152200200610686780, .marg false false 2),
  (18349820570183633651319971644543617371370433534883268720, .marg false true 2),
  (878387821163969523858366122002721401616320040218406731650, .zero false 2 1),
  (126993324835393129918211791282681262883748658647966310800, .zero false 2 2),
  (53158447947011834877572923988656666075112332635972438850, .zero false 2 3),
  (43385010836417458922322283665384986788727689942435561800, .zero false 2 4),
  (34655821585491422958038827784390586532139577522851955250, .zero false 2 5),
  (26565189905934353567796120758649902440106587366707141200, .zero false 2 6),
  (19079318792258411330277208247773987139655264682494511650, .zero false 2 7),
  (12172097361120059404723595056879446092526422436497983600, .zero false 2 8),
  (5819774340571873458376722282892358027299952511380214050, .zero false 2 9),
  (676050850833954191297122928169716059050210355875726907350, .zero false 3 1),
  (53480756993533537047594546836300381519327774514548249450, .zero false 3 2),
  (274460058192709294886592919851360885605739063185527500, .zero false 3 3),
  (17304010829368480320340785040717082449348208040562500, .zero false 3 4),
  (7309338801113990264587127773821510468958478333720000, .zero false 3 5),
  (3244559200974179290980272519658635601802733728312500, .zero false 3 6),
  (1230161110364553626796793296548045304792975768225000, .zero false 3 7),
  (316210248650866280608715423321291393892081623825000, .zero false 3 8),
  (556308324384846646633671886101605860133227533244052260200, .zero false 4 1),
  (43668700614307727231145615981041943938272418101355163900, .zero false 4 2),
  (149682425507606920198968146256683935355445147105937500, .zero false 4 3),
  (1688477308479620372140973115806489254809575533920000, .zero false 4 4),
  (235849940954668251104405895597696812755758861412500, .zero false 4 5),
  (85795743841253293161633268760224425530363153925000, .zero false 4 6),
  (27802605246889866690676016664157376121572454412500, .zero false 4 7),
  (-191072185663670245077923007576565521263240427258, .marg false false 5),
  (-133785038656313322537670935309159935845318932747, .marg false true 5),
  (445088428438531069733882317418801493274844536827314999250, .zero false 5 1),
  (34732764929525429214620459395923057039476418706820927250, .zero false 5 2),
  (82778341460895975039393535958787339990105433392452000, .zero false 5 3),
  (321168744819926301260124598707256238094461479051500, .zero false 5 4),
  (-163233460139081491541137940121156881341089623364, .marg false false 6),
  (-111214536321622031796450534920548239987731052196, .marg false true 6),
  (341800895295815981364047070630525381203133959621989503000, .zero false 6 1),
  (26546680783443532947920646444159577919342557571343027000, .zero false 6 2),
  (41701434692309219426037862197498769554917136938055000, .zero false 6 3),
  (112142331844608415362480006536548060353048754395000, .zero false 6 4),
  (-136480132616907317912802148268975372330886019470, .marg false false 7),
  (-89729431989345320963679410135163675042090371645, .marg false true 7),
  (245991114738269966784066553281050393629160370101773612950, .zero false 7 1),
  (19034562596684047643209998566186085280468749958266078150, .zero false 7 2),
  (17660184468627088931829064118616318971155826472472500, .zero false 7 3),
  (28769708881925301054249259992545284260092386867500, .zero false 7 4),
  (-109184106093525854330241718615180297864708815576, .marg false false 8),
  (-67701628655861320176683647548165544640476091094, .marg false true 8),
  (157282583474146870788053610327847271959488118045560056100, .zero false 8 1),
  (12136592027050035499446163564009442031136166478567470700, .zero false 8 2),
  (5178693728280042374208154156880437023242111177495000, .zero false 8 3),
  (-81888079570144390747681288961385223398531611682, .marg false false 9),
  (-45673825322377319389687884961167414238861810543, .marg false true 9),
  (75366801285567336237284444923550253295360926895482267450, .zero false 9 1),
  (5804382996152807183602279564780565155654750207917154650, .zero false 9 2),
  (-54592053046762927165120859307590148932354407788, .marg false false 10),
  (-23646021988893318602692122374169283837247529992, .marg false true 10),
  (-27296026523381463582560429653795074466177203894, .marg false false 11),
  (-1618218655409317815696359787171153435633249441, .marg false true 11),
  (20409584678074682971299402799826976965981031110, .marg false true 12),
  (27296026523381463582560429653795074466177203894, .marg false false 13),
  (42437388011558683758295165386825107367595311661, .marg false true 13),
  (-64465191345042684545290927973823237769209592212, .marg false false 14),
  (-54592053046762927165120859307590148932354407788, .marg false true 14),
  (119057244391805611710411787281413386701564000000, .zero false 14 14),
  (41274083922587713593338654887779753370969040407265314823770, .zero true 0 2),
  (41094054420424113310683259261650082197309642517290289638880, .zero true 2 0),
  (22027803333484000786995762586998130401614280551, .moment false 0 1),
  (164302112837834941978038720012698257922090611702, .moment false 0 10),
  (635737429540665230310122682418189586187582243652429, .moment false 0 11),
  (27296026523381463582560429653795074466177203894, .moment false 1 0),
  (-104242926217980821490888393596438409045865200000, .moment false 1 1),
  (89428608044156031271364999911463431390166400000, .moment false 1 2),
  (-74614289870331241051841606226488453734467600000, .moment false 1 3),
  (59799971696506450832318212541513476078768800000, .moment false 1 4),
  (-44985653522681660612794818856538498423070000000, .moment false 1 5),
  (30171335348856870393271425171563520767371200000, .moment false 1 6),
  (-15357017175032080173748031486588543111672400000, .moment false 1 7),
  (19155910183483109853320496097883501303487600000, .moment false 1 9),
  (-254982586422201126529155117988152725007574162500, .moment false 1 10),
  (-635372920702249487403694893077473608767660301287500, .moment false 1 11),
  (-3871142751003523232309019143631919731864835021692334050, .moment false 1 12),
  (89428608044156031271364999911463431390166400000, .moment false 2 1),
  (-59799971696506450832318212541513476078768800000, .moment false 2 2),
  (32542052076808933322653991040532287992611837500, .moment false 2 3),
  (-10025565913015541671754901277488634356936150000, .moment false 2 4),
  (-5378770066921661190996490878648717603017625000, .moment false 2 5),
  (11300239135050612336217619558911000662008850000, .moment false 2 6),
  (-5368124563419248834525918894329447594796887500, .moment false 2 7),
  (-14245591374717202289236539182451143367885300000, .moment false 2 8),
  (46655431400067064239104493730718146715436750000, .moment false 2 9),
  (636906168831317721343811551771496885385504861962500, .moment false 2 11),
  (-74614289870331241051841606226488453734467600000, .moment false 3 1),
  (32557825011777307552321777930381890942038962500, .moment false 3 2),
  (-15947034981144492816976029957750917415927375000, .moment false 3 4),
  (13713151933625522213340179712937980389994300000, .moment false 3 5),
  (-10301506812889100832260605684429398975531187500, .moment false 3 7),
  (32713173268590411892077598749123051381931950000, .moment false 3 9),
  (59799971696506450832318212541513476078768800000, .moment false 4 1),
  (-10088657652889038590426048836887046154644650000, .moment false 4 2),
  (-15852397371334247438969308618653299719364625000, .moment false 4 3),
  (14568853432457376927082800770053353550518600000, .moment false 4 4),
  (-1146643978327298392320385750396684427457600000, .moment false 4 6),
  (-34730201064088177054598199980778069700465875000, .moment false 4 7),
  (87397817090707519384035806868579154860483000000, .moment false 4 8),
  (-44985653522681660612794818856538498423070000000, .moment false 5 1),
  (-5221040717237918894318621980152688108746375000, .moment false 5 2),
  (13577955348182314530473434942798526537761800000, .moment false 5 3),
  (-14264147150157958132437765400111110023204250000, .moment false 5 6),
  (60872344176610574435953402903347492601007100000, .moment false 5 8),
  (30171335348856870393271425171563520767371200000, .moment false 6 1),
  (10984780435683127742861881761918941673466350000, .moment false 6 2),
  (-1687430320100129123787364830954499836387600000, .moment false 6 4),
  (-10884232514077766060769146146624763717391750000, .moment false 6 5),
  (63609273629455716959953634520012986425779600000, .moment false 6 7),
  (-15357017175032080173748031486588543111672400000, .moment false 7 1),
  (-4816071839526150796153377749593344364847512500, .moment false 7 2),
  (-10443463227604468899270687693075825520375312500, .moment false 7 3),
  (-28957306865663208996188198295823390210138125000, .moment false 7 4),
  (32304411767960381900885049750139564796406000000, .moment false 7 6),
  (-15128875732946159150632605014028908535804300000, .moment false 8 2),
  (69984496885622369830799080474617498692937000000, .moment false 8 4),
  (59331226438718801639637623515868228212140900000, .moment false 8 5),
  (19155910183483109853320496097883501303487600000, .moment false 9 1),
  (47980357937410499531198592478084794467315250000, .moment false 9 2),
  (43501860786958384984843831406251468790085450000, .moment false 9 3),
  (259318362974639111023413010276029193216584943848, .moment false 10 0),
  (-334714772687332857499817846177895634361691037500, .moment false 10 1),
  (24847699373032675687188239597909398557947962420126, .moment false 11 0),
  (-24719138830592481447713658846403888896917219425000, .moment false 11 1),
  (27111223268688692193241313692738046111068736350000, .moment false 11 2),
  (-3894971641374404954829667783396465821819779049852147050, .moment false 12 1),
  (1774501003943417236505010505870254743772057117063000, .moment true 2 11),
  (451736673357514915082862237360645237895453560562243500, .moment true 2 12),
  (3241216507645235478285677962936084656651368145000, .moment true 3 10),
  (193389398725557344484266887125219948503534475000, .moment true 4 9),
  (58289161706083515797414051877010397321727750000, .moment true 5 8),
  (92432343918427496698189594833229326027421050000, .moment true 8 5),
  (128626545918901034152443060787682897263737765000, .moment true 9 4),
  (69694451177647786509037165777080622657315899168000, .moment true 10 3),
  (204622001261968991570414427515636489299048224000, .moment true 10 4),
  (479839214468561583652489065127642368432078014161091400, .moment true 12 2)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checked14 : verified 11 14 cert14 = true := by decide +kernel

end JaegerOrder11

namespace JaegerOrder11
open JaegerFieldCounting
def cert15 : Certificate := [
  (938293074212993321870945415776161580247818648645319291015, .marg false false 0),
  (862370260693072505880810371126668032912000584505034769985, .marg false true 0),
  (29090152396121522383775464791487831255066449606646567820, .marg false false 1),
  (29112573129791184342596677495708125527461734909528292695, .marg false true 1),
  (48004655129059888184602894602052374230118622655158679995, .zero false 1 0),
  (182206687184143215471046163658019977241726359456209894733, .zero false 1 1),
  (86373590295441403313476216242533641739338023354378008174, .zero false 1 2),
  (66760707810702917776546332687500013569031616793986533364, .zero false 1 3),
  (55165368899374272031076062255643623414356868739860870338, .zero false 1 4),
  (44298346209991538829843872825183111940478844021775798860, .zero false 1 5),
  (34130216476060057763810695083068518245041717484043539946, .zero false 1 6),
  (24636416087730191844801225887039672771224509521836552056, .zero false 1 7),
  (15795516159512632226483819044368145990097488469684306624, .zero false 1 8),
  (7588798588334325153833315377694706953691779084091682948, .zero false 1 9),
  (2089523758532682323158766722248517951339379186685709465, .marg false false 2),
  (2094347681380336658895414576749879425151270956568737470, .marg false true 2),
  (84774557204808604874497142499378789988264574269061309535, .zero false 2 1),
  (12426499457468857401179661132034196133168492163136762812, .zero false 2 2),
  (5212700837125162612916091434000872959041646203185400138, .zero false 2 3),
  (4259532678027604429983691353417352368671919984401339478, .zero false 2 4),
  (3385155128690753776271897224363923801831330547513011535, .zero false 2 5),
  (2582858193660913649430705610610313881862812159404190750, .zero false 2 6),
  (1847521611215101085600173729224725754948605448872875311, .zero false 2 7),
  (1174610041587895093698052406068231066167121736230608808, .zero false 2 8),
  (560015302480383398188890970028725670882853298773699383, .zero false 2 9),
  (65534242705847550145999742292116695337204089893965640204, .zero false 3 1),
  (5185742613991162955503980853323350103340716953825976681, .zero false 3 2),
  (9341452328282291751742136088084592794333806256683025, .zero false 3 3),
  (5109463226125270295469945362510728067092247066514420, .zero false 3 4),
  (2816704485117842490448345332022004470391737310460720, .zero false 3 5),
  (1421520535660615499997974540180057128861815042435144, .zero false 3 6),
  (607300789046784367647966001374012175512118479858660, .zero false 3 7),
  (180956282300320464258133832531894327952997405507950, .zero false 3 8),
  (-2608565565542520758496399374631735251739774060, .marg false false 4),
  (-2186243635305698631794713640845554635683271820, .marg false true 4),
  (54279855535310439952496705544969166301301851238020828283, .zero false 4 1),
  (4239134714876814808538055300344771506152187507094512725, .zero false 4 2),
  (760521578383529388915762853335168307710420549516000, .zero false 4 3),
  (137146290445772965176252199743315799685022505868160, .zero false 4 4),
  (37190065183351245608885547075313018720655377286520, .zero false 4 5),
  (11049510271066631385114467423025625383590885429400, .zero false 4 6),
  (2583896247948171371003909757546485567594661938880, .zero false 4 7),
  (-2318724947148907340885688333005986890435354720, .marg false false 5),
  (-1917547630532784593905601744800150515675820080, .marg false true 5),
  (43686654433884706973609334071392055300047461271876931025, .zero false 5 1),
  (3375424879061737433765170605636557291612386842098520090, .zero false 5 2),
  (328998059885634003777192852065772236093634270091320, .zero false 5 3),
  (37190065183351245608885547075313018720655377286520, .zero false 5 4),
  (5298040236632416536188872657485648089944770042000, .zero false 5 5),
  (642081251565574579309604603972088733746263864280, .zero false 5 6),
  (-2028884328755293923274977291380238529130935380, .marg false false 6),
  (-1648851625759870556016489848754746395668368340, .marg false true 6),
  (33725847135335907062913759956990614556990749849407497352, .zero false 6 1),
  (2579062020289627699230671914092486563378715713100298128, .zero false 6 2),
  (140765280902521094745281536978212270316548766293615, .zero false 6 3),
  (11049510271066631385114467423025625383590885429400, .zero false 6 4),
  (642081251565574579309604603972088733746263864280, .zero false 6 5),
  (-1739043710361680505664266249754490167826516040, .marg false false 7),
  (-1380155620986956518127377952709342275660916600, .marg false true 7),
  (24386771297194273512297127122172702578068858058995330040, .zero false 7 1),
  (1846566790476976509522461208849960676737913092380635671, .zero false 7 2),
  (51876623139860219174407392854565225016218847120245, .zero false 7 3),
  (2583896247948171371003909757546485567594661938880, .zero false 7 4),
  (-1449203091968067088053555208128741806522096700, .marg false false 8),
  (-1111459616214042480238266056663938155653464860, .marg false true 8),
  (15659295958052903033014163367863714440643892886421960895, .zero false 8 1),
  (1174672857312484638795266500551506134949134066311254961, .zero false 8 2),
  (13298925930089322452123754112471812987751085184900, .zero false 8 3),
  (-1159362473574453670442844166502993445217677360, .marg false false 9),
  (-842763611441128442349154160618534035646013120, .marg false true 9),
  (7533580250090546369401813556140749958704755748408646353, .zero false 9 1),
  (560195233261275711290004309406831673795605822386402330, .zero false 9 2),
  (-869521855180840252832133124877245083913258020, .marg false false 10),
  (-574067606668214404460042264573129915638561380, .marg false true 10),
  (-579681236787226835221422083251496722608838680, .marg false false 11),
  (-305371601895300366570930368527725795631109640, .marg false true 11),
  (-289840618393613417610711041625748361304419340, .marg false false 12),
  (-36675597122386328681818472482321675623657900, .marg false true 12),
  (232020407650527709207293423563082444383793840, .marg false true 13),
  (289840618393613417610711041625748361304419340, .marg false false 14),
  (500716412423441747096405319608486564391245580, .marg false true 14),
  (-769412417196355784985517215653890684398697320, .marg false false 15),
  (-579681236787226835221422083251496722608838680, .marg false true 15),
  (1349093653983582620206939298905387407007536000, .zero false 15 15),
  (5226126034440065408564434229556416044616616866367150407952, .zero true 0 2),
  (3588749418169083830269359869557152658424061189121944, .marg true false 2),
  (2875264537573819919861675724390612036919066761837228, .marg true true 2),
  (5269513145982151700432895287485127548875928351460846965281, .zero true 2 0),
  (276057647551467986943796913042857896801850860701688, .marg true false 3),
  (221174195197986147681667363414662464378389750910556, .marg true true 3),
  (268696004772914037889111896045404120007451740, .moment false 0 1),
  (867555682233033471862906321702740987312836782515, .moment false 0 12),
  (289840618393613417610711041625748361304419340, .moment false 1 0),
  (-1191280815976523274083179068385021359052219920, .moment false 1 1),
  (1033467977969463927959418837864655311096903840, .moment false 1 2),
  (-875655139962404581835658607344289263141587760, .moment false 1 3),
  (717842301955345235711898376823923215186271680, .moment false 1 4),
  (-560029463948285889588138146303557167230955600, .moment false 1 5),
  (402216625941226543464377915783191119275639520, .moment false 1 6),
  (-237736118436798835340712157397208830946699840, .moment false 1 7),
  (33249593948160955217613231817529100376018560, .moment false 1 8),
  (476531835176397767836594539762316714655830320, .moment false 1 9),
  (7773678798595890657132198755692597901560456680, .moment false 1 10),
  (-1447749535779639964894138471477017878255713440, .moment false 1 11),
  (-1114878396910653862687378785479900914243101823650, .moment false 1 12),
  (-334803879598767604372298807821176876170449791758013015, .moment false 1 13),
  (1033467977969463927959418837864655311096903840, .moment false 2 1),
  (-717842301955345235711898376823923215186271680, .moment false 2 2),
  (425120098549927627567444216413018426530202000, .moment false 2 3),
  (-178204840361912187629122657261768252383257280, .moment false 2 4),
  (86590949927107851216857454742459023365007360, .moment false 2 6),
  (-71999875805447005918194462067013991204449520, .moment false 2 7),
  (-9127578462140413556364926109092660068755601080, .moment false 2 10),
  (820683060047807933945791876428975101799103626105, .moment false 2 12),
  (-875655139962404581835658607344289263141587760, .moment false 3 1),
  (425120098549927627567444216413018426530202000, .moment false 3 2),
  (-66198947572255009711495028001056818937066160, .moment false 3 3),
  (-132397895144510019422990056002113637874132320, .moment false 3 4),
  (142699480370396545241489426797764971271450600, .moment false 3 5),
  (-172826327994677070638241031213999209338308680, .moment false 3 7),
  (119218153694872397625437337528702550449713280, .moment false 3 8),
  (12141324668013289869565478451684665446091684640, .moment false 3 11),
  (717842301955345235711898376823923215186271680, .moment false 4 1),
  (-178204840361912187629122657261768252383257280, .moment false 4 2),
  (-132397895144510019422990056002113637874132320, .moment false 4 3),
  (162253590344750121705395201096356900802536080, .moment false 4 4),
  (-143588688871650731064082246589417280462369840, .moment false 4 6),
  (673104860840635026231268651520577269968806240, .moment false 4 8),
  (11656549232762820285861137811737957800478092560, .moment false 4 10),
  (-560029463948285889588138146303557167230955600, .moment false 5 1),
  (142699480370396545241489426797764971271450600, .moment false 5 3),
  (-110128086170802483619923056558762126697744000, .moment false 5 5),
  (163392997803179630711306142267363829339067400, .moment false 5 7),
  (-4231146875840574613669629405590722046508155040, .moment false 5 9),
  (402216625941226543464377915783191119275639520, .moment false 6 1),
  (86590949927107851216857454742459023365007360, .moment false 6 2),
  (-143588688871650731064082246589417280462369840, .moment false 6 4),
  (231455947770288012988473017061834956200377600, .moment false 6 6),
  (-257320072283564447716811020338795013328379840, .moment false 6 8),
  (-237736118436798835340712157397208830946699840, .moment false 7 1),
  (-71999875805447005918194462067013991204449520, .moment false 7 2),
  (-172826327994677070638241031213999209338308680, .moment false 7 3),
  (163392997803179630711306142267363829339067400, .moment false 7 5),
  (33249593948160955217613231817529100376018560, .moment false 8 1),
  (119218153694872397625437337528702550449713280, .moment false 8 3),
  (673104860840635026231268651520577269968806240, .moment false 8 4),
  (-257320072283564447716811020338795013328379840, .moment false 8 6),
  (476531835176397767836594539762316714655830320, .moment false 9 1),
  (-4231146875840574613669629405590722046508155040, .moment false 9 5),
  (7773678798595890657132198755692597901560456680, .moment false 10 1),
  (-9127578462140413556364926109092660068755601080, .moment false 10 2),
  (11656549232762820285861137811737957800478092560, .moment false 10 4),
  (-1447749535779639964894138471477017878255713440, .moment false 11 1),
  (12141324668013289869565478451684665446091684640, .moment false 11 3),
  (116072371789689594700838188195066483827541131866460, .moment false 12 0),
  (-77918384779577599696341848890975307157633534192840, .moment false 12 1),
  (39222436251381280850773026929176678223494319810700, .moment false 12 2),
  (-331828780437118969096203775184273845349137053902345243, .moment false 13 1),
  (-221174195197986147681667363414662464378389750910556, .moment true 1 12),
  (20126851763016739439031730070734284258433467332860596, .moment true 1 14),
  (221174195197986147681667363414662464378389750910556, .moment true 2 12),
  (40659158761691528180778418923096909751660842913008342, .moment true 2 13),
  (16588363169890496031524366243721018274457444610, .moment true 3 10),
  (1374463377123040846925385389080945847301791738124, .moment true 3 11),
  (6128104540214423012558927312515290915594952800, .moment true 4 10),
  (160911063632207257246826014816322031090471840, .moment true 7 8),
  (160911063632207257246826014816322031090471840, .moment true 8 7),
  (6128104540214423012558927312515290915594952800, .moment true 10 4),
  (51024786294796377943102234998856396011396633150, .moment true 11 3),
  (-276057647551467986943796913042857896801850860701688, .moment true 12 1),
  (276057647551467986943796913042857896801850860701688, .moment true 12 2),
  (38997752391114377861650498556274623317098207523164726, .moment true 13 2),
  (25121245927183586811885519086900068608968428323853608, .moment true 14 1)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checked15 : verified 11 15 cert15 = true := by decide +kernel

end JaegerOrder11

namespace JaegerOrder11
open JaegerFieldCounting
def cert16 : Certificate := [
  (569280660531661311381447762243659087545602150509061916462499233876950, .marg false false 0),
  (606520158493465792620043171223775432822201819450843173363887292279850, .marg false true 0),
  (38289315301622713008433438950882111768765183105592550740083480951240, .zero false 0 1),
  (18042850777319893072112420681731635767913996629235263312471506560750, .marg false false 1),
  (18040096918450552201393557714124780556710031544389077083505277203530, .marg false true 1),
  (121590595245253167893917455565095246906382322464047053592871699851120, .zero false 1 1),
  (57009962439705512159127317579179633315282323241960245506707465950150, .zero false 1 2),
  (44074317634439600906911488771445750602204994951216485448330797452895, .zero false 1 3),
  (36446896424371386060785586302774463982839191469991651412346919756650, .zero false 1 4),
  (29290956053639466960064794370861140070028149630213711911492600035100, .zero false 1 5),
  (22585653183924374282504598941954717750380631902600539252410735382660, .zero false 1 6),
  (16316411196035942571356264808613430668281773012632539154826338682055, .zero false 1 7),
  (10470225216882210173332337944041889168582587153726753167492261834010, .zero false 1 8),
  (5035136505366940964371364558700438914289192146816302447335566335500, .zero false 1 9),
  (1228497171975046790566877618848610182378686944549892614583325129680, .marg false false 2),
  (1228591035334868186549569752922744295784371147475306777436599082920, .marg false true 2),
  (57004043433634275727967800062299849304135468149631926668649693281770, .zero false 2 1),
  (8170368174750216781441162776647229987196531595619196410332127109728, .zero false 2 2),
  (3402466405835893844349519952805419273388607766047711717121180770594, .zero false 2 3),
  (2773513851912839996521121427522483700267806124256491935632152804440, .zero false 2 4),
  (2199691523147293772025135845993394260099214546856980755543363831090, .zero false 2 5),
  (1674555307979268059283113446465240429765853287515711638420760801264, .zero false 2 6),
  (1194835212264624244088092061628587046875499672392366339633005761012, .zero false 2 7),
  (757633008633179413842947111192281357467315315615408163640552418464, .zero false 2 8),
  (360222474978195315704047012972973372525833594984579135654756216530, .zero false 2 9),
  (44073413267808648728137297742465144288167940161804148645592559494849, .zero false 3 1),
  (3408703218511132494560310940452837914076668207712906684771076041702, .zero false 3 2),
  (3729876873448356919560825772992548408127952627034356758377053800, .zero false 3 3),
  (992720970805266334033967674846600653880844338468624054919233200, .zero false 3 4),
  (457414090460807873603199241502036323154622379600686266254243080, .zero false 3 5),
  (206883436603254881746659692275002719160852320151571567674136950, .zero false 3 6),
  (79371854808321118575358612802486503103275501462665824291269875, .zero false 3 7),
  (21018799842041793101168923908286410547213718200211379308979240, .zero false 3 8),
  (-73136286851454062553727741989910558936524109207312320000, .marg false false 4),
  (-160501796484915409906116711931921435120371439250513074560, .marg false true 4),
  (36442117396569534585029260726819282600310349210268500168667915334910, .zero false 4 1),
  (2777977830016760656155702908365784203539967094295543429498211500432, .zero false 4 2),
  (1188120640209812164411628561974363411383405336964409611019304240, .zero false 4 3),
  (67887883847818838278910604285195848518286512704794188353310080, .zero false 4 4),
  (10542804853018613678215756820738231644398024516414296953011600, .zero false 4 5),
  (3177740185434469991304801053653348275768748190933669376874800, .zero false 4 6),
  (843129924613165371675017208778872316730139031674519818260800, .zero false 4 7),
  (-65010032756848055603313548435476052388021430406499840000, .marg false false 5),
  (-142668263542147031027659299495041275662552390444900510720, .marg false true 5),
  (29284130418033188470418312884920029278895425701551199084201291049380, .zero false 5 1),
  (2202511109453894179979729191785590681109382868960071577792211238750, .zero false 5 2),
  (573772669311356422257718574167838130132946489356301893451531320, .zero false 5 3),
  (17921350900243366792179514352391873125833154889114548245230000, .zero false 5 4),
  (-56883778662242048652899354881041545839518751605687360000, .marg false false 6),
  (-124834730599378652149201887058161116204733341639287946880, .marg false true 6),
  (22578628420468160084178787891849377406497418814751742936832154067020, .zero false 6 1),
  (1676210400454695307896163462517915993000772837753503137017607842240, .zero false 6 2),
  (260473094845857561885297001573188715090059779460175794120569610, .zero false 6 3),
  (6253779697103250349962612395868899691470134129906658843292000, .zero false 6 4),
  (-49039545891918249186431442052586711892614638118245923840, .marg false true 7),
  (16310459349178504411908940789861623408836839035628732630530028384041, .zero false 7 1),
  (1195723381931522088395793633404538948031001311853730198043883498676, .zero false 7 2),
  (99470463627715964506869534667353786146749457541958244573985525, .zero false 7 3),
  (1649909273970012121383787984245907569155397507278026977786000, .zero false 7 4),
  (-33785818273022656247539163611892910027552666908604240000, .marg false false 8),
  (-81299531714161628956441050108333707289325230053654150400, .marg false true 8),
  (10466077191838839874143767234080081401614211049898933295868893639054, .zero false 8 1),
  (758044867865921988492362502417225281881928270562212149400407134472, .zero false 8 2),
  (26122878509622865594077606509671939012326446902958558618309400, .zero false 8 3),
  (-32505016378424027801656774217738026194010715203249920000, .marg false false 9),
  (-71334131771073515513829649747520637831276195222450255360, .marg false true 9),
  (5033085389552573540257349769287796751419285131883848615693896346820, .zero false 9 1),
  (360360965651111677178780415016015200246294523205129845466161184382, .zero false 9 2),
  (-24378762283818020851242580663303519645508036402437440000, .marg false false 10),
  (-53500598828305136635372237310640478373457146416837691520, .marg false true 10),
  (-16252508189212013900828387108869013097005357601624960000, .marg false false 11),
  (-35667065885536757756914824873760318915638097611225127680, .marg false true 11),
  (-8126254094606006950414193554434506548502678800812480000, .marg false false 12),
  (-17833532942768378878457412436880159457819048805612563840, .marg false true 12),
  (8126254094606006950414193554434506548502678800812480000, .marg false false 14),
  (17833532942768378878457412436880159457819048805612563840, .marg false true 14),
  (16252508189212013900828387108869013097005357601624960000, .marg false false 15),
  (35667065885536757756914824873760318915638097611225127680, .marg false true 15),
  (-75872043199457930954747319677166594799100274828178320000, .marg false false 16),
  (-46750206654970815170617663029829636071151164813778068480, .marg false true 16),
  (100250805483275951805989900340470114444608311230615760000, .zero false 16 16),
  (7534154196492401554249484497616851592651897085710387506025276867965080, .zero true 0 2),
  (3043971624566337432301745148139771155345817496490670163017055784, .marg true false 2),
  (3011031320366053547687297716732988705356657457558292219559123800, .marg true true 2),
  (7534313348322449855152486428014973617663763875330925284384945442848040, .zero true 2 0),
  (217426544611881245164410367724269368238986964035047868786932556, .marg true false 3),
  (215073665740432396263378408338070621811189818397020872825651700, .marg true true 3),
  (22371444371152794319375082366526116425643128411340628480, .moment false 0 0),
  (17833532942768378878457412436880159457819048805612563840, .moment false 0 1),
  (2561949949345416843677967491126885940610740058350139050971640, .moment false 0 13),
  (288836985999642487090781896386453808505254734045254935410620031600, .moment false 0 14),
  (8126254094606006950414193554434506548502678800812480000, .moment false 1 0),
  (-90539776566515331031802253204407831188944106766574960000, .moment false 1 1),
  (80828747649754710257614606068345547933279902302534160000, .moment false 1 2),
  (-71117718732994089483426958932283264677615697838493360000, .moment false 1 3),
  (61406689816233468709239311796220981421951493374452560000, .moment false 1 4),
  (-51695660899472847935051664660158698166287288910411760000, .moment false 1 5),
  (41984631982712227160864017524096414910623084446370960000, .moment false 1 6),
  (-32273603065951606386676370388034131654958879982330160000, .moment false 1 7),
  (14694441149510720176642711175904758399524661543880691200, .moment false 1 8),
  (228691048976978040294173211243770680441312184896112256000, .moment false 1 10),
  (-960811330986276004786887186475018992933875788160803416240, .moment false 1 11),
  (105833468806798130958440389508117372129269549800301891050960, .moment false 1 12),
  (-1434265279517481529461600372455734134128195020956858709421685, .moment false 1 13),
  (-188176430241235276659313310431277120170733813034847975069210707030, .moment false 1 14),
  (80828747649754710257614606068345547933279902302534160000, .moment false 2 1),
  (-61406689816233468709239311796220981421951493374452560000, .moment false 2 2),
  (42889162067037310354434121151445152945254314576252840000, .moment false 2 3),
  (-26180694486491318386769137761366800537819596037816880000, .moment false 2 4),
  (12185817158920575999814465253334662234278567889026560000, .moment false 2 5),
  (-1809060168650166387140207254697476069262460259763760000, .moment false 2 6),
  (-3407536934266918438444865544575201912064580940252976000, .moment false 2 7),
  (10645075922512213902493252697587035023814639464942499840, .moment false 2 8),
  (-6206894815874445982992788975785943743709633954772197760, .moment false 2 9),
  (250019696321314746392135186532385153457440131039333776160, .moment false 2 11),
  (-80395731044830813174558831892290064493190787901986204203200, .moment false 2 12),
  (-71117718732994089483426958932283264677615697838493360000, .moment false 3 1),
  (42889162067037310354434121151445152945254314576252840000, .moment false 3 2),
  (-18278725738380863999721697880001993351417851833539840000, .moment false 3 3),
  (9814497145294180844763441069227261218000491543787032000, .moment false 3 5),
  (-10194392195018875296086652833771520837374755435373592000, .moment false 3 6),
  (11165371185815747447478082551900818180908237370013675840, .moment false 3 8),
  (-46256637415652288161017483867014893118581519946994922560, .moment false 3 9),
  (-179470693816975896761630217026347400045107414974045758400, .moment false 3 10),
  (785687740657962146922687541895851806106566589986598973455575, .moment false 3 13),
  (61406689816233468709239311796220981421951493374452560000, .moment false 4 1),
  (-26180694486491318386769137761366800537819596037816880000, .moment false 4 2),
  (12778599314329751111666034049963299012573930176692876800, .moment false 4 4),
  (-11192984305283558553816569127633875201402610183206592000, .moment false 4 5),
  (11825312189740250600735373062946877637724126745710048000, .moment false 4 7),
  (353701014682926076529774114231724867472478555415330393600, .moment false 4 10),
  (68527440558300828165101698800528164853853641669410574759360, .moment false 4 12),
  (-51695660899472847935051664660158698166287288910411760000, .moment false 5 1),
  (12185817158920575999814465253334662234278567889026560000, .moment false 5 2),
  (9814497145294180844763441069227261218000491543787032000, .moment false 5 3),
  (-11192984305283558553816569127633875201402610183206592000, .moment false 5 4),
  (8075668094701375775423607553802066458624731194153640000, .moment false 5 6),
  (-36014760998895667253060586487505297817917430564497174400, .moment false 5 8),
  (41984631982712227160864017524096414910623084446370960000, .moment false 6 1),
  (-1809060168650166387140207254697476069262460259763760000, .moment false 6 2),
  (-10194392195018875296086652833771520837374755435373592000, .moment false 6 3),
  (7921402877622026811378521954880630239749131730900392000, .moment false 6 5),
  (-9280807941691105938796732898605268626315233682516872000, .moment false 6 7),
  (57211493049048177146205484261944992494846733693997561600, .moment false 6 9),
  (-32273603065951606386676370388034131654958879982330160000, .moment false 7 1),
  (-3407536934266918438444865544575201912064580940252976000, .moment false 7 2),
  (11825312189740250600735373062946877637724126745710048000, .moment false 7 4),
  (-6041238383024777693849935321255108029927644954198664000, .moment false 7 6),
  (15717121949183607107956919091692225684333948422831200000, .moment false 8 1),
  (9939153035242256844018287211584916775096583483871993600, .moment false 8 2),
  (11457244916966017836704874844063395090378356182406553600, .moment false 8 3),
  (-37514908910356338678145119266131552674536020709286240000, .moment false 8 5),
  (94157169146722602369138707662061835966555013221895680000, .moment false 8 8),
  (-7523694827991484441574658970172884141316781717266457600, .moment false 9 2),
  (-44281437397476730473144678875434482522170798303253532800, .moment false 9 3),
  (56896910219290569737158219810241850109065049626492912000, .moment false 9 6),
  (182670412991698128385033855033334652624894275343339360000, .moment false 10 1),
  (-132478186964096086379006821542706324049773228802777400000, .moment false 10 3),
  (303792895227246570726698600928468646940395539388575648000, .moment false 10 4),
  (-746378360456231671439071677805978020364459126785962711760, .moment false 11 1),
  (163311826616627305382539616121335205742339801798384623840, .moment false 11 2),
  (28560839523268297046348017246134012940299668214149309903040, .moment false 12 1),
  (-19811112792434862917504182571867513241462878649620393423280, .moment false 12 2),
  (12591567190530225178141693170981905181423921484584529103520, .moment false 12 4),
  (5882231894052364859410963960940647114991949003566748739033800, .moment false 13 0),
  (-2356590586802619978254644147080744689353540580623843701778755, .moment false 13 1),
  (879283020152663003192903692702246652264432756487652848832305, .moment false 13 3),
  (288701289672383298684116154902348261609776323070056147100819537296, .moment false 14 0),
  (-188068011150644859120971398648924457018866428688367211338059405866, .moment false 14 1),
  (-215073665740432396263378408338070621811189818397020872825651700, .moment true 1 13),
  (22582734902745401607654732875497415290174930931687191646693428500, .moment true 1 15),
  (215073665740432396263378408338070621811189818397020872825651700, .moment true 2 13),
  (22768192031872199194657857467193659540978391411509208107066642504, .moment true 2 14),
  (8434451769387550471210906499126846286937844924432861467350, .moment true 3 11),
  (137923864807626172334838398282257609200980852684298129600, .moment true 4 10),
  (18152028027068228496296589457008609313995391621783467300, .moment true 5 9),
  (625906010459634976790905712954516382638236138179780303600, .moment true 5 11),
  (420344505119297332005083516348490339136406309026320000, .moment true 6 7),
  (32289312587247451344313432504810231382373365461374932700, .moment true 9 5),
  (8894306548339571079645342472776496369623201520776446181450, .moment true 11 3),
  (5541473273122943880693621774880568252269373734238033583600, .moment true 11 4),
  (323870030509112268574055639801575971535009896160761344400, .moment true 11 5),
  (-217426544611881245164410367724269368238986964035047868786932556, .moment true 13 1),
  (217426544611881245164410367724269368238986964035047868786932556, .moment true 13 2),
  (22705947337568288697186826571351939308988161537143451767139731952, .moment true 14 2),
  (22829787184247530742263088611048283665093631223680026222627918380, .moment true 15 1)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checked16 : verified 11 16 cert16 = true := by decide +kernel

end JaegerOrder11

namespace JaegerOrder11
open JaegerFieldCounting
open JaegerFieldMatrix
instance : Fact (Nat.Prime 11) := ⟨by decide⟩
theorem through_16 (n : ℕ) (hn : n ≤ 16) : Good 11 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have small (m) (hm : m < n) : Good 11 m := ih m hm (by omega)
    have step (c : Certificate) (h : verified 11 n c = true) := good_of_verified (by decide : 4 ≤ 11) small c h
    interval_cases n
    · intro A ha
      exact ⟨0,0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,Matrix.mulVec_zero _⟩
    · exact step _ checked1
    · exact step _ checked2
    · exact step _ checked3
    · exact step _ checked4
    · exact step _ checked5
    · exact step _ checked6
    · exact step _ checked7
    · exact step _ checked8
    · exact step _ checked9
    · exact step _ checked10
    · exact step _ checked11
    · exact step _ checked12
    · exact step _ checked13
    · exact step _ checked14
    · exact step _ checked15
    · exact step _ checked16

end JaegerOrder11

#print axioms JaegerOrder11.through_16
