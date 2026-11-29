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

namespace JaegerOrder7
open JaegerFieldCounting
def cert1 : Certificate := [
  (-1, .marg false false 1),
  (1, .zero false 1 0),
  (1, .zero false 1 1)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checked1 : verified 7 1 cert1 = true := by decide +kernel

end JaegerOrder7

namespace JaegerOrder7
open JaegerFieldCounting
def cert2 : Certificate := [
  (-1, .marg false false 2),
  (1, .zero false 2 0),
  (1, .zero false 2 1),
  (1, .zero false 2 2)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checked2 : verified 7 2 cert2 = true := by decide +kernel

end JaegerOrder7

namespace JaegerOrder7
open JaegerFieldCounting
def cert3 : Certificate := [
  (-1, .marg false false 3),
  (1, .zero false 3 0),
  (1, .zero false 3 1),
  (1, .zero false 3 2),
  (1, .zero false 3 3)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checked3 : verified 7 3 cert3 = true := by decide +kernel

end JaegerOrder7

namespace JaegerOrder7
open JaegerFieldCounting
def cert4 : Certificate := [
  (1, .zero false 0 2),
  (1, .zero false 1 2),
  (-1, .marg false true 2),
  (1, .zero false 2 2),
  (1, .zero false 3 2),
  (1, .zero false 4 2)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checked4 : verified 7 4 cert4 = true := by decide +kernel

end JaegerOrder7

namespace JaegerOrder7
open JaegerFieldCounting
def cert5 : Certificate := [
  (1, .zero false 0 1),
  (-1, .marg false true 1),
  (1, .zero false 1 1),
  (1, .zero false 2 1),
  (1, .zero false 3 1),
  (1, .zero false 4 1),
  (1, .zero false 5 1)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checked5 : verified 7 5 cert5 = true := by decide +kernel

end JaegerOrder7

namespace JaegerOrder7
open JaegerFieldCounting
def cert6 : Certificate := [
  (7290764, .marg false false 0),
  (6953572, .marg false true 0),
  (345024, .zero false 1 0),
  (2285784, .zero false 1 1),
  (972776, .zero false 1 2),
  (657702, .zero false 1 3),
  (409716, .zero false 1 4),
  (197670, .zero false 1 5),
  (380, .marg false false 2),
  (972776, .zero false 2 1),
  (110216, .zero false 2 2),
  (38336, .zero false 2 3),
  (9584, .zero false 2 4),
  (-2206, .marg false false 3),
  (-1103, .marg false true 3),
  (657702, .zero false 3 1),
  (38336, .zero false 3 2),
  (7188, .zero false 3 3),
  (2586, .marg false true 4),
  (409716, .zero false 4 1),
  (9584, .zero false 4 2),
  (2206, .marg false false 5),
  (6275, .marg false true 5),
  (197670, .zero false 5 1),
  (-9964, .marg false false 6),
  (-4412, .marg false true 6),
  (14376, .zero false 6 6),
  (3284652, .zero true 0 2),
  (3336816, .zero true 2 0),
  (3689, .moment false 0 1),
  (-8481, .moment false 0 5),
  (2206, .moment false 1 0),
  (-11980, .moment false 1 1),
  (9584, .moment false 1 2),
  (-7188, .moment false 1 3),
  (9584, .moment false 2 1),
  (-4792, .moment false 2 2),
  (-7188, .moment false 3 1),
  (-6618, .moment false 5 0),
  (176106, .moment true 1 5),
  (176106, .moment true 5 1)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checked6 : verified 7 6 cert6 = true := by decide +kernel

end JaegerOrder7

namespace JaegerOrder7
open JaegerFieldCounting
def cert7 : Certificate := [
  (445083906662, .marg false false 0),
  (424983098782, .marg false true 0),
  (7226067410, .marg false false 1),
  (7275271254, .marg false true 1),
  (98613920020, .zero false 1 1),
  (39090719416, .zero false 1 2),
  (26905610802, .zero false 1 3),
  (17202655988, .zero false 1 4),
  (8199688714, .zero false 1 5),
  (-71049460, .marg false false 2),
  (-38020170, .marg false true 2),
  (39090719416, .zero false 2 1),
  (1729944510, .zero false 2 2),
  (408650200, .zero false 2 3),
  (187890255, .zero false 2 4),
  (-42201516, .marg false false 3),
  (-25346780, .marg false true 3),
  (26905610802, .zero false 3 1),
  (408650200, .zero false 3 2),
  (-13353572, .marg false false 4),
  (-12673390, .marg false true 4),
  (17202655988, .zero false 4 1),
  (187890255, .zero false 4 2),
  (15494372, .marg false false 5),
  (8199688714, .zero false 5 1),
  (44342316, .marg false false 6),
  (12673390, .marg false true 6),
  (-25346780, .marg false false 7),
  (-73190260, .marg false true 7),
  (98537040, .zero false 7 7),
  (188812527120, .zero true 0 2),
  (188812527120, .zero true 2 0),
  (12673390, .moment false 0 1),
  (28847944, .moment false 1 0),
  (-84419160, .moment false 1 1),
  (70301280, .moment false 1 2),
  (-56183400, .moment false 1 3),
  (42065520, .moment false 1 4),
  (44958725, .moment false 1 5),
  (70301280, .moment false 2 1),
  (-42065520, .moment false 2 2),
  (17431260, .moment false 2 3),
  (-56183400, .moment false 3 1),
  (17431260, .moment false 3 2),
  (6914880, .moment false 3 3),
  (42065520, .moment false 4 1),
  (44958725, .moment false 5 1),
  (7749573244, .moment true 1 6),
  (152439490, .moment true 2 5),
  (6050520, .moment true 3 4),
  (6050520, .moment true 4 3),
  (152439490, .moment true 5 2),
  (7749573244, .moment true 6 1)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checked7 : verified 7 7 cert7 = true := by decide +kernel

end JaegerOrder7

namespace JaegerOrder7
open JaegerFieldCounting
def cert8 : Certificate := [
  (31349122596264, .marg false false 0),
  (29476029990360, .marg false true 0),
  (824581274616, .marg false false 1),
  (825380549244, .marg false true 1),
  (5446719281150, .zero false 1 1),
  (2186029010060, .zero false 1 2),
  (1511459173959, .zero false 1 3),
  (963716606944, .zero false 1 4),
  (463009874831, .zero false 1 5),
  (-1249791104, .marg false false 2),
  (-576850852, .marg false true 2),
  (2186029010060, .zero false 2 1),
  (115019780148, .zero false 2 2),
  (32785246830, .zero false 2 3),
  (10996416732, .zero false 2 4),
  (-937343328, .marg false false 3),
  (-390737452, .marg false true 3),
  (1511459173959, .zero false 3 1),
  (32785246830, .zero false 3 2),
  (2011797900, .zero false 3 3),
  (-624895552, .marg false false 4),
  (-204624052, .marg false true 4),
  (963716606944, .zero false 4 1),
  (10996416732, .zero false 4 2),
  (-312447776, .marg false false 5),
  (-18510652, .marg false true 5),
  (463009874831, .zero false 5 1),
  (167602748, .marg false true 6),
  (312447776, .marg false false 7),
  (353716148, .marg false true 7),
  (-539829548, .marg false false 8),
  (-624895552, .marg false true 8),
  (1164725100, .zero false 8 8),
  (17058507343080, .zero true 0 2),
  (17058507343080, .zero true 2 0),
  (186113400, .moment false 0 1),
  (312447776, .moment false 1 0),
  (-1016487360, .moment false 1 1),
  (868249620, .moment false 1 2),
  (-720011880, .moment false 1 3),
  (571774140, .moment false 1 4),
  (-423536400, .moment false 1 5),
  (4968787866, .moment false 1 6),
  (868249620, .moment false 2 1),
  (-571774140, .moment false 2 2),
  (303534420, .moment false 2 3),
  (-91766220, .moment false 2 4),
  (-35294700, .moment false 2 5),
  (-720011880, .moment false 3 1),
  (303534420, .moment false 3 2),
  (-105884100, .moment false 3 4),
  (571774140, .moment false 4 1),
  (-91766220, .moment false 4 2),
  (-105884100, .moment false 4 3),
  (-423536400, .moment false 5 1),
  (-35294700, .moment false 5 2),
  (4968787866, .moment false 6 1),
  (429809562329, .moment true 1 7),
  (4580546166, .moment true 2 6),
  (4580546166, .moment true 6 2),
  (429809562329, .moment true 7 1)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checked8 : verified 7 8 cert8 = true := by decide +kernel

end JaegerOrder7

namespace JaegerOrder7
open JaegerFieldCounting
def cert9 : Certificate := [
  (3049032794304840, .marg false false 0),
  (2809586428021236, .marg false true 0),
  (91825050597324, .marg false false 1),
  (91832855784792, .marg false true 1),
  (437686042877020, .zero false 1 1),
  (173878764481688, .zero false 1 2),
  (118328394268644, .zero false 1 3),
  (74961934263272, .zero false 1 4),
  (35867099562084, .zero false 1 5),
  (-21747434670, .marg false false 2),
  (-14838190140, .marg false true 2),
  (173878764481688, .zero false 2 1),
  (9705903909478, .zero false 2 2),
  (2645480355588, .zero false 2 3),
  (932036554820, .zero false 2 4),
  (-17397947736, .marg false false 3),
  (-11384646144, .marg false true 3),
  (118328394268644, .zero false 3 1),
  (2645480355588, .zero false 3 2),
  (93142713300, .zero false 3 3),
  (-13048460802, .marg false false 4),
  (-7931102148, .marg false true 4),
  (74961934263272, .zero false 4 1),
  (932036554820, .zero false 4 2),
  (-8698973868, .marg false false 5),
  (-4477558152, .marg false true 5),
  (35867099562084, .zero false 5 1),
  (-4349486934, .marg false false 6),
  (-1024014156, .marg false true 6),
  (2429529840, .marg false true 7),
  (4349486934, .marg false false 8),
  (5883073836, .marg false true 8),
  (-9336617832, .marg false false 9),
  (-8698973868, .marg false true 9),
  (18035591700, .zero false 9 9),
  (2021196740254776, .zero true 0 2),
  (2021196740254776, .zero true 2 0),
  (3453543996, .moment false 0 1),
  (4349486934, .moment false 1 0),
  (-16512037150, .moment false 1 1),
  (14988482600, .moment false 1 2),
  (-13464928050, .moment false 1 3),
  (11941373500, .moment false 1 4),
  (-10417818950, .moment false 1 5),
  (8894264400, .moment false 1 6),
  (457234367772, .moment false 1 7),
  (14988482600, .moment false 2 1),
  (-11941373500, .moment false 2 2),
  (8894264400, .moment false 2 3),
  (-5847155300, .moment false 2 4),
  (2800046200, .moment false 2 5),
  (247062900, .moment false 2 6),
  (-13464928050, .moment false 3 1),
  (8894264400, .moment false 3 2),
  (-4323600750, .moment false 3 3),
  (3582412050, .moment false 3 5),
  (11941373500, .moment false 4 1),
  (-5847155300, .moment false 4 2),
  (4364777900, .moment false 4 4),
  (-10417818950, .moment false 5 1),
  (2800046200, .moment false 5 2),
  (3582412050, .moment false 5 3),
  (8894264400, .moment false 6 1),
  (247062900, .moment false 6 2),
  (457234367772, .moment false 7 1),
  (31919864551428, .moment true 1 8),
  (2581807305, .moment true 2 6),
  (295780409708, .moment true 2 7),
  (5682446700, .moment true 3 6),
  (5023612300, .moment true 4 5),
  (5023612300, .moment true 5 4),
  (2581807305, .moment true 6 2),
  (5682446700, .moment true 6 3),
  (295780409708, .moment true 7 2),
  (31919864551428, .moment true 8 1)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checked9 : verified 7 9 cert9 = true := by decide +kernel

end JaegerOrder7

namespace JaegerOrder7
open JaegerFieldCounting
def cert10 : Certificate := [
  (122037387560936882440, .marg false false 0),
  (135374004525386163800, .marg false true 0),
  (4113668866748466480, .marg false false 1),
  (4113686446124605760, .marg false true 1),
  (16910305811243307190, .zero false 1 1),
  (6614190138305069068, .zero false 1 2),
  (4389875991197436621, .zero false 1 3),
  (2738677225887693398, .zero false 1 4),
  (1290142700765091775, .zero false 1 5),
  (-157678168424280, .marg false false 2),
  (-140098792285000, .marg false true 2),
  (6614190138305069068, .zero false 2 1),
  (408707878665199680, .zero false 2 2),
  (109350453472476832, .zero false 2 3),
  (41369094543973896, .zero false 2 4),
  (-131398473686900, .marg false false 3),
  (-113819097547620, .marg false true 3),
  (4389875991197436621, .zero false 3 1),
  (109350453472476832, .zero false 3 2),
  (1252644400997472, .zero false 3 3),
  (-105118778949520, .marg false false 4),
  (-87539402810240, .marg false true 4),
  (2738677225887693398, .zero false 4 1),
  (41369094543973896, .zero false 4 2),
  (-78839084212140, .marg false false 5),
  (-61259708072860, .marg false true 5),
  (1290142700765091775, .zero false 5 1),
  (-52559389474760, .marg false false 6),
  (-34980013335480, .marg false true 6),
  (-26279694737380, .marg false false 7),
  (-8700318598100, .marg false true 7),
  (17579376139280, .marg false true 8),
  (26279694737380, .marg false false 9),
  (43859070876660, .marg false true 9),
  (-72724032961720, .marg false false 10),
  (-55144656822440, .marg false true 10),
  (125283422436480, .zero false 10 10),
  (103671693841623057360, .zero true 0 2),
  (103671693841623057360, .zero true 2 0),
  (2585267347680, .moment false 0 0),
  (26279694737380, .moment false 0 1),
  (26279694737380, .moment false 1 0),
  (-125283422436480, .moment false 1 1),
  (125283422436480, .moment false 1 2),
  (-125283422436480, .moment false 1 3),
  (125283422436480, .moment false 1 4),
  (-125283422436480, .moment false 1 5),
  (125283422436480, .moment false 1 6),
  (-110300935229520, .moment false 1 7),
  (18191161976984864, .moment false 1 8),
  (125283422436480, .moment false 2 1),
  (-122785695577608, .moment false 2 2),
  (117790241859864, .moment false 2 3),
  (-110297061283248, .moment false 2 4),
  (100306153847760, .moment false 2 5),
  (-87817519553400, .moment false 2 6),
  (42866183986248, .moment false 2 7),
  (-125283422436480, .moment false 3 1),
  (117790241859864, .moment false 3 2),
  (-102803880706632, .moment false 3 3),
  (81143678613312, .moment false 3 4),
  (-54448314852960, .moment false 3 5),
  (25175808335160, .moment false 3 6),
  (48343944014856, .moment false 3 7),
  (125283422436480, .moment false 4 1),
  (-110297061283248, .moment false 4 2),
  (81143678613312, .moment false 4 3),
  (-41919972609312, .moment false 4 4),
  (33964823939760, .moment false 4 6),
  (-125283422436480, .moment false 5 1),
  (100306153847760, .moment false 5 2),
  (-54448314852960, .moment false 5 3),
  (42555299797920, .moment false 5 5),
  (125283422436480, .moment false 6 1),
  (-87817519553400, .moment false 6 2),
  (25175808335160, .moment false 6 3),
  (33964823939760, .moment false 6 4),
  (-110300935229520, .moment false 7 1),
  (42866183986248, .moment false 7 2),
  (48343944014856, .moment false 7 3),
  (18191161976984864, .moment false 8 1),
  (1080824161759831279, .moment true 1 9),
  (360223736534760, .moment true 2 7),
  (6561486490505464, .moment true 2 8),
  (13882286465712, .moment true 3 6),
  (6362956751760, .moment true 4 5),
  (6362956751760, .moment true 5 4),
  (13882286465712, .moment true 6 3),
  (360223736534760, .moment true 7 2),
  (6561486490505464, .moment true 8 2),
  (1080824161759831279, .moment true 9 1)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checked10 : verified 7 10 cert10 = true := by decide +kernel

end JaegerOrder7

namespace JaegerOrder7
open JaegerFieldCounting
def cert11 : Certificate := [
  (3488822878486201346110934, .marg false false 0),
  (3196430847453453052550260, .marg false true 0),
  (115196418684482981729331, .marg false false 1),
  (115195879854094415126170, .marg false true 1),
  (381250247960980387588060, .zero false 1 1),
  (149912312036173391087544, .zero false 1 2),
  (100057068537515938270968, .zero false 1 3),
  (62790965649734520634604, .zero false 1 4),
  (29687092942590990347770, .zero false 1 5),
  (-153958759476957642, .marg false false 2),
  (-615813378248331780, .marg false true 2),
  (149912312036173391087544, .zero false 2 1),
  (9211417237843569689346, .zero false 2 2),
  (2459209312168823979604, .zero false 2 3),
  (965093438704053322265, .zero false 2 4),
  (-128298966230798035, .marg false false 3),
  (-513177815206943150, .marg false true 3),
  (100057068537515938270968, .zero false 3 1),
  (2459209312168823979604, .zero false 3 2),
  (5557611770351764200, .zero false 3 3),
  (-102639172984638428, .marg false false 4),
  (-410542252165554520, .marg false true 4),
  (62790965649734520634604, .zero false 4 1),
  (965093438704053322265, .zero false 4 2),
  (-76979379738478821, .marg false false 5),
  (-307906689124165890, .marg false true 5),
  (29687092942590990347770, .zero false 5 1),
  (-51319586492319214, .marg false false 6),
  (-205271126082777260, .marg false true 6),
  (-25659793246159607, .marg false false 7),
  (-102635563041388630, .marg false true 7),
  (25659793246159607, .marg false false 9),
  (102635563041388630, .marg false true 9),
  (51319586492319214, .marg false false 10),
  (205271126082777260, .marg false true 10),
  (-476193199764366579, .marg false false 11),
  (-245265890378679510, .marg false true 11),
  (553172579502845400, .zero false 11 11),
  (3023776654569205220638260, .zero true 0 2),
  (3023776654569205220638260, .zero true 2 0),
  (296355337566153138, .marg true false 4),
  (296355337566153138, .marg true true 4),
  (168286510640200689, .moment false 0 0),
  (102635563041388630, .moment false 0 1),
  (25659793246159607, .moment false 1 0),
  (-553172579502845400, .moment false 1 1),
  (553172579502845400, .moment false 1 2),
  (-553172579502845400, .moment false 1 3),
  (553172579502845400, .moment false 1 4),
  (-553172579502845400, .moment false 1 5),
  (553172579502845400, .moment false 1 6),
  (-553172579502845400, .moment false 1 7),
  (553172579502845400, .moment false 1 8),
  (412505573625181437835, .moment false 1 9),
  (553172579502845400, .moment false 2 1),
  (-546965853677559036, .moment false 2 2),
  (534552402026986308, .moment false 2 3),
  (-515932224551127216, .moment false 2 4),
  (491105321249981760, .moment false 2 5),
  (-460071692123549940, .moment false 2 6),
  (458383569189981120, .moment false 2 7),
  (-468907376674645440, .moment false 2 8),
  (-553172579502845400, .moment false 3 1),
  (534552402026986308, .moment false 3 2),
  (-497312047075268124, .moment false 3 3),
  (441451514647690848, .moment false 3 4),
  (-366970804744254480, .moment false 3 5),
  (273869917364959020, .moment false 3 6),
  (-267942267481526190, .moment false 3 7),
  (293470722356434560, .moment false 3 8),
  (553172579502845400, .moment false 4 1),
  (-515932224551127216, .moment false 4 2),
  (441451514647690848, .moment false 4 3),
  (-329730449792536296, .moment false 4 4),
  (181674487447818120, .moment false 4 5),
  (-553172579502845400, .moment false 5 1),
  (491105321249981760, .moment false 5 2),
  (-366970804744254480, .moment false 5 3),
  (181674487447818120, .moment false 5 4),
  (58445428404245400, .moment false 5 5),
  (553172579502845400, .moment false 6 1),
  (-460071692123549940, .moment false 6 2),
  (273869917364959020, .moment false 6 3),
  (-553172579502845400, .moment false 7 1),
  (458383569189981120, .moment false 7 2),
  (-267942267481526190, .moment false 7 3),
  (553172579502845400, .moment false 8 1),
  (-468907376674645440, .moment false 8 2),
  (293470722356434560, .moment false 8 3),
  (412505573625181437835, .moment false 9 1),
  (-296355337566153138, .moment true 1 7),
  (2370842700529225104, .moment true 1 8),
  (-10668792152381512968, .moment true 1 9),
  (24200415669926713451780, .moment true 1 10),
  (296355337566153138, .moment true 2 7),
  (3705425378334427692, .moment true 2 8),
  (115992115076741610420, .moment true 2 9),
  (849629053942200, .moment true 3 6),
  (10094569395293880, .moment true 3 7),
  (9868357566389700, .moment true 4 5),
  (-39512327107346100, .moment true 4 6),
  (9868357566389700, .moment true 5 4),
  (-98683575663897000, .moment true 5 5),
  (337090708493154000, .moment true 5 6),
  (849629053942200, .moment true 6 3),
  (-39512327107346100, .moment true 6 4),
  (337090708493154000, .moment true 6 5),
  (-296355337566153138, .moment true 7 1),
  (296355337566153138, .moment true 7 2),
  (10094569395293880, .moment true 7 3),
  (2370842700529225104, .moment true 8 1),
  (3705425378334427692, .moment true 8 2),
  (-10668792152381512968, .moment true 9 1),
  (115992115076741610420, .moment true 9 2),
  (24200415669926713451780, .moment true 10 1)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checked11 : verified 7 11 cert11 = true := by decide +kernel

end JaegerOrder7

namespace JaegerOrder7
open JaegerFieldCounting
def cert12 : Certificate := [
  (101873349893331440834469264, .marg false false 0),
  (87106681958132183959991088, .marg false true 0),
  (2436929053102622645795376, .marg false false 1),
  (2436930773445483157876976, .marg false true 1),
  (9534285830097458327550730, .zero false 1 1),
  (3619262337837560790657932, .zero false 1 2),
  (2457647376244447616374299, .zero false 1 3),
  (1519245048613147505680856, .zero false 1 4),
  (704600794841290618472873, .zero false 1 5),
  (-2356240635122518788, .marg false false 2),
  (-850940632174447388, .marg false true 2),
  (3619262337837560790657932, .zero false 2 1),
  (96980389066514063376000, .zero false 2 2),
  (24043482302891370008130, .zero false 2 3),
  (8500928405216882977440, .zero false 2 4),
  (-2019634830105016104, .marg false false 3),
  (-729377684720954904, .marg false true 3),
  (2457647376244447616374299, .zero false 3 1),
  (24043482302891370008130, .zero false 3 2),
  (139437010996061511600, .zero false 3 3),
  (-1683029025087513420, .marg false false 4),
  (-607814737267462420, .marg false true 4),
  (1519245048613147505680856, .zero false 4 1),
  (8500928405216882977440, .zero false 4 2),
  (-1346423220070010736, .marg false false 5),
  (-486251789813969936, .marg false true 5),
  (704600794841290618472873, .zero false 5 1),
  (-1009817415052508052, .marg false false 6),
  (-364688842360477452, .marg false true 6),
  (-673211610035005368, .marg false false 7),
  (-243125894906984968, .marg false true 7),
  (-336605805017502684, .marg false false 8),
  (-121562947453492484, .marg false true 8),
  (336605805017502684, .marg false false 10),
  (121562947453492484, .marg false true 10),
  (673211610035005368, .marg false false 11),
  (243125894906984968, .marg false true 11),
  (-1041129157242867948, .marg false false 12),
  (-1686257729934898548, .marg false true 12),
  (2050946572295376000, .zero false 12 12),
  (72119908125376224957463200, .zero true 0 2),
  (72119908125376224957463200, .zero true 2 0),
  (5067097037053381680, .marg true false 4),
  (5067097037053381680, .marg true true 4),
  (676440314882390496, .moment false 0 0),
  (121562947453492484, .moment false 0 1),
  (336605805017502684, .moment false 1 0),
  (-2050946572295376000, .moment false 1 1),
  (2050946572295376000, .moment false 1 2),
  (-2050946572295376000, .moment false 1 3),
  (2050946572295376000, .moment false 1 4),
  (-2050946572295376000, .moment false 1 5),
  (2050946572295376000, .moment false 1 6),
  (-2050946572295376000, .moment false 1 7),
  (2050946572295376000, .moment false 1 8),
  (-2050946572295376000, .moment false 1 9),
  (2050946572295376000, .moment false 1 10),
  (2050946572295376000, .moment false 2 1),
  (-2050946572295376000, .moment false 2 2),
  (2050946572295376000, .moment false 2 3),
  (-2050946572295376000, .moment false 2 4),
  (2050946572295376000, .moment false 2 5),
  (-2050946572295376000, .moment false 2 6),
  (2050946572295376000, .moment false 2 7),
  (-2050946572295376000, .moment false 2 8),
  (4798321800908099310, .moment false 2 9),
  (871196091320033440500, .moment false 2 10),
  (-2050946572295376000, .moment false 3 1),
  (2050946572295376000, .moment false 3 2),
  (-2042941958174363400, .moment false 3 3),
  (2018928115811325600, .moment false 3 4),
  (-1970900431085250000, .moment false 3 5),
  (1892309997823320600, .moment false 3 6),
  (-1780975033697311200, .moment false 3 7),
  (1643448004068175200, .moment false 3 8),
  (2050946572295376000, .moment false 4 1),
  (-2050946572295376000, .moment false 4 2),
  (2018928115811325600, .moment false 4 3),
  (-1922872746359174400, .moment false 4 4),
  (1735396070409766800, .moment false 4 5),
  (-1444204652136523200, .moment false 4 6),
  (1068375739955907600, .moment false 4 7),
  (-2050946572295376000, .moment false 5 1),
  (2050946572295376000, .moment false 5 2),
  (-1970900431085250000, .moment false 5 3),
  (1735396070409766800, .moment false 5 4),
  (-1296825789743064000, .moment false 5 5),
  (673113660545088000, .moment false 5 6),
  (2050946572295376000, .moment false 6 1),
  (-2050946572295376000, .moment false 6 2),
  (1892309997823320600, .moment false 6 3),
  (-1444204652136523200, .moment false 6 4),
  (673113660545088000, .moment false 6 5),
  (287813748730851000, .moment false 6 6),
  (-2050946572295376000, .moment false 7 1),
  (2050946572295376000, .moment false 7 2),
  (-1780975033697311200, .moment false 7 3),
  (1068375739955907600, .moment false 7 4),
  (2050946572295376000, .moment false 8 1),
  (-2050946572295376000, .moment false 8 2),
  (1643448004068175200, .moment false 8 3),
  (-2050946572295376000, .moment false 9 1),
  (4798321800908099310, .moment false 9 2),
  (2050946572295376000, .moment false 10 1),
  (871196091320033440500, .moment false 10 2),
  (-5067097037053381680, .moment true 1 8),
  (45603873333480435120, .moment true 1 9),
  (10334250747172949127370, .moment true 1 10),
  (229196767218248451023108, .moment true 1 11),
  (5067097037053381680, .moment true 2 8),
  (39711558773276700870, .moment true 2 9),
  (79326295409336850, .moment true 3 7),
  (-1066095012197461680, .moment true 3 8),
  (7378966060406988705, .moment true 3 9),
  (3395465483079600, .moment true 4 5),
  (-20372792898477600, .moment true 4 6),
  (57445296537636000, .moment true 4 7),
  (680459824860681600, .moment true 4 8),
  (3395465483079600, .moment true 5 4),
  (-33954654830796000, .moment true 5 5),
  (152795946738582000, .moment true 5 6),
  (-20372792898477600, .moment true 6 4),
  (152795946738582000, .moment true 6 5),
  (79326295409336850, .moment true 7 3),
  (57445296537636000, .moment true 7 4),
  (-5067097037053381680, .moment true 8 1),
  (5067097037053381680, .moment true 8 2),
  (-1066095012197461680, .moment true 8 3),
  (680459824860681600, .moment true 8 4),
  (45603873333480435120, .moment true 9 1),
  (39711558773276700870, .moment true 9 2),
  (7378966060406988705, .moment true 9 3),
  (10334250747172949127370, .moment true 10 1),
  (229196767218248451023108, .moment true 11 1)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checked12 : verified 7 12 cert12 = true := by decide +kernel

end JaegerOrder7

namespace JaegerOrder7
open JaegerFieldCounting
def cert13 : Certificate := [
  (776981197449550231136239659842974347, .marg false false 0),
  (912256331834238788455599453113530233, .marg false true 0),
  (21181255435936858540324814700688252, .marg false false 1),
  (21181775476817036965065133017414923, .marg false true 1),
  (77043401926365597092165208691846575, .zero false 1 1),
  (29216522683322722846767004927095932, .zero false 1 2),
  (19907128637159613933091982587445748, .zero false 1 3),
  (12323580331964224289624728959148820, .zero false 1 4),
  (5722813161891659411927883262347052, .zero false 1 5),
  (9089861350106210870926115154076, .marg false false 2),
  (9086525531005611090230440851974, .marg false true 2),
  (29218685190226104606301791077768038, .zero false 2 1),
  (708980924639068849638577887226200, .zero false 2 2),
  (174737357755305330841199107833762, .zero false 2 3),
  (62105301767310909430544853247616, .zero false 2 4),
  (-2109699224760338857959241860, .marg false true 3),
  (19907993276636512764619789445935572, .zero false 3 1),
  (174810805701457006513375580273868, .zero false 3 2),
  (558010170507478287527726074200, .zero false 3 3),
  (-1758082687300282381632701550, .marg false true 4),
  (12323736763976520395353422549426025, .zero false 4 1),
  (62127529009276533935563169224024, .zero false 4 2),
  (-1406466149840225905306161240, .marg false true 5),
  (5722776013780756156138505781043793, .zero false 5 1),
  (-1054849612380169428979620930, .marg false true 6),
  (-703233074920112952653080620, .marg false true 7),
  (-351616537460056476326540310, .marg false true 8),
  (351616537460056476326540310, .marg false true 10),
  (703233074920112952653080620, .marg false true 11),
  (1054849612380169428979620930, .marg false true 12),
  (-3022407576304078739129614800, .marg false false 13),
  (-1615941426463852833823453560, .marg false true 13),
  (3022407576304078739129614800, .zero false 13 13),
  (684423808040730173307384193592345454, .zero true 0 2),
  (684424664620587840262860119462440551, .zero true 2 0),
  (24444923692313796027635978160, .marg true false 4),
  (24442249540546561255263732000, .marg true true 4),
  (933639652022576995909166292, .marg true false 5),
  (942271875108051454677218508, .marg true true 5),
  (1615941426463852833823453560, .moment false 0 0),
  (351616537460056476326540310, .moment false 0 1),
  (-3022407576304078739129614800, .moment false 1 1),
  (3022407576304078739129614800, .moment false 1 2),
  (-3022407576304078739129614800, .moment false 1 3),
  (3022407576304078739129614800, .moment false 1 4),
  (-3022407576304078739129614800, .moment false 1 5),
  (3022407576304078739129614800, .moment false 1 6),
  (-3022407576304078739129614800, .moment false 1 7),
  (3022407576304078739129614800, .moment false 1 8),
  (-3022407576304078739129614800, .moment false 1 9),
  (3022407576304078739129614800, .moment false 1 10),
  (-9092009254344135564303856248944, .moment false 1 11),
  (3022407576304078739129614800, .moment false 2 1),
  (-3022407576304078739129614800, .moment false 2 2),
  (3022407576304078739129614800, .moment false 2 3),
  (-3022407576304078739129614800, .moment false 2 4),
  (3022407576304078739129614800, .moment false 2 5),
  (-3011898324845606620012890840, .moment false 2 6),
  (2948842816094773905312547080, .moment false 2 7),
  (-2728148535466859403861343920, .moment false 2 8),
  (2139630453792420733324802160, .moment false 2 9),
  (-815464770024933724617583200, .moment false 2 10),
  (9087153980170321445271929779424, .moment false 2 11),
  (-3022407576304078739129614800, .moment false 3 1),
  (3022407576304078739129614800, .moment false 3 2),
  (-3022407576304078739129614800, .moment false 3 3),
  (3022407576304078739129614800, .moment false 3 4),
  (-3022407576304078739129614800, .moment false 3 5),
  (2990879821928662381779442920, .moment false 3 6),
  (-2801713295676164237678411640, .moment false 3 7),
  (2144238032973494592778092372, .moment false 3 8),
  (-415544421398769456794788788, .moment false 3 9),
  (3022407576304078739129614800, .moment false 4 1),
  (-3022407576304078739129614800, .moment false 4 2),
  (3022407576304078739129614800, .moment false 4 3),
  (-3022407576304078739129614800, .moment false 4 4),
  (3022407576304078739129614800, .moment false 4 5),
  (-2959352067553246024429271040, .moment false 4 6),
  (2596866395359905539061816240, .moment false 4 7),
  (-1402062690498304588010012448, .moment false 4 8),
  (-3022407576304078739129614800, .moment false 5 1),
  (3022407576304078739129614800, .moment false 5 2),
  (-3022407576304078739129614800, .moment false 5 3),
  (3022407576304078739129614800, .moment false 5 4),
  (-3022407576304078739129614800, .moment false 5 5),
  (2917315061719357547962375200, .moment false 5 6),
  (-2365996875769309415131976400, .moment false 5 7),
  (759788172208856094364118520, .moment false 5 8),
  (3022407576304078739129614800, .moment false 6 1),
  (-3013122810427482233200117860, .moment false 6 2),
  (2994553278674289221341123980, .moment false 6 3),
  (-2966698981044499703552633160, .moment false 6 4),
  (2929559917538113679834645400, .moment false 6 5),
  (-2725497316278049363436301300, .moment false 6 6),
  (1961666794430816649873279660, .moment false 6 7),
  (-3022407576304078739129614800, .moment false 7 1),
  (2957414215167903197623136220, .moment false 7 2),
  (-2827427492895552114610179060, .moment false 7 3),
  (2646273293113582259385502860, .moment false 7 4),
  (-2441603383075107170538626700, .moment false 7 5),
  (2034201133031882654502626040, .moment false 7 6),
  (3022407576304078739129614800, .moment false 8 1),
  (-2762434131759376573103700480, .moment false 8 2),
  (2243512211463354266671625928, .moment false 8 3),
  (-1577273853221847999811221552, .moment false 8 4),
  (985958163853148106858394080, .moment false 8 5),
  (-3022407576304078739129614800, .moment false 9 1),
  (2242487242669972241051871840, .moment false 9 2),
  (-691871294542197475474172712, .moment false 9 3),
  (3022407576304078739129614800, .moment false 10 1),
  (-1072606742218812493935257400, .moment false 10 2),
  (-9092883757682514949665244768876, .moment false 11 1),
  (9088594195847527363925817182596, .moment false 11 2),
  (-942271875108051454677218508, .moment true 1 8),
  (-15961802664574098163168765428, .moment true 1 9),
  (202020261025603297092162487140, .moment true 1 10),
  (85759674736123098184659649251480, .moment true 1 11),
  (1242370206754815943974099204129520, .moment true 1 12),
  (942271875108051454677218508, .moment true 2 8),
  (15961802664574098163168765428, .moment true 2 9),
  (302123282241405894124104622296, .moment true 2 10),
  (-214780746266406538394659560, .moment true 3 9),
  (888088900235241886097896980, .moment true 3 10),
  (34067601632032938976101480, .moment true 4 7),
  (-294508472894700641027922240, .moment true 4 8),
  (1095617697264867437290797552, .moment true 4 9),
  (61989307110826281333017640, .moment true 5 7),
  (164464466555204411694714000, .moment true 6 6),
  (39275024660680853228558220, .moment true 7 4),
  (36881693105695494930318060, .moment true 7 5),
  (-933639652022576995909166292, .moment true 8 1),
  (933639652022576995909166292, .moment true 8 2),
  (15861019346293913722230300, .moment true 8 3),
  (-362593295202544208270427960, .moment true 8 4),
  (-16042166824110603064453481532, .moment true 9 1),
  (16042166824110603064453481532, .moment true 9 2),
  (-351602803336303995601771800, .moment true 9 3),
  (1537876617027601453334934048, .moment true 9 4),
  (202435452582121995460447298460, .moment true 10 1),
  (301710120004847437489929997674, .moment true 10 2),
  (1546389077376921578401535550, .moment true 10 3),
  (85750644378452585176777346111205, .moment true 11 1),
  (1242609809160459186758740843501640, .moment true 12 1)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checked13 : verified 7 13 cert13 = true := by decide +kernel

end JaegerOrder7

namespace JaegerOrder7
open JaegerFieldCounting
def cert14 : Certificate := [
  (44865828698279118530231534428740371174, .marg false false 0),
  (42430198872486028601223743668023132106, .marg false true 0),
  (1681102047065075742301227641605539080, .marg false false 1),
  (1681102102237713441508776318416944600, .marg false true 1),
  (3530025679313064000952312653945363950, .zero false 1 1),
  (1422400656719868075131206185190097306, .zero false 1 2),
  (946055849042351597934756199890146469, .zero false 1 3),
  (598963261525676627132438887500464350, .zero false 1 4),
  (285559047993809078629416108756934703, .zero false 1 5),
  (1422403050898954023903942878184913514, .zero false 2 1),
  (121001890175481676655319681554199840, .zero false 2 2),
  (37836104198530010315126011607660034, .zero false 2 3),
  (20641458089843557686759599646817500, .zero false 2 4),
  (8423597037913539013514844188206110, .zero false 2 5),
  (-24688443412207199013401327920, .marg false false 3),
  (946057333487841656085770109920399901, .zero false 3 1),
  (37836232782975591929734395735677106, .zero false 3 2),
  (159591865058176933454431777572000, .zero false 3 3),
  (18825333133672963367597260952280, .zero false 3 4),
  (-25612609743145436409624907040, .marg false false 4),
  (598963978409389642601447239726849390, .zero false 4 1),
  (20641529099510073558429806279322300, .zero false 4 2),
  (18833523760132961107485720660120, .zero false 4 3),
  (-21783920657829881482412936400, .marg false false 5),
  (285559300245060827985195546057132887, .zero false 5 1),
  (8423615751289911158429892210403950, .zero false 5 2),
  (-17427136526263905185930349120, .marg false false 6),
  (-13070352394697928889447761840, .marg false false 7),
  (-8713568263131952592965174560, .marg false false 8),
  (-4356784131565976296482587280, .marg false false 9),
  (4356784131565976296482587280, .marg false false 11),
  (8713568263131952592965174560, .marg false false 12),
  (13070352394697928889447761840, .marg false false 13),
  (-22832193429307163451996050880, .marg false false 14),
  (-40259329955571068637926400000, .marg false true 14),
  (40259329955571068637926400000, .zero false 14 14),
  (58974809148441406363391593521564355968, .zero true 0 2),
  (58974175429993410316175965558951266432, .zero true 2 0),
  (32741925280200314077660759456920, .marg true false 3),
  (32741407026074769102337985638680, .marg true true 3),
  (1860246462968741976832137974232, .marg true false 4),
  (1860316627282081309395494602008, .marg true true 4),
  (22832193429307163451996050880, .moment false 0 0),
  (4356784131565976296482587280, .moment false 1 0),
  (-40259329955571068637926400000, .moment false 1 1),
  (40259329955571068637926400000, .moment false 1 2),
  (-40259329955571068637926400000, .moment false 1 3),
  (40259329955571068637926400000, .moment false 1 4),
  (-40259329955571068637926400000, .moment false 1 5),
  (40259329955571068637926400000, .moment false 1 6),
  (-40259329955571068637926400000, .moment false 1 7),
  (40259329955571068637926400000, .moment false 1 8),
  (-40259329955571068637926400000, .moment false 1 9),
  (40259329955571068637926400000, .moment false 1 10),
  (-40259329955571068637926400000, .moment false 1 11),
  (3251591310627498322941608750106354, .moment false 1 12),
  (40259329955571068637926400000, .moment false 2 1),
  (-40259329955571068637926400000, .moment false 2 2),
  (40259329955571068637926400000, .moment false 2 3),
  (-40259329955571068637926400000, .moment false 2 4),
  (40259329955571068637926400000, .moment false 2 5),
  (-40259329955571068637926400000, .moment false 2 6),
  (40259329955571068637926400000, .moment false 2 7),
  (-40189574576747655526065984000, .moment false 2 8),
  (39631531546160350631182656000, .moment false 2 9),
  (-37120337908517478604207680000, .moment false 2 10),
  (2996600367461877009903557731320, .moment false 2 11),
  (-40259329955571068637926400000, .moment false 3 1),
  (40259329955571068637926400000, .moment false 3 2),
  (-40259329955571068637926400000, .moment false 3 3),
  (40259329955571068637926400000, .moment false 3 4),
  (-40259329955571068637926400000, .moment false 3 5),
  (40259329955571068637926400000, .moment false 3 6),
  (-40237856396033911307249911200, .moment false 3 7),
  (39878275342803570656933241600, .moment false 3 8),
  (-37602886584001250713341571200, .moment false 3 9),
  (28265526669951418855591584000, .moment false 3 10),
  (40259329955571068637926400000, .moment false 4 1),
  (-40259329955571068637926400000, .moment false 4 2),
  (40259329955571068637926400000, .moment false 4 3),
  (-40259329955571068637926400000, .moment false 4 4),
  (40259329955571068637926400000, .moment false 4 5),
  (-40259329955571068637926400000, .moment false 4 6),
  (40173435717422439315220444800, .moment false 4 7),
  (-39153643777441555385116262400, .moment false 4 8),
  (33935230677810326372225625600, .moment false 4 9),
  (-40259329955571068637926400000, .moment false 5 1),
  (40259329955571068637926400000, .moment false 5 2),
  (-40259329955571068637926400000, .moment false 5 3),
  (40259329955571068637926400000, .moment false 5 4),
  (-40259329955571068637926400000, .moment false 5 5),
  (40259329955571068637926400000, .moment false 5 6),
  (-40044594360199495331161512000, .moment false 5 7),
  (37843891404364351065203136000, .moment false 5 8),
  (40259329955571068637926400000, .moment false 6 1),
  (-40259329955571068637926400000, .moment false 6 2),
  (40259329955571068637926400000, .moment false 6 3),
  (-40259329955571068637926400000, .moment false 6 4),
  (40259329955571068637926400000, .moment false 6 5),
  (-40259329955571068637926400000, .moment false 6 6),
  (39829858764827922024396624000, .moment false 6 7),
  (-40259329955571068637926400000, .moment false 7 1),
  (40259329955571068637926400000, .moment false 7 2),
  (-40237609124837884510197770400, .moment false 7 3),
  (40172446632638332127011881600, .moment false 7 4),
  (-40042121648239227360640104000, .moment false 7 5),
  (39824913340907386083353808000, .moment false 7 6),
  (40259329955571068637926400000, .moment false 8 1),
  (-40189985140242945302303500800, .moment false 8 2),
  (39877528863721225609228665600, .moment false 8 3),
  (-39148194480140436536872857600, .moment false 8 4),
  (37828215343635105063407040000, .moment false 8 5),
  (-40259329955571068637926400000, .moment false 9 1),
  (39635226617617958617320307200, .moment false 9 2),
  (-37605070035317109977877456000, .moment false 9 3),
  (33927136711760327926400294400, .moment false 9 4),
  (-528095046250421369270616640, .moment false 10 0),
  (40259329955571068637926400000, .moment false 10 1),
  (-37138813265805518534895936000, .moment false 10 2),
  (28291280198292323001399456000, .moment false 10 3),
  (-40259329955571068637926400000, .moment false 11 1),
  (2997011335266678097341986785080, .moment false 11 2),
  (3251589833280251287589966565239106, .moment false 12 1),
  (387396993575439835074964800, .moment true 1 8),
  (4403397675438419629184311560, .moment true 1 9),
  (-1921783468747360298265711133608, .moment true 1 10),
  (-11907896245942866473807669496792, .moment true 1 11),
  (268571954888223882334446312660432, .moment true 1 12),
  (213298285596394483806427305117512825, .moment true 1 13),
  (-774793987150879670149929600, .moment true 2 8),
  (-8806795350876839258368623120, .moment true 2 9),
  (1983250310212639287135927665208, .moment true 2 10),
  (11537868365913858248627793976992, .moment true 2 11),
  (533081620155776833973029449842976, .moment true 2 12),
  (1162190980726319505224894400, .moment true 3 8),
  (13210193026315258887552934680, .moment true 3 9),
  (-400271007521273323731142320936, .moment true 3 10),
  (4124995045641510070273870594968, .moment true 3 11),
  (-156039034384447601143680000, .moment true 4 8),
  (14512397829430463843348160000, .moment true 4 10),
  (344674662564239278907328000, .moment true 5 7),
  (-3337453985811193348531200000, .moment true 5 8),
  (28899929559525851474724384000, .moment true 5 9),
  (347804103400205359057920000, .moment true 6 6),
  (-4502676699186873186849408000, .moment true 6 7),
  (35743824808339758167002176000, .moment true 6 8),
  (345874361089436677003968000, .moment true 7 5),
  (-4509874890338057575429248000, .moment true 7 6),
  (38747526296109117593747256000, .moment true 7 7),
  (387530864696584878068923200, .moment true 8 1),
  (-775061729393169756137846400, .moment true 8 2),
  (1162592594089754634206769600, .moment true 8 3),
  (-156438933892846733842560000, .moment true 8 4),
  (-3343521032638620190334208000, .moment true 8 5),
  (35777229747274699051781952000, .moment true 8 6),
  (4402585414473845735258439240, .moment true 9 1),
  (-8805170828947691470516878480, .moment true 9 2),
  (13207756243421537205775317720, .moment true 9 3),
  (28925283188358356487833376000, .moment true 9 5),
  (-1921711206024826753697823910632, .moment true 10 1),
  (1983175949080911530563509847032, .moment true 10 2),
  (-400218033306610108894828714344, .moment true 10 3),
  (14497841487324735413108928000, .moment true 10 4),
  (-11909186804398217807305282926168, .moment true 11 1),
  (11539159421252283282103324111968, .moment true 11 2),
  (4124437638200282173064494179672, .moment true 11 3),
  (268582784681208123855318799598928, .moment true 12 1),
  (533072074722847140452748764633184, .moment true 12 2),
  (213298279179830580327065835316777745, .moment true 13 1)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checked14 : verified 7 14 cert14 = true := by decide +kernel

end JaegerOrder7

namespace JaegerOrder7
open JaegerFieldCounting
def cert15 : Certificate := [
  (18917485183078512082638450264603773181849318986258332804636380944460631846191, .marg false false 0),
  (18054210634190771232341145563872808398769440603396746058951184888309261069829, .marg false true 0),
  (692293462130750379915669282294164220819668546974222763667356416082744580918, .marg false false 1),
  (693537373306780677140279419082717562110974525107040692078467844962816897314, .marg false true 1),
  (715582605452387719369746376341038873794565932666399101367863091001966889528, .zero false 1 0),
  (2945787351389213983120229848312465390410978108111306877404267952756786868040, .zero false 1 1),
  (1157694273387837880914421292713058591309331993722937240175913015453034655775, .zero false 1 2),
  (636355441635321819562125226438741658017042803760329126043408329449948686182, .zero false 1 3),
  (359720999399720363201642186778694288036397044564984299017263730509733908350, .zero false 1 4),
  (154276642260087016598931681158023893617009374880369547975997867353688579902, .zero false 1 5),
  (27359309826913967395482220326055956321154067907911154092365131543750, .marg false false 2),
  (256020004934902875616214044341022259748654516821236490557864749410, .marg false true 2),
  (1152096003303254547441286701504149151437829517074728420401901292515925161173, .zero false 2 1),
  (200985186488255652683574495952408564567682491401968731327213349121232849896, .zero false 2 2),
  (59948986741229565595424880830631014695880206662895853398303745982195767685, .zero false 2 3),
  (30172818921636851558181428633380547448757769111379007111473908106785419699, .zero false 2 4),
  (11389784921337065874071086291410742677026225020034960659743907246333942695, .zero false 2 5),
  (634245591761392380817404054961598215044543213560738853861467083428991265682, .zero false 3 1),
  (59756424879932887211664852936206927143074464637198866349749440969761612375, .zero false 3 2),
  (854814602694552328830271277142484794202050616425082238359015781726059200, .zero false 3 3),
  (126678443990021903052455607145604035009736095124302802283989731190288286, .zero false 3 4),
  (-6040367104643343450950620071986379967008040966681683371041652418750, .marg false false 4),
  (-56523897193420115395787516283082836567884763454039225188100009610, .marg false true 4),
  (359480197324902282051406077381611270772597462818515201414973506764286838874, .zero false 4 1),
  (30101213241000380130487178290589310057367951426154456076000409247469861833, .zero false 4 2),
  (111561885869936782174691499371299544992901087678160303688779458085993642, .zero false 4 3),
  (-6266477103212880371574440074681057291976256403937147454449628712500, .marg false false 5),
  (-58639765002799478004185979459454921359195957807933741638991453820, .marg false true 5),
  (154510443761693121305683467547364614153962360182298363616494852944199464586, .zero false 5 1),
  (11392065149418193614382651828058271762793289480588300618653913490790441365, .zero false 5 2),
  (-5329735680567655986132900063517394088536506735307367680330869781250, .marg false false 6),
  (-49874026935370690055106632014484855795192438341799316342441184950, .marg false true 6),
  (-4263788544454124788906320050813915270829205388245894144264695825000, .marg false false 7),
  (-39899221548296552044085305611587884636153950673439453073952947960, .marg false true 7),
  (-3197841408340593591679740038110436453121904041184420608198521868750, .marg false false 8),
  (-29924416161222414033063979208690913477115463005079589805464710970, .marg false true 8),
  (-2131894272227062394453160025406957635414602694122947072132347912500, .marg false false 9),
  (-19949610774148276022042652805793942318076975336719726536976473980, .marg false true 9),
  (-1065947136113531197226580012703478817707301347061473536066173956250, .marg false false 10),
  (-9974805387074138011021326402896971159038487668359863268488236990, .marg false true 10),
  (1065947136113531197226580012703478817707301347061473536066173956250, .marg false false 12),
  (9974805387074138011021326402896971159038487668359863268488236990, .marg false true 12),
  (2131894272227062394453160025406957635414602694122947072132347912500, .marg false false 13),
  (19949610774148276022042652805793942318076975336719726536976473980, .marg false true 13),
  (3197841408340593591679740038110436453121904041184420608198521868750, .marg false false 14),
  (29924416161222414033063979208690913477115463005079589805464710970, .marg false true 14),
  (-6271650429859145212033573510102720301785752430596853665247197461400, .marg false false 15),
  (-10495539752764973448895808255305047687978803868169308356437940338440, .marg false true 15),
  (10535438974313270000939893560916635572614957818842747809511893286400, .zero false 15 15),
  (5330454672524049666258527579442500979402473277478446274207342061768186299185, .marg true false 0),
  (5308205081874235710534928197497237274707200074155498972189917111873094727915, .marg true true 0),
  (132211797128954481297093383621387161296103165480164056466790710932957274331785, .zero true 0 2),
  (2816857459097467405451550314665225429459585629356263066835629721781400454684, .zero true 1 2),
  (132130539856741729173394144316365273173043594201127083180075528325367540303555, .zero true 2 0),
  (2808099677291053594821606640231458361353837511054305570401721248416862376484, .zero true 2 1),
  (56127719941072149714015516917763118727788014450403429513645008203449095, .marg true false 3),
  (58080889308440022582141306201205306505796641267461616199013454191839405, .marg true true 3),
  (3018004441865583599836934053618750301988053896948109015263066023587880, .marg true false 4),
  (2939259400880884396585510784791423075439679971277400273326193939284840, .marg true true 4),
  (17264697037930217887487315027648039248161373054141632878040129248100, .marg true false 5),
  (3923980273623840873662335170004080768619280512638118497796934195100, .marg true true 5),
  (6231751208310848659989488204491132417149598479923414212173244513440, .moment false 0 0),
  (9974805387074138011021326402896971159038487668359863268488236990, .moment false 0 1),
  (-1209067319645350061941978957926905595034968202225437971937968120, .moment false 0 10),
  (1065947136113531197226580012703478817707301347061473536066173956250, .moment false 1 0),
  (-10535438974313270000939893560916635572614957818842747809511893286400, .moment false 1 1),
  (10535438974313270000939893560916635572614957818842747809511893286400, .moment false 1 2),
  (-10535438974313270000939893560916635572614957818842747809511893286400, .moment false 1 3),
  (10535438974313270000939893560916635572614957818842747809511893286400, .moment false 1 4),
  (-10535438974313270000939893560916635572614957818842747809511893286400, .moment false 1 5),
  (10535438974313270000939893560916635572614957818842747809511893286400, .moment false 1 6),
  (-10535438974313270000939893560916635572614957818842747809511893286400, .moment false 1 7),
  (10535438974313270000939893560916635572614957818842747809511893286400, .moment false 1 8),
  (-10535438974313270000939893560916635572614957818842747809511893286400, .moment false 1 9),
  (10535438974313270000939893560916635572614957818842747809511893286400, .moment false 1 10),
  (-10535438974313270000939893560916635572614957818842747809511893286400, .moment false 1 11),
  (104743949502072075667396979938186642899305258905887870865318547986610343, .moment false 1 12),
  (889608743941158496431440135777893649301443332998412315216882976212710513, .moment false 1 13),
  (10535438974313270000939893560916635572614957818842747809511893286400, .moment false 2 1),
  (-10535438974313270000939893560916635572614957818842747809511893286400, .moment false 2 2),
  (10535438974313270000939893560916635572614957818842747809511893286400, .moment false 2 3),
  (-10535438974313270000939893560916635572614957818842747809511893286400, .moment false 2 4),
  (10535438974313270000939893560916635572614957818842747809511893286400, .moment false 2 5),
  (-10535438974313270000939893560916635572614957818842747809511893286400, .moment false 2 6),
  (10535438974313270000939893560916635572614957818842747809511893286400, .moment false 2 7),
  (-10535438974313270000939893560916635572614957818842747809511893286400, .moment false 2 8),
  (10535438974313270000939893560916635572614957818842747809511893286400, .moment false 2 9),
  (460457538620378752923993473792323572532017979545941714998338713433900, .moment false 2 10),
  (292483496092534934019540650271593701590830228599363356047388103250220, .moment false 2 11),
  (-102286073343455074226637599655959725663541968267996741457087754346069926, .moment false 2 12),
  (620921786797443088512661403682079133867863893391128872304212350694748589, .moment false 2 13),
  (-10535438974313270000939893560916635572614957818842747809511893286400, .moment false 3 1),
  (10535438974313270000939893560916635572614957818842747809511893286400, .moment false 3 2),
  (-10506884149397325987873375768288502329349372771464698481224065709760, .moment false 3 3),
  (10421219674649493948673822390404102599552617629330550496360582979840, .moment false 3 4),
  (-10249890725153829870274715634635303139959107345062254526633617520000, .moment false 3 5),
  (9964342475994389739609537708353970707303256871281761243755341753600, .moment false 3 6),
  (-9536020102255229543611770818931972058319481160611021319437928104000, .moment false 3 7),
  (10384146906760611374405205180054599948636545830335312633608434670080, .moment false 3 8),
  (-6557696436152056633982450700945532465505162273532612260836772896080, .moment false 3 9),
  (-451980083539680143119572001800385783106986528448627981165248109200500, .moment false 3 10),
  (52661316617587329181067352826038016464516037813127094290408432563412919, .moment false 3 12),
  (10535438974313270000939893560916635572614957818842747809511893286400, .moment false 4 1),
  (-10535438974313270000939893560916635572614957818842747809511893286400, .moment false 4 2),
  (10421219674649493948673822390404102599552617629330550496360582979840, .moment false 4 3),
  (-10078561775658165791875608878866503680365597060793958556906652060160, .moment false 4 4),
  (9393245977675509478279181855791305841991555923720774677998790220800, .moment false 4 5),
  (-8251052981037748955618470150665976111368154028598801546485687155200, .moment false 4 6),
  (6537763486081108171627402592977981515433051185915841849216032556800, .moment false 4 7),
  (-7298375451751919203726462829361686258757351887840809957224735851520, .moment false 4 8),
  (200580117519293528682347809498973015463385215809130448647324159099480, .moment false 4 10),
  (-10535438974313270000939893560916635572614957818842747809511893286400, .moment false 5 1),
  (10535438974313270000939893560916635572614957818842747809511893286400, .moment false 5 2),
  (-10249890725153829870274715634635303139959107345062254526633617520000, .moment false 5 3),
  (9393245977675509478279181855791305841991555923720774677998790220800, .moment false 5 4),
  (-7679956482718868694288114298103311246056453081037814980729135622400, .moment false 5 5),
  (4972222489801856591914205617012763875101125198629046069549567520000, .moment false 5 6),
  (-1575489744474589857603760213129439118882429224298630331994568393600, .moment false 5 7),
  (4299923163318072111708346401624048930658944547037461186936087509600, .moment false 5 9),
  (10535438974313270000939893560916635572614957818842747809511893286400, .moment false 6 1),
  (-10535438974313270000939893560916635572614957818842747809511893286400, .moment false 6 2),
  (9964342475994389739609537708353970707303256871281761243755341753600, .moment false 6 3),
  (-8251052981037748955618470150665976111368154028598801546485687155200, .moment false 6 4),
  (4824473991124467387636335035289986919497948343232882151946377958400, .moment false 6 5),
  (-3247501522397192565951996846420002577961147419152897452633448774400, .moment false 6 7),
  (7147083384199260577191774448499650634778939899333374781321277235200, .moment false 6 8),
  (-10535438974313270000939893560916635572614957818842747809511893286400, .moment false 7 1),
  (10535438974313270000939893560916635572614957818842747809511893286400, .moment false 7 2),
  (-9536020102255229543611770818931972058319481160611021319437928104000, .moment false 7 3),
  (6537763486081108171627402592977981515433051185915841849216032556800, .moment false 7 4),
  (-541250253732865427658666141070000429660191236525482908772241462400, .moment false 7 5),
  (-6350219994622365855787279062598318645627861382472339722300429568000, .moment false 7 6),
  (2725192242141932976697426895298374954059727476031583455408022542400, .moment false 7 7),
  (10535438974313270000939893560916635572614957818842747809511893286400, .moment false 8 1),
  (-10535438974313270000939893560916635572614957818842747809511893286400, .moment false 8 2),
  (10384146906760611374405205180054599948636545830335312633608434670080, .moment false 8 3),
  (-8125767044345298747682538087009237210135142278059327895802597396480, .moment false 8 4),
  (11284041347166158296972150736737405391667891850425964474210584960000, .moment false 8 6),
  (-10535438974313270000939893560916635572614957818842747809511893286400, .moment false 9 1),
  (10535438974313270000939893560916635572614957818842747809511893286400, .moment false 9 2),
  (-4847615957636064406328713482612378725537388232441923422220049187760, .moment false 9 3),
  (877177130920000490447990682925222855332809505861632453012319434400, .moment false 9 5),
  (4951177457419624913499083242599778058601613205157849249210019046400, .moment false 9 6),
  (-129205713468306811785040001539815614267551678431693761947415025000, .moment false 10 0),
  (10535438974313270000939893560916635572614957818842747809511893286400, .moment false 10 1),
  (447773170388227771118001882288278250428557058570094064171255659254100, .moment false 10 2),
  (-464824181231343473761154409316565759526902468607640405484425510262700, .moment false 10 3),
  (232700024550322690651497571318751445445461014801503233630182146006440, .moment false 10 4),
  (-10535438974313270000939893560916635572614957818842747809511893286400, .moment false 11 1),
  (565832180923461889599973759106159794901855398298838743070502270199220, .moment false 11 2),
  (104445958815971959435548669278148415180351690321823355827640064012503309, .moment false 12 1),
  (-105269531786234127796422760960469755220026384581014449692909458118797058, .moment false 12 2),
  (53609169915687041850144753214393444315024943684303423584263740342872557, .moment false 12 3),
  (884433228244781878429125540704715997731763982376908462450843645144820219, .moment false 13 1),
  (648681973054883556143774823306908439988985044077523669691403531035153327, .moment false 13 2),
  (-3923980273623840873662335170004080768619280512638118497796934195100, .moment true 1 10),
  (-2896095617871022146975225097921378186984867885638380969850427663138740, .moment true 1 11),
  (-23068759195928583320776890904928498931249354125966928739953724577297925, .moment true 1 12),
  (587796779577075642633904695283733795889935728510750980424752615722323336, .moment true 1 13),
  (84871353019972329073885472372063795840992261000174805715458477522037730563, .moment true 1 14),
  (3923980273623840873662335170004080768619280512638118497796934195100, .moment true 2 10),
  (2896095617871022146975225097921378186984867885638380969850427663138740, .moment true 2 11),
  (23068759195928583320776890904928498931249354125966928739953724577297925, .moment true 2 12),
  (-3923980273623840873662335170004080768619280512638118497796934195100, .moment true 3 10),
  (1843722117845805237133336884512456268616828676356101646607501112103236, .moment true 3 11),
  (394704648082801718918998272018518138739200678155934510692433515920, .moment true 4 8),
  (2852861800383680058104234407027286291100023155580944369670404753440, .moment true 4 9),
  (-24533029429282908049899234083943926305849315406729227085076811117800, .moment true 4 10),
  (287710121519582582179236837493468856800794320168287616612338735214760, .moment true 4 11),
  (-1973523240414008594594991360092590693696003390779672553462167579600, .moment true 5 8),
  (-6306958258055929326344072143801586051316455688092719382641008709200, .moment true 5 9),
  (83230824837522017274843031961269368575740361358808477353522766344600, .moment true 5 10),
  (5920569721242025783784974080277772081088010172339017660386502738800, .moment true 6 8),
  (608625774771212634260874803983482148282863354849482758134019084800, .moment true 7 7),
  (179148531229110306386551460140580236575062125683680694657611291760, .moment true 8 4),
  (-895742656145551531932757300702901182875310628418403473288056458800, .moment true 8 5),
  (2687227968436654595798271902108703548625931885255210419864169376400, .moment true 8 6),
  (1617870373687918703132158957039461566621432632548981408041331617760, .moment true 9 4),
  (-4044675934219796757830397392598653916553581581372453520103329044400, .moment true 9 5),
  (-17264697037930217887487315027648039248161373054141632878040129248100, .moment true 10 1),
  (17264697037930217887487315027648039248161373054141632878040129248100, .moment true 10 2),
  (-17264697037930217887487315027648039248161373054141632878040129248100, .moment true 10 3),
  (-5476667048459266751433325243332439948426037036337989846070021147000, .moment true 10 4),
  (55995364051819237728811912401267817569239861584531945541477332283400, .moment true 10 5),
  (-2828092774448351203074573588314621870258278793352551053604624601858780, .moment true 11 1),
  (2828092774448351203074573588314621870258278793352551053604624601858780, .moment true 11 2),
  (2001595025532778629950160423050694047743070533265230382053271734026252, .moment true 11 3),
  (73623439869146456969968486928887377903042040449858914901761796702360, .moment true 11 4),
  (-21051136643188540896546471066162885694310018308599469100438864450769135, .moment true 12 1),
  (21051136643188540896546471066162885694310018308599469100438864450769135, .moment true 12 2),
  (560057751459356778161701819764322246499507014988952729897098892232344392, .moment true 13 1),
  (85006955897174667910352149187657441056032068436470172609445730423025832233, .moment true 14 1)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checked15 : verified 7 15 cert15 = true := by decide +kernel

end JaegerOrder7

namespace JaegerOrder7
open JaegerFieldCounting
def cert16 : Certificate := [
  (96910662653447768460488572166912739626041585273706096111869156852865778899877689989359439881198, .marg false false 0),
  (99309051633760091690002294779911552818298083151854292968373010145690588692819932089575803430546, .marg false true 0),
  (1443701776390570962295543336926632266870223472684110630023208585040748370967578289039338283930, .zero false 0 1),
  (3489829158030777977664820320405120400644522979314210952982431273991219064969459118984165631614, .marg false false 1),
  (3532961917711836829881155750340728605807495027916826479238298025671034903706176465508841981880, .marg false true 1),
  (13676751266664925145359329425641250697599670232916411254940683556091159579879655785119595105795, .zero false 1 1),
  (5259368537871081785096281493037015605645097146479849636367241625483323890799072782930180141416, .zero false 1 2),
  (2937534311938753793254740308304069219984116507535733361660927301282284962216637249671559403375, .zero false 1 3),
  (1674496333314085254535661708903188769087308507775779796511628890269166672252209531259602643878, .zero false 1 4),
  (723948334540480465654431367665161994129939550395927080259784998066987222147560195480802268201, .zero false 1 5),
  (51261159559083648851291862677990730605532311878744566836581959008487936538556407252032, .marg false false 2),
  (5262325636214628383550587074700057965534078938502322413085597701525996182179115619873450889630, .zero false 2 1),
  (819555175636950528364519978127647805459684712104697569996492877850120479242262822249717266784, .zero false 2 2),
  (242749759910584785296032345414644675946793143125863250561307304933422405292691039847451907546, .zero false 2 3),
  (125625641293880836002676107703200126583169232976797950388406141444593843598990234897027950024, .zero false 2 4),
  (48489084840550540042929421450745589308509723168876505257529918937426315839147303215324399774, .zero false 2 5),
  (11782153312036378981257477871099070156331611992713159444428786461642167231846584171136, .marg false false 3),
  (2941961166160730286776977963464706996496007654181001882555359113646281763669263334850838551202, .zero false 3 1),
  (241737849295160670337319937603591726561024883089470050456277520195000232541785761110068442412, .zero false 3 2),
  (513211928524620844116195022996019757709255730722984150834279350742764109239270281099965920, .zero false 3 3),
  (47492082484798417591372654006476064255349018748345747058770062934777129479290625544676752, .zero false 3 4),
  (1679773889993439363181593895129027552841943620611184451610578322354347247405519793086753320760, .zero false 4 1),
  (125213888547689087738675720330276311436705159049459656173417131922733197180008296488564825248, .zero false 4 2),
  (42401252846179550397017257027589027317522045220074936607892992700859162652112259008513768, .zero false 4 3),
  (-2549869000366082018331842225834873392041916028273743461853991099907633206892171201216, .marg false false 5),
  (727354126109197946579713272206587606067044304742689071614728096586015399683932640374729313798, .zero false 5 1),
  (48382328608571943781291788764456982274838771895638685157834085293649592206578659477422008412, .zero false 5 2),
  (-2581842279367537592229420184779511302913914975336737110278492555705848043342229774272, .marg false false 6),
  (-2110236414096067877240145290346102117551930506157580796017096082682179205703865821696, .marg false false 7),
  (-1582677310572050907930108967759576588163947879618185597012822062011634404277899366272, .marg false false 8),
  (-1055118207048033938620072645173051058775965253078790398008548041341089602851932910848, .marg false false 9),
  (-527559103524016969310036322586525529387982626539395199004274020670544801425966455424, .marg false false 10),
  (527559103524016969310036322586525529387982626539395199004274020670544801425966455424, .marg false false 12),
  (1055118207048033938620072645173051058775965253078790398008548041341089602851932910848, .marg false false 13),
  (1582677310572050907930108967759576588163947879618185597012822062011634404277899366272, .marg false false 14),
  (2110236414096067877240145290346102117551930506157580796017096082682179205703865821696, .marg false false 15),
  (-6097076088214610281990471727895521284133500818085837639645990138663932475430534206080, .marg false false 16),
  (-8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .marg false true 16),
  (8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .zero false 16 16),
  (24304735838133123856152785685840851042427644840908670039615382501487743911295215108002857038880, .marg true false 0),
  (24042746607115567313080353362896282270054817476394079022193464181333116003249522068147233216352, .marg true true 0),
  (674166261475241515083788374493360668510942293946917051874747816531163234447384647521042452494592, .zero true 0 2),
  (13012272020680489875551062764576801067844061897986800080811787535565379146319311397866494288524, .zero true 1 2),
  (674818538204785921364185268736021461459741238632185660985911891188132551149926316172931975338272, .zero true 2 0),
  (13063567784465599888922272899781670669238111568442695824475105532834660432531489297952564870448, .zero true 2 1),
  (190305179317797972688446074545564726313666020962628613210195337614164122008593198038674856, .marg true false 3),
  (188348729034374486232241632558261997386437931705122436313985659432364149665658702143019584, .marg true true 3),
  (6083628515345943794788607346798455120958383444213442989386144340585645082909486624496800, .marg true false 4),
  (6180991323560371949758457507367738993715860865252281334475899049199057531945089079026400, .marg true true 4),
  (501079019672430390247935727849800491878887012009744340684942915487137054580303892943200, .marg true false 5),
  (507303780984449278043242780403533189448123115904423667035682162993888691475295494671600, .marg true true 5),
  (6097076088214610281990471727895521284133500818085837639645990138663932475430534206080, .moment false 0 0),
  (527559103524016969310036322586525529387982626539395199004274020670544801425966455424, .moment false 1 0),
  (-8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 1 1),
  (8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 1 2),
  (-8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 1 3),
  (8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 1 4),
  (-8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 1 5),
  (8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 1 6),
  (-8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 1 7),
  (8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 1 8),
  (-8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 1 9),
  (8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 1 10),
  (-8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 1 11),
  (8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 1 12),
  (399879196161195071087456796346992096689916184731591505851695273258798608291714021659967620, .moment false 1 13),
  (2308041892437929295139477582670241840914735225908515242205707224496229693065027415219986388, .moment false 1 14),
  (8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 2 1),
  (-8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 2 2),
  (8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 2 3),
  (-8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 2 4),
  (8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 2 5),
  (-8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 2 6),
  (8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 2 7),
  (-8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 2 8),
  (8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 2 9),
  (14327980841567528133384969918721431855922062505577057816284040686246854826219590986700, .moment false 2 10),
  (2863052702643146514460082038066029245811216521041682698157758046500278421039999486208880, .moment false 2 11),
  (-32440062518671944183754725537015580627833579381776764917605020272810145316769008771524416, .moment false 2 12),
  (-159783936699224037625120619988265966831295928370419145252552355306181661599843218368109280, .moment false 2 13),
  (3269025396482430852655008662121544777652343268453539288138683408787829482124941912989372272, .moment false 2 14),
  (-8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 3 1),
  (8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 3 2),
  (-8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 3 3),
  (8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 3 4),
  (-8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 3 5),
  (8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 3 6),
  (-8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 3 7),
  (8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 3 8),
  (-3234305958496477839408652724133571110244749881040352257396763879531419789685088031019440, .moment false 3 11),
  (34270932945075142166549528899269452976749655338882075056991182335625924641259072952535288, .moment false 3 12),
  (8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 4 1),
  (-8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 4 2),
  (8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 4 3),
  (-8726241874305103294216428253815566099701446875906587775981121173335449328574747882880, .moment false 4 4),
  (8691722948186735956919527905765234774213578576401684341236164898610620712632273481600, .moment false 4 5),
  (-8605425632890817613677277035639406460493907827639425754373774211798549172776087478400, .moment false 4 6),
  (8466882371150741063266442233648438430472846978619561233217070212865680468747084414680, .moment false 4 7),
  (-8403201349577347814434232756032859514381963897484224747175244431862350709034016002240, .moment false 4 8),
  (-9290452967932147182844132194641783991502820737072920517947360316403737993093137580800, .moment false 4 9),
  (-20120626383717595259774454481039968638842954050613140639020345526033504834116560771560, .moment false 4 10),
  (2055538917885728937478905190155897697930040676139491392282269942848998677434510129786480, .moment false 4 11),
  (-8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 5 1),
  (8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 5 2),
  (-8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 5 3),
  (8691722948186735956919527905765234774213578576401684341236164898610620712632273481600, .moment false 5 4),
  (-8519128317594899270435026165513578146774237078877167167511383524986477632919901475200, .moment false 5 5),
  (8087641741115307554223771814884436578175883335065874233199430090926119933638971459200, .moment false 5 6),
  (-7394925432414924802169597804929596428070579089966551627415910096261776413493956140600, .moment false 5 7),
  (7076520324547958558008550416851701847616163684289869197206781191245127614928614078400, .moment false 5 8),
  (11238106393458397260498209677605333044071094518520393085364030688781226805528040310200, .moment false 5 9),
  (16894933608133893116958001474335726254208484566630045186299991534166371569215859660700, .moment false 5 10),
  (8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 6 1),
  (-8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 6 2),
  (8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 6 3),
  (-8605425632890817613677277035639406460493907827639425754373774211798549172776087478400, .moment false 6 4),
  (8087641741115307554223771814884436578175883335065874233199430090926119933638971459200, .moment false 6 5),
  (-6793182011676532405590008762997011872380822103631995430263569788745046835796181411200, .moment false 6 6),
  (4715033085575384149427486733132491422064909368334027612913009804752016275361135455400, .moment false 6 7),
  (-3759817761974485416944344568898807680701663151303980322285623089702069879665109268800, .moment false 6 8),
  (-6821211717593245735660370842153817938824835663374380521691671752588054666753845534400, .moment false 6 9),
  (-8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 7 1),
  (8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 7 2),
  (-8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 7 3),
  (8451252476816229417365824878543798935624464332255794878251644003267763350232415641000, .moment false 7 4),
  (-7316775960742366572666511029406398953828665858147719852588779048272190820920612272200, .moment false 7 5),
  (4480584670557709460918226406562898999339169672877532288431616660783259497641103850200, .moment false 7 6),
  (-1584084146965066553070596306083543473234477764805756595371111556849037589052888520400, .moment false 7 8),
  (3569921761457792388790771887742750458971233020750748969410218445828587867786169012600, .moment false 7 9),
  (8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 8 1),
  (-8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 8 2),
  (8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 8 3),
  (-8278162194901254647229293915195743555594902726574093907451834755079013760916665812800, .moment false 8 4),
  (6451324551167492721983856212666122053680857829739214998589732807328442874341863131200, .moment false 8 5),
  (-1884230441833087908870261956342068298895745587652017726434477937952015657904856427200, .moment false 8 6),
  (-4866361957212512192200240878057837391394833501196691138110615572411632477133330993200, .moment false 8 7),
  (4166020602520462362001021027454612798185208581222081832296094016504683649812072544000, .moment false 8 8),
  (-8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 9 1),
  (8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 9 2),
  (-9439513423618663670671698609596433138103812582548664805084379005919134520178373663440, .moment false 9 4),
  (12263371438505289144807432423710294329159185034277244269235291325592130222252364212480, .moment false 9 5),
  (-10366994676174358866612738498180816294211534154429291882404417673991210647039946376200, .moment false 9 6),
  (10107585788420464425450705591955695739966722777057742957254918246323029493713070366040, .moment false 9 7),
  (-55953238252547254320761428153116344025998157360238884742877547646875963787602502848, .moment false 10 0),
  (8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 10 1),
  (45807878908731332031579826274159858627056394409613047432748418263709386046095746146100, .moment false 10 2),
  (-33878873105249668812508832074782612708563053914087708747976072555960544860941267675000, .moment false 10 3),
  (-6477712976027144637143428872654194330478783348967576766024726496687073482966923334360, .moment false 10 4),
  (19956793010276555640308182490449183801959597144631538724286272138203495260567662471900, .moment false 10 5),
  (-8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 11 1),
  (2464348014508545655212927921103443511979862751931645388519227194675819289163296269718040, .moment false 11 2),
  (-2835343126648584216963079851937683049128383475705917547843740852006697420311398626288720, .moment false 11 3),
  (1899689269125104594169402654050919565717931239446651359531573125241803816576938530055600, .moment false 11 4),
  (8734871605834695128540653340828148931073413950782813634667360242016656482560366483200, .moment false 12 1),
  (-31030347517696275680360513977170700607150075413198525594527764534976132069090713241183144, .moment false 12 2),
  (32872990087424493560985395099528216920874375934380709755596060002458758538744710604424192, .moment false 12 3),
  (388805470965412426286415122335498029264266570284942412703874767633320113281500476530539220, .moment false 13 1),
  (-152224534282409828607933217822403166866237688518642860280073659240748779516041370163259260, .moment false 13 2),
  (2380555178654953570728563556321687529590073073111894145101673961520133119784028135174685106, .moment false 14 1),
  (3217941246245992266838731935139705335403521127102392905147741764643935728579794362170386148, .moment false 14 2),
  (-507303780984449278043242780403533189448123115904423667035682162993888691475295494671600, .moment true 1 11),
  (-93345951746980613239544142525340720338383474399197330047713093272393234241543142967200, .moment true 1 12),
  (-147565536744876694572754621833956979245085343497387824994582180506299719685445592700061184, .moment true 1 13),
  (2936339312002348884191127342445421297482425199014398223982756419026702598506144277307730808, .moment true 1 14),
  (374565654103019488241132933348188654509622909013987462665192014908744051579664446295899689951, .moment true 1 15),
  (424299780668093696543382466024276001538106701814533318398695878510878337461559740760, .moment true 2 9),
  (-4242997806680936965433824660242760015381067018145333183986958785108783374615597407600, .moment true 2 10),
  (530640268921194431353128816034868369532718984504222999547610436311987000035681280413400, .moment true 2 11),
  (147868911088054381565783140297164336586185089789185216317237248059434997696730607914704584, .moment true 2 13),
  (-1272899342004281089630147398072828004614320105443599955196087635532635012384679222280, .moment true 3 9),
  (12728993420042810896301473980728280046143201054435999551960876355326350123846792222800, .moment true 3 10),
  (77905057891592180158980990015167866568975778070406537759761051590490437015042120761010, .moment true 3 11),
  (-3301150281620695116501948342885040419656336260608020950169349442183039906558301708153760, .moment true 3 12),
  (2752826778253014000277978336309893723646716919692536621698954385321026397001439136793780, .moment true 3 13),
  (2825608232372328876173261626299064765766755076512556804083772503572905721963667989720, .moment true 4 9),
  (-767738248838364405995228015320634461940866819203220366297333613302278925201742359189320, .moment true 4 11),
  (18075696900807513427784249584133005756783375312158977672574193276353459745836520649977584, .moment true 4 12),
  (-4211201740934779289395712092154304587916160426503847862133698940682490712161748504000, .moment true 5 9),
  (-13617600194806160570051381046383033860516188645581980002078651252057210342030368280600, .moment true 5 10),
  (847490620929705033485019662817505396019797556069435359168216903820192584113341153839500, .moment true 5 11),
  (1976577090087958938227559129532276110210437992988734439486920623490883629285659512400, .moment true 6 9),
  (595879893347874354965214329056724351169376696033297710783682439057811920059800304080, .moment true 7 7),
  (321273996712632326424448239094769174598815000438685914394678885181820127026545041720, .moment true 9 2),
  (-963821990137896979273344717284307523796445001316057743184036655545460381079635125160, .moment true 9 3),
  (2371165323282523450408793687529420600922241746782364761532071281206652605189583000040, .moment true 9 4),
  (-3518358332861566177838622425612782692814491863665767545870086564152980560274869687200, .moment true 9 5),
  (-3212739967126323264244482390947691745988150004386859143946788851818201270265450417200, .moment true 10 2),
  (9638219901378969792733447172843075237964450013160577431840366555454603810796351251600, .moment true 10 3),
  (-8314641183727334721643222750527094664482287760196446721680389545093829931201080038400, .moment true 10 5),
  (-501079019672430390247935727849800491878887012009744340684942915487137054580303892943200, .moment true 11 1),
  (518749089491625168201280381000012796481821837033872065976650254172137161566763870237800, .moment true 11 2),
  (99254622596329635856584546809443009934381522102152658069961381816990904946628716649150, .moment true 11 3),
  (-772987936048578969994544616303899600355241528891395188722701520808111967298238229283200, .moment true 11 4),
  (819281933704603887549573837532846426632414498117353416677591121606614954248857196452500, .moment true 11 5),
  (-70680279276779111813378612600849218411739300096510901166829354740000427945839909178400, .moment true 12 1),
  (-3308806079525938921654269522460548988849585310396888734107263328912545912200153275678360, .moment true 12 3),
  (18677377596951286841964012108694097419592600545107976718109475817703009486694613320451136, .moment true 12 4),
  (-150302172152750273795533165809469248107760223124613912921601008594547426188033575569786056, .moment true 13 1),
  (150531883060399805908926646300422008067598375849927573350393203997452427578857555274615856, .moment true 13 2),
  (2981304481681080133415132405777343116397984427168481138968402184082621248456985719338313472, .moment true 14 1),
  (378546503562409189152694682714854721411886541019084984529935775563991093590044050903694317758, .moment true 15 1)]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
theorem checked16 : verified 7 16 cert16 = true := by decide +kernel

end JaegerOrder7

namespace JaegerOrder7
open JaegerFieldCounting
open JaegerFieldMatrix
instance : Fact (Nat.Prime 7) := ⟨by decide⟩
theorem through_16 (n : ℕ) (hn : n ≤ 16) : Good 7 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have small (m) (hm : m < n) : Good 7 m := ih m hm (by omega)
    have step (c : Certificate) (h : verified 7 n c = true) := good_of_verified (by decide : 4 ≤ 7) small c h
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

end JaegerOrder7

#print axioms JaegerOrder7.through_16
