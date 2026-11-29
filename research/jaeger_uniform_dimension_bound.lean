import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp

-- Credit: @menelikbaye-digitalmethod

namespace JaegerTorus
open Module Submodule

variable {F V I : Type*} [Field F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] [Fintype I]

/-- A separating family of linear measurements contains a full coordinate system. -/
theorem coordinates (f : I → Dual F V)
    (separates : ∀ x, (∀ i, f i x = 0) → x = 0) :
    ∃ s : Finset I, ∃ e : V ≃ₗ[F] (s → F),
      s.card = finrank F V ∧ ∀ x i, e x i = f i.val x := by
  classical
  let W := span F (Set.range f)
  have hker : W.dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    apply separates
    intro i
    exact (mem_dualCoannihilator x).mp hx (f i) (subset_span (Set.mem_range_self i))
  have full : W = ⊤ := by
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq W
    rw [hker,finrank_bot] at h
    apply Submodule.eq_top_of_finrank_eq
    rw [Subspace.dual_finrank_eq]
    omega
  obtain ⟨K, a, ha, hspan, hli⟩ := exists_linearIndependent' F f
  letI : Finite K := Finite.of_injective a ha
  letI := Fintype.ofFinite K
  let b : Basis K F (Dual F V) := Basis.mk hli (by rw [hspan]; exact full.ge)
  let s := Finset.univ.image a
  let equivIndex : K ≃ s := Equiv.ofInjective a ha |>.trans
    (Equiv.setCongr (by ext i; simp [s]))
  let e := (Module.evalEquiv F V).trans b.dualBasis.equivFun
  refine ⟨s,e.trans (LinearEquiv.piCongrLeft' F (fun _ : K => F) equivIndex),?_,?_⟩
  · have h := Module.finrank_eq_card_basis b
    rw [Subspace.dual_finrank_eq] at h
    simpa [s,Finset.card_image_of_injective _ ha] using h.symm
  · intro x i
    obtain ⟨k,rfl⟩ := equivIndex.surjective i
    change e x (equivIndex.symm (equivIndex k)) = _
    rw [Equiv.symm_apply_apply]
    change b.dualBasis.equivFun ((Module.evalEquiv F V) x) k = _
    rw [Basis.dualBasis_equivFun]
    change (b k) x = f (a k) x
    rw [show b k = f (a k) from Basis.mk_apply _ _ _]

end JaegerTorus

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

namespace JaegerTorus
open Finset Module

variable {F V I : Type*} [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype V] [Fintype I] [DecidableEq I]

/-- A dimension-d space contains at most (q-1)^d points on which all members of a
separating family of coordinates are nonzero. -/
theorem torus_upper (f : I → Dual F V)
    (separates : ∀ x, (∀ i, f i x = 0) → x = 0) :
    (univ.filter fun x : V => ∀ i, f i x ≠ 0).card ≤
      (Fintype.card F - 1) ^ finrank F V := by
  classical
  obtain ⟨s,e,hs,he⟩ := coordinates f separates
  let T := univ.filter fun x : V => ∀ i, f i x ≠ 0
  let proj (x : T) (i : s) : Nonzero F :=
    ⟨e x.val i,he x.val i ▸ (mem_filter.mp x.property).2 i.val⟩
  have inj : Function.Injective proj := by
    intro u v h
    apply Subtype.ext
    apply e.injective
    exact funext fun i => congrArg Subtype.val (congrFun h i)
  have h := Fintype.card_le_of_injective proj inj
  simpa only [Fintype.card_coe,Fintype.card_fun,card_nonzero,hs] using h

/-- Among the torus points in a basis of a separating family, each additional
nonzero functional can exclude at most (q-1)^(d-1) points. -/
theorem torus_lower (f : I → Dual F V)
    (separates : ∀ x, (∀ i, f i x = 0) → x = 0) (nonzero : ∀ i, f i ≠ 0) :
    (Fintype.card F - 1) ^ finrank F V ≤
      (univ.filter fun x : V => ∀ i, f i x ≠ 0).card +
      (Fintype.card I - finrank F V) * (Fintype.card F - 1) ^ (finrank F V - 1) := by
  classical
  obtain ⟨s,e,hs,he⟩ := coordinates f separates
  let U := s → Nonzero F
  let back (x : U) := e.symm (fun i => (x i).val)
  let bad (i : I) := univ.filter fun x : U => f i (back x) = 0
  let rest := (univ : Finset I) \ s
  let covered := rest.biUnion bad
  let T := univ.filter fun x : V => ∀ i, f i x ≠ 0
  have bound (i : I) : (bad i).card ≤ (Fintype.card F - 1) ^ (finrank F V - 1) := by
    let g := (f i).comp e.symm.toLinearMap
    have hn : g ≠ 0 := by
      intro hz
      apply nonzero i
      ext x
      have h := LinearMap.congr_fun hz (e x)
      simpa [g] using h
    have h := hyperplane_bound g hn
    rw [Fintype.card_coe,hs] at h
    exact h
  have hc : covered.card ≤ rest.card * (Fintype.card F - 1) ^ (finrank F V - 1) := by
    exact card_biUnion_le.trans ((sum_le_sum fun i _ => bound i).trans_eq (by simp))
  have maps : Set.MapsTo back ↑(univ \ covered) ↑T := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,fun i hz => ?_⟩
    by_cases hi : i ∈ s
    · have h := he (back x) ⟨i,hi⟩
      rw [hz] at h
      exact (x ⟨i,hi⟩).property (by simpa only [back,LinearEquiv.apply_symm_apply] using h)
    · exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr
        ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩,mem_filter.mpr ⟨mem_univ _,hz⟩⟩)
  have inject : Function.Injective back := by
    intro x y h
    have h' := e.symm.injective h
    exact funext fun i => Subtype.ext (congrFun h' i)
  have hg := card_le_card_of_injOn back maps inject.injOn
  have total := card_sdiff_add_card_eq_card (subset_univ covered)
  have hr : rest.card = Fintype.card I - finrank F V := by
    simp [rest,card_sdiff_of_subset,hs]
  rw [hr] at hc
  rw [card_univ,Fintype.card_fun,card_nonzero,Fintype.card_coe,hs] at total
  calc
    _ = (univ \ covered).card + covered.card := total.symm
    _ ≤ _ := Nat.add_le_add hg hc

end JaegerTorus

namespace JaegerTorus
open Finset Module Matrix

variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]

def sectionInputs (A : Matrix I I F) (t : Finset I) :=
  univ.filter fun x : I → Nonzero F => ∀ i ∈ t, A.mulVec (fun l => (x l).val) i = 0

private abbrev Free (t : Finset I) := {i : I // i ∉ t}

private def pad (t : Finset I) : (Free t → F) →ₗ[F] (I → F) where
  toFun x i := if h : i ∈ t then 0 else x ⟨i,h⟩
  map_add' _ _ := by funext i; by_cases h : i ∈ t <;> simp [h]
  map_smul' _ _ := by funext i; by_cases h : i ∈ t <;> simp [h]

private def coord (B : Matrix I I F) (t : Finset I) (i : I) : Dual F (Free t → F) :=
  (LinearMap.proj i).comp (B.mulVecLin.comp (pad t))

private theorem free_dim (t : Finset I) :
    finrank F (Free t → F) = Fintype.card I - t.card := by
  rw [finrank_fintype_fun_eq_card]
  simp [Free,Fintype.card_subtype_compl]

private theorem separating (A B : Matrix I I F) (hAB : A * B = 1) (t : Finset I)
    (x : Free t → F) (h : ∀ i, coord B t i x = 0) : x = 0 := by
  have hz : B.mulVec (pad t x) = 0 := funext h
  have undo := congrArg A.mulVec hz
  rw [Matrix.mulVec_mulVec,hAB,Matrix.one_mulVec,Matrix.mulVec_zero] at undo
  funext i
  simpa [pad,i.property] using congrFun undo i.val

private theorem section_card (A B : Matrix I I F) (hAB : A * B = 1) (hBA : B * A = 1)
    (t : Finset I) :
    (sectionInputs A t).card = (univ.filter fun x : Free t → F => ∀ i, coord B t i x ≠ 0).card := by
  classical
  let T := univ.filter fun x : Free t → F => ∀ i, coord B t i x ≠ 0
  let S := sectionInputs A t
  let read (x : S) (k : Free t) := A.mulVec (fun i => (x.val i).val) k.val
  have restore (x : S) : pad t (read x) = A.mulVec (fun i => (x.val i).val) := by
    funext i
    by_cases hi : i ∈ t
    · have h := (mem_filter.mp x.property).2 i hi
      simp [pad,hi,h]
    · simp [pad,hi,read]
  have inverse (x : S) : B.mulVec (pad t (read x)) = fun i => (x.val i).val := by
    rw [restore,Matrix.mulVec_mulVec,hBA,Matrix.one_mulVec]
  let back (z : T) (i : I) : Nonzero F := ⟨coord B t i z.val,(mem_filter.mp z.property).2 i⟩
  have calcBack (z : T) : A.mulVec (fun i => (back z i).val) = pad t z.val := by
    change A.mulVec (B.mulVec _) = _
    rw [Matrix.mulVec_mulVec,hAB,Matrix.one_mulVec]
  let e : S ≃ T := {
    toFun := fun x => ⟨read x,mem_filter.mpr ⟨mem_univ _,fun i => by
      change B.mulVec (pad t (read x)) i ≠ 0
      rw [inverse]; exact (x.val i).property⟩⟩
    invFun := fun z => ⟨back z,mem_filter.mpr ⟨mem_univ _,fun i hi => by
      rw [calcBack]; simp [pad,hi]⟩⟩
    left_inv := fun x => Subtype.ext (funext fun i => Subtype.ext (congrFun (inverse x) i))
    right_inv := fun z => by
      apply Subtype.ext
      funext i
      change A.mulVec (fun k => (back z k).val) i.val = z.val i
      rw [calcBack]; simp [pad,i.property] }
  simpa only [Fintype.card_coe] using Fintype.card_congr e

theorem section_upper (A B : Matrix I I F) (hAB : A * B = 1) (hBA : B * A = 1) (t : Finset I) :
    (sectionInputs A t).card ≤ (Fintype.card F - 1) ^ (Fintype.card I - t.card) := by
  rw [section_card A B hAB hBA,← free_dim (F := F) t]
  exact torus_upper _ (separating A B hAB t)

theorem section_lower (A B : Matrix I I F) (hAB : A * B = 1) (hBA : B * A = 1) (t : Finset I)
    (visible : ∀ i, ∃ j ∉ t, B i j ≠ 0) :
    (Fintype.card F - 1) ^ (Fintype.card I - t.card) ≤ (sectionInputs A t).card +
      t.card * (Fintype.card F - 1) ^ (Fintype.card I - t.card - 1) := by
  classical
  have nz (i : I) : coord B t i ≠ 0 := by
    obtain ⟨j,hj,hb⟩ := visible i
    intro hz
    apply hb
    let k : Free t := ⟨j,hj⟩
    have hp : pad t (Pi.single k (1 : F)) = Pi.single j 1 := by
      funext l
      by_cases h : l = j
      · subst l; simp [pad,k,hj]
      · by_cases hl : l ∈ t <;> simp [pad,k,hl,Pi.single_apply,h,Subtype.ext_iff]
    have test := LinearMap.congr_fun hz (Pi.single k 1)
    change B.mulVec (pad t (Pi.single k 1)) i = 0 at test
    simpa [hp, Matrix.mulVec_single_one] using test
  have h := torus_lower _ (separating A B hAB t) nz
  have hcard := t.card_le_univ
  simpa [section_card A B hAB hBA,free_dim,Nat.sub_sub_self hcard] using h

end JaegerTorus

namespace JaegerTorus
open Finset

variable {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]

private theorem incidence_sum (blocks : X → Finset I) (k : ℕ) :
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

namespace JaegerTorus

/-- Six times the third-order lower estimate after removing (q-1)^(n-3).
Here a denotes q-1. -/
def estimate (a n : ℤ) : ℤ :=
  6 * a^3 - 6 * n * (a^2 - a + 1) +
  3 * n * (n-1) * (a-2) - n * (n-1) * (n-2)

theorem estimate_step (a : ℤ) (n : ℕ) : estimate a (n+1) < estimate a n := by
  have identity : estimate a (n+1) +
      3 * (((n : ℤ)-a)^2 + (a-1)^2 + 1 + 3*n) = estimate a n := by
    unfold estimate
    ring
  nlinarith [sq_nonneg ((n : ℤ)-a),sq_nonneg (a-1),Int.natCast_nonneg n]

theorem estimate_positive (s n : ℕ) (hs : 4 ≤ s) (hn : n ≤ 3*s) :
    0 < estimate (2*s) n := by
  have anti : Antitone (fun k : ℕ => estimate (2*s) k) :=
    antitone_nat_of_succ_le fun k => by exact_mod_cast (estimate_step (2*s) k).le
  apply lt_of_lt_of_le _ (anti hn)
  have identity : estimate (2*s) (3*(s : ℤ)) = 3*s*((s : ℤ)^2 - 3*s - 2) := by
    unfold estimate
    ring
  push_cast
  rw [identity]
  have h : (4 : ℤ) ≤ s := by exact_mod_cast hs
  have hx : 0 ≤ ((s : ℤ)-4)^2 := sq_nonneg _
  have pos : 0 < (s : ℤ)^2 - 3*s - 2 := by nlinarith
  exact mul_pos (by omega) pos

private theorem twice_choose (n : ℕ) : 2 * (n.choose 2 : ℤ) = n * ((n : ℤ)-1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ n 1,Nat.choose_one_right]
    push_cast
    linear_combination ih

private theorem six_choose (n : ℕ) :
    6 * (n.choose 3 : ℤ) = n * ((n : ℤ)-1) * ((n : ℤ)-2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ n 2]
    push_cast
    linear_combination ih + 3 * twice_choose n

theorem binomial_bound (a n : ℕ) (ha : 2 ≤ a) (he : 0 < estimate a n) :
    n * (a^2 - (a-1)) + n.choose 3 < a^3 + n.choose 2 * (a-2) := by
  have hsub : a-1 ≤ a^2 := by
    calc a-1 ≤ a := Nat.sub_le _ _
         _ ≤ a^2 := by nlinarith
  have id : 6 * ((a : ℤ)^3 + (n.choose 2 : ℤ)*(a-2) -
        ((n : ℤ)*((a : ℤ)^2-(a-1))+(n.choose 3 : ℤ))) = estimate a n := by
    unfold estimate
    linear_combination 3 * ((a : ℤ)-2) * twice_choose n - six_choose n
  zify [hsub,show 1 ≤ a by omega,ha]
  omega

end JaegerTorus

namespace JaegerCritical
open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private abbrev U (F : Type*) [Zero F] := {c : F // c ≠ 0}

/-- For any prescribed sum and three nonzero coefficients, at least q-2 choices
of the first two nonzero coordinates force the third to vanish. -/
theorem triples_bound (a b d t : F) (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) :
    (univ.filter fun p : U F × U F × U F =>
      a*p.1.val + b*p.2.1.val + d*p.2.2.val = t).card + (Fintype.card F-2) ≤
      (Fintype.card F-1)^2 := by
  classical
  let bad := univ.filter fun p : U F × U F => a*p.1.val+b*p.2.val = t
  let source := univ.filter fun p : U F × U F × U F =>
    a*p.1.val+b*p.2.1.val+d*p.2.2.val = t
  let project (p : U F × U F × U F) := (p.1,p.2.1)
  have hm : Set.MapsTo project ↑source ↑(univ \ bad) := by
    intro p hp
    have h := (mem_filter.mp (show p ∈ source from hp)).2
    apply mem_sdiff.mpr
    refine ⟨mem_univ _,?_⟩
    intro he
    have hab := (mem_filter.mp (show project p ∈ bad from he)).2
    have hz : d*p.2.2.val = 0 := by
      change a*p.1.val+b*p.2.1.val = t at hab
      linear_combination h-hab
    exact (mul_ne_zero hd p.2.2.property) hz
  have hinj : Set.InjOn project ↑source := by
    rintro ⟨x,y,z⟩ hp ⟨x',y',z'⟩ hp' he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have h := (mem_filter.mp (show (x,y,z) ∈ source from hp)).2
    have h' := (mem_filter.mp (show (x,y,z') ∈ source from hp')).2
    have hz : z = z' := Subtype.ext (mul_left_cancel₀ hd (add_left_cancel (h.trans h'.symm)))
    subst z'
    rfl
  have hproject := Finset.card_le_card_of_injOn project hm hinj
  let J := ((univ : Finset F).erase 0).erase (t/a)
  have hbad (x : J) : x.val ≠ 0 ∧ (t-a*x.val)/b ≠ 0 := by
    obtain ⟨hx,hr⟩ := mem_erase.mp x.property
    refine ⟨(mem_erase.mp hr).1,div_ne_zero ?_ hb⟩
    intro hz
    apply hx
    apply (eq_div_iff ha).mpr
    simpa [mul_comm] using (sub_eq_zero.mp hz).symm
  let make (x : J) : U F × U F := (⟨x.val,(hbad x).1⟩,⟨(t-a*x.val)/b,(hbad x).2⟩)
  have make_mem (x : J) : make x ∈ bad := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change a*x.val + b*((t-a*x.val)/b) = t
    rw [mul_comm b,div_mul_cancel₀ _ hb]
    linear_combination
  have count := Fintype.card_le_of_injective (fun x : J => (⟨make x,make_mem x⟩ : bad))
    (fun x y h => Subtype.ext (congrArg (fun p : bad => p.val.1.val) h))
  simp only [Fintype.card_coe] at count
  have hJ : Fintype.card F-2 ≤ J.card := by
    have h := Finset.pred_card_le_card_erase (s := (univ : Finset F).erase 0) (a := t/a)
    simpa [J,card_erase_of_mem,Nat.sub_sub] using h
  have hq : Fintype.card (U F) = Fintype.card F-1 := by
    simpa [U] using Fintype.card_subtype_compl (fun x : F => x = 0)
  calc
    _ ≤ (univ \ bad).card + bad.card := Nat.add_le_add hproject (hJ.trans count)
    _ = _ := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad)
    _ = _ := by simp [Fintype.card_prod,hq,pow_two]

end JaegerCritical


namespace JaegerCritical
open Finset
open scoped BigOperators

variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]

/-- A row with three nonzero entries permits at most q²-3q+3 triples
for each fixed choice of the other coordinates. -/
theorem dense_row_bound (a : I → F) (i j k : I) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : a i ≠ 0) (hj : a j ≠ 0) (hk : a k ≠ 0) :
    (univ.filter fun x : I → U F => (∑ l, a l*(x l).val) = 0).card ≤
      (Fintype.card F-1)^(Fintype.card I-3) * ((Fintype.card F-1)^2-(Fintype.card F-2)) := by
  classical
  let J := (((univ : Finset I).erase i).erase j).erase k
  let target (g : J → U F) : F := -(∑ l : J, a l.val*(g l).val)
  let G (g : J → U F) := univ.filter fun p : U F × U F × U F =>
    a i*p.1.val + a j*p.2.1.val + a k*p.2.2.val = target g
  let S := univ.filter fun x : I → U F => (∑ l, a l*(x l).val) = 0
  let rest (x : I → U F) (l : J) := x l.val
  have hj' : j ∈ (univ : Finset I).erase i := by simp [hij.symm]
  have hk' : k ∈ ((univ : Finset I).erase i).erase j := by simp [hik.symm,hjk.symm]
  have hm (x : S) : (x.val i,x.val j,x.val k) ∈ G (rest x.val) := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have h := (mem_filter.mp x.property).2
    change (∑ l, a l*(x.val l).val) = 0 at h
    rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ _ hj',← sum_erase_add _ _ hk'] at h
    change a i*(x.val i).val+a j*(x.val j).val+a k*(x.val k).val =
      -(∑ l : J, a l.val*(x.val l.val).val)
    rw [Finset.sum_coe_sort J (fun l => a l*(x.val l).val)]
    change ((∑ l ∈ J, a l*(x.val l).val) + a k*(x.val k).val +
      a j*(x.val j).val) + a i*(x.val i).val = 0 at h
    linear_combination h
  let encode (x : S) : Σ g : J → U F, ↥(G g) := ⟨rest x.val,⟨_,hm x⟩⟩
  have injective : Function.Injective encode := by
    intro x y he
    have hrest := congrArg Sigma.fst he
    have htriple := congrArg (fun s : Σ g : J → U F, ↥(G g) => s.2.val) he
    change (x.val i,x.val j,x.val k) = (y.val i,y.val j,y.val k) at htriple
    simp only [Prod.mk.injEq] at htriple
    obtain ⟨h₁,h₂,h₃⟩ := htriple
    apply Subtype.ext
    funext l
    by_cases hl₁ : l = i
    · simpa [hl₁] using h₁
    by_cases hl₂ : l = j
    · simpa [hl₂] using h₂
    by_cases hl₃ : l = k
    · simpa [hl₃] using h₃
    exact congrFun hrest (⟨l,by simp [J,hl₁,hl₂,hl₃]⟩ : J)
  have hcard := Fintype.card_le_of_injective encode injective
  rw [Fintype.card_coe,Fintype.card_sigma] at hcard
  have bound (g : J → U F) : Fintype.card ↥(G g) ≤
      (Fintype.card F-1)^2-(Fintype.card F-2) := by
    rw [Fintype.card_coe]
    have h := triples_bound (a i) (a j) (a k) (target g) hi hj hk
    change (G g).card + _ ≤ _ at h
    omega
  have hsum := Finset.sum_le_sum (s := univ) (fun g _ => bound g)
  have hJ : J.card = Fintype.card I-3 := by
    simp only [J,card_erase_of_mem hk',card_erase_of_mem hj',card_erase_of_mem (mem_univ i),card_univ]
    omega
  have hq : Fintype.card (U F) = Fintype.card F-1 := by
    simpa [U] using Fintype.card_subtype_compl (fun x : F => x = 0)
  exact (hcard.trans (by simpa [Fintype.card_fun,hJ,hq] using hsum))

end JaegerCritical

namespace JaegerTorus
open Finset Matrix

variable {F I : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype I] [DecidableEq I]

theorem dense_range (A B : Matrix I I F) (hAB : A*B = 1) (hBA : B*A = 1)
    (rows : ∀ l, ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ A l i ≠ 0 ∧ A l j ≠ 0 ∧ A l k ≠ 0)
    (visible : ∀ t : Finset I, t.card = 2 → ∀ i, ∃ j ∉ t, B i j ≠ 0)
    (hn : 3 ≤ Fintype.card I) (hq : 3 ≤ Fintype.card F)
    (positive : 0 < estimate (Fintype.card F - 1 : ℕ) (Fintype.card I)) :
    ∃ x y : I → F, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y := by
  classical
  let n := Fintype.card I
  let a := Fintype.card F - 1
  let d := n-3
  have hd : n = d+3 := by dsimp [n,d]; omega
  have ha : 2 ≤ a := by dsimp [a]; omega
  let X := I → Nonzero F
  let blocks (x : X) := univ.filter fun i => A.mulVec (fun k => (x k).val) i = 0
  have sec (t : Finset I) : (univ.filter fun x => t ⊆ blocks x) = sectionInputs A t := by
    ext x
    simp only [sectionInputs,mem_filter,mem_univ,true_and]
    exact forall_congr' fun i => forall_congr' fun _ => by simp [blocks]
  let single := a^d*(a^2-(a-1))
  let pair := a^d*(a-2)
  let triple := a^d
  have single_bound (t : Finset I) (ht : t.card = 1) :
      (univ.filter fun x => t ⊆ blocks x).card ≤ single := by
    obtain ⟨i,rfl⟩ := card_eq_one.mp ht
    obtain ⟨j,k,l,hjk,hjl,hkl,hj,hk,hl⟩ := rows i
    have bound := JaegerCritical.dense_row_bound (A i) j k l hjk hjl hkl hj hk hl
    have rest : Fintype.card F - 2 = a-1 := by dsimp [a]; omega
    simpa [blocks,single,d,n,a,rest,Matrix.mulVec,dotProduct] using bound
  have pair_bound (t : Finset I) (ht : t.card = 2) :
      pair ≤ (univ.filter fun x => t ⊆ blocks x).card := by
    rw [sec]
    have lower := section_lower A B hAB hBA t (visible t ht)
    change a^(n-t.card) ≤ _ + t.card*a^(n-t.card-1) at lower
    rw [ht,show n-2 = d+1 by omega,show d+1-1=d by omega,pow_succ] at lower
    have total : a^d*a = a^d*(a-2) + 2*a^d := by
      calc
        a^d*a = a^d*((a-2)+2) := congrArg (a^d * ·) (by omega)
        _ = _ := by ring
    dsimp [pair]
    omega
  have triple_bound (t : Finset I) (ht : t.card = 3) :
      (univ.filter fun x => t ⊆ blocks x).card ≤ triple := by
    rw [sec]
    simpa only [ht] using section_upper A B hAB hBA t
  have arith := binomial_bound a n ha positive
  have powpos : 0 < a^d := pow_pos (by omega) _
  have strict : n*single + n.choose 3*triple < Fintype.card X + n.choose 2*pair := by
    have size : Fintype.card X = a^d*a^3 := by
      rw [Fintype.card_fun,card_nonzero,← show n = Fintype.card I from rfl,hd,pow_add]
    rw [size]
    dsimp only [single,pair,triple]
    calc
      _ = a^d * (n*(a^2-(a-1)) + n.choose 3) := by ring
      _ < a^d * (a^3 + n.choose 2 * (a-2)) := Nat.mul_lt_mul_of_pos_left arith powpos
      _ = _ := by ring
  obtain ⟨x,hx⟩ := third_witness blocks single pair triple single_bound pair_bound triple_bound strict
  refine ⟨fun i => (x i).val,_,fun i => (x i).property,fun i hi => ?_,rfl⟩
  have mem : i ∈ blocks x := mem_filter.mpr ⟨mem_univ _,hi⟩
  rw [hx] at mem
  exact notMem_empty i mem

end JaegerTorus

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

namespace JaegerUniform
open Finset Matrix
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def Three {I : Type*} (v : I → F) : Prop :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ v a ≠ 0 ∧ v b ≠ 0 ∧ v c ≠ 0

theorem visible_of_three {I : Type*} (v : I → F) (ht : Three v) (i j : I) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ v k ≠ 0 := by
  classical
  by_contra! h
  have restrict (k : I) (hk : v k ≠ 0) : k=i ∨ k=j := by
    by_contra! hh
    exact hk (h _ hh.1 hh.2)
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := ht
  rcases restrict a ha with h₁|h₁ <;> rcases restrict b hb with h₂|h₂ <;>
    rcases restrict c hc with h₃|h₃ <;> simp_all

theorem row_with_two {n : ℕ} (hn : 0<n) (v : Fin (n+1) → F) (hv : ∃ i, v i ≠ 0)
    (hs : ¬Three v) :
    ∃ i : Fin (n+1), ∃ j : Fin n, v i ≠ 0 ∧
      ∀ x : Fin (n+1) → F, (∑ l, v l*x l) = v i*x i + v (i.succAbove j)*x (i.succAbove j) := by
  classical
  obtain ⟨i,hi⟩ := hv
  have pair : ∃ j : Fin n, ∀ l, l ≠ j → v (i.succAbove l)=0 := by
    by_cases second : ∃ j : Fin n, v (i.succAbove j) ≠ 0
    · obtain ⟨j,hj⟩ := second
      refine ⟨j,fun l hl => ?_⟩
      by_contra hz
      exact hs ⟨i,i.succAbove j,i.succAbove l,(Fin.succAbove_ne _ _).symm,
        (Fin.succAbove_ne _ _).symm,fun h => hl (i.succAbove_right_injective h).symm,hi,hj,hz⟩
    · push_neg at second
      exact ⟨⟨0,hn⟩,fun l _ => second l⟩
  obtain ⟨j,hj⟩ := pair
  refine ⟨i,j,hi,fun x => ?_⟩
  rw [Fin.sum_univ_succAbove _ i]
  congr 1
  exact Finset.sum_eq_single j (fun l _ hl => by rw [hj l hl,zero_mul])
    (fun hj => False.elim (hj (mem_univ _)))


end JaegerUniform

namespace JaegerBoundary
open Finset Matrix

variable {F : Type*} [Field F] [Fintype F]

/-- Fewer than q - 1 nonzero rows cannot cover the torus by their kernels. -/
theorem avoid_few_rows {r : ℕ} {K : Type*} [Fintype K] (A : Matrix K (Fin (r+1)) F)
    (hrow : ∀ i, ∃ j, A i j ≠ 0) (hsize : Fintype.card K < Fintype.card F - 1) :
    ∃ v : Fin (r+1) → F, (∀ i, v i ≠ 0) ∧ ∀ i, A.mulVec v i ≠ 0 := by
    classical
    let U := {z : F // z ≠ 0}
    let X := Fin (r + 1) → U
    let c := Fintype.card U
    have hc : c = Fintype.card F - 1 := by
      dsimp [c, U]
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hrc : Fintype.card K < c := hc.symm ▸ hsize
    let bad (i : K) : Finset X :=
      univ.filter fun x => A.mulVec (fun k => (x k).val) i = 0
    have card_bad (i : K) : (bad i).card ≤ c ^ r := by
      obtain ⟨j, hj⟩ := hrow i
      let J := {k : Fin (r + 1) // k ≠ j}
      let project (x : X) : J → U := fun k => x k.val
      have hinj : Set.InjOn project ↑(bad i) := by
        intro x hx y hy heq
        have hx0 := (mem_filter.mp (show x ∈ bad i from hx)).2
        have hy0 := (mem_filter.mp (show y ∈ bad i from hy)).2
        funext k
        by_cases hk : k = j
        · subst k
          change (∑ k, A i k * (x k).val) = 0 at hx0
          change (∑ k, A i k * (y k).val) = 0 at hy0
          rw [← sum_erase_add _ _ (mem_univ j)] at hx0 hy0
          have hsum :
              (∑ k ∈ (univ.erase j), A i k * (x k).val) =
                ∑ k ∈ (univ.erase j), A i k * (y k).val := by
            apply sum_congr rfl
            intro k hkj
            have hxy : x k = y k := congrFun heq ⟨k, (mem_erase.mp hkj).1⟩
            rw [hxy]
          rw [hsum] at hx0
          exact Subtype.ext (mul_left_cancel₀ hj (add_left_cancel (hx0.trans hy0.symm)))
        · exact congrFun heq ⟨k, hk⟩
      have hJ : Fintype.card J = r := by
        dsimp [J]
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
        omega
      calc
        (bad i).card ≤ (univ : Finset (J → U)).card :=
          card_le_card_of_injOn project (fun _ _ => mem_univ _) hinj
        _ = c ^ r := by rw [card_univ, Fintype.card_fun, hJ]
    let covered : Finset X := univ.biUnion bad
    have hcovered : covered.card ≤ Fintype.card K * c ^ r := by
      calc
        covered.card ≤ ∑ i, (bad i).card := card_biUnion_le
        _ ≤ ∑ _ : K, c ^ r := sum_le_sum fun i _ => card_bad i
        _ = _ := by simp
    have htotal : Fintype.card X = c ^ (r + 1) := by
      dsimp [X]
      rw [Fintype.card_fun, Fintype.card_fin]
    have hlt : covered.card < (univ : Finset X).card := by
      rw [card_univ, htotal, pow_succ, mul_comm (c ^ r)]
      exact hcovered.trans_lt (Nat.mul_lt_mul_of_pos_right hrc (pow_pos (by omega) _))
    have hmiss : ∃ x : X, x ∉ covered := by
      by_contra! hall
      have he : covered = univ := by ext x; simp [hall]
      rw [he] at hlt
      exact (lt_irrefl _) hlt
    obtain ⟨x, hx⟩ := hmiss
    let v : Fin (r + 1) → F := fun i => (x i).val
    refine ⟨v, fun i => (x i).property, ?_⟩
    intro i hi
    exact hx (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hi⟩⟩)


end JaegerBoundary

namespace JaegerUniform
open Finset Matrix JaegerTorus

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem nowhere_zero (n : ℕ) (hq : 4 ≤ Fintype.card F)
    (pos : 0 < estimate (Fintype.card F - 1 : ℕ) n)
    (A : Matrix (Fin n) (Fin n) F) (hd : IsUnit A.det) :
    ∃ x y : Fin n → F, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y := by
  classical
  induction n with
  | zero => exact ⟨0,0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,Matrix.mulVec_zero _⟩
  | succ n ih =>
    by_cases tiny : n+1 < 3
    · obtain ⟨x,hx,hy⟩ := JaegerBoundary.avoid_few_rows A
        (fun i => by
          by_contra! hz
          exact hd.ne_zero (Matrix.det_eq_zero_of_row_eq_zero i hz))
        (by rw [Fintype.card_fin]; omega)
      exact ⟨x,_,hx,hy,rfl⟩
    let B := A⁻¹
    have hAB : A*B=1 := A.mul_nonsing_inv hd
    have hBA : B*A=1 := A.nonsing_inv_mul hd
    have smaller := ih (lt_trans pos (by exact_mod_cast estimate_step (Fintype.card F - 1 : ℕ) n))
    have sparse (P Q : Matrix (Fin (n+1)) (Fin (n+1)) F) (hpq : P*Q=1) (hqp : Q*P=1)
        (r : Fin (n+1)) (h : ¬ Three (P r)) :
        ∃ x y : Fin (n+1) → F, (∀ l, x l ≠ 0) ∧ (∀ l, y l ≠ 0) ∧ P.mulVec x=y := by
      have hv : ∃ i, P r i ≠ 0 := by
        by_contra! hz
        have bad := congrArg (fun T : Matrix (Fin (n+1)) (Fin (n+1)) F => T r r) hpq
        simpa [Matrix.mul_apply,hz] using bad
      obtain ⟨i,j,hi,hrow⟩ := row_with_two (by omega : 0<n) (P r) hv h
      exact JaegerTwoRow.sparse_transfer P Q hpq hqp r i j _ _ hi hrow hq smaller
    by_cases hA : ∀ i, Three (A i)
    · by_cases hB : ∀ i, Three (B i)
      · apply dense_range A B hAB hBA hA
        · intro t ht i
          obtain ⟨j,k,_,rfl⟩ := card_eq_two.mp ht
          obtain ⟨l,hlj,hlk,hl⟩ := visible_of_three (B i) (hB i) j k
          exact ⟨l,by simp [hlj,hlk],hl⟩
        · rw [Fintype.card_fin]; omega
        · omega
        · simpa only [Fintype.card_fin] using pos
      · push_neg at hB
        obtain ⟨r,hr⟩ := hB
        obtain ⟨x,y,hx,hy,hxy⟩ := sparse B A hBA hAB r hr
        exact ⟨y,x,hy,hx,by rw [←hxy,Matrix.mulVec_mulVec,hAB,Matrix.one_mulVec]⟩
    · push_neg at hA
      obtain ⟨r,hr⟩ := hA
      exact sparse A B hAB hBA r hr

/-- For every finite field of odd order q ≥ 9, all invertible matrices
of dimension at most 3(q-1)/2 admit a nowhere-zero input and output. -/
theorem through_three_halves (s n : ℕ) (hs : 4 ≤ s) (hq : Fintype.card F = 2*s+1)
    (hn : n ≤ 3*s) (A : Matrix (Fin n) (Fin n) F) (hA : IsUnit A.det) :
    ∃ x y : Fin n → F, (∀ i, x i ≠ 0) ∧ (∀ i, y i ≠ 0) ∧ A.mulVec x = y := by
  apply nowhere_zero n (by omega) _ A hA
  rw [hq,Nat.add_sub_cancel]
  exact_mod_cast estimate_positive s n hs hn

end JaegerUniform

#print axioms JaegerUniform.through_three_halves
