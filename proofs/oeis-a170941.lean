import OMAStatements.S_oeis_a170941
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finite.Perm
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.WellKnown

/-! # Completing a partial permutation

Nonattacking rooks specify a bijection between their occupied rows and
columns. On the complementary sets the permutation is completely free.
-/

namespace Conjectures.Rook
noncomputable section
open Finset Equiv
variable {ι α : Type*}

abbrev Free (r : ι ↪ α) := {x : α // x ∉ Set.range r}
abbrev Ext (r c : ι ↪ α) := {π : Equiv.Perm α // ∀ i, π (r i)=c i}

def split (r : ι ↪ α) : ι ⊕ Free r ≃ α := by
  classical
  exact ((Equiv.ofInjective r r.injective).sumCongr (Equiv.refl _)).trans
    (Equiv.sumCompl (fun x => x∈Set.range r))

theorem split_used (r : ι ↪ α) (i : ι) : split r (.inl i)=r i := rfl
theorem split_free (r : ι ↪ α) (o : Free r) : split r (.inr o)=o.val := rfl

def assemble (r c : ι ↪ α) (e : Free r ≃ Free c) : Equiv.Perm α :=
  ((split r).symm.trans ((Equiv.refl ι).sumCongr e)).trans (split c)

theorem assemble_used (r c : ι ↪ α) (e : Free r ≃ Free c) (i : ι) :
    assemble r c e (r i)=c i := by
  have hi : (split r).symm (r i)=.inl i := (split r).symm_apply_eq.mpr (split_used r i).symm
  simp [assemble,hi,split_used]

theorem assemble_free (r c : ι ↪ α) (e : Free r ≃ Free c) (o : Free r) :
    assemble r c e o.val=(e o).val := by
  have hi : (split r).symm o.val=.inr o := (split r).symm_apply_eq.mpr (split_free r o).symm
  simp [assemble,hi,split_free]

def completion (r c : ι ↪ α) : (Free r ≃ Free c) ≃ Ext r c := by
  let φ (e : Free r ≃ Free c) : Ext r c := ⟨assemble r c e,assemble_used _ _ _⟩
  apply Equiv.ofBijective φ
  constructor
  · intro e e' h
    ext o
    have he := congrArg (fun π : Ext r c => π.val o.val) h
    simpa only [φ,assemble_free] using he
  · intro π
    have hf (x : α) : x∉Set.range r ↔ π.1 x∉Set.range c := by
      constructor
      · rintro hx ⟨i,hi⟩
        exact hx ⟨i,π.1.injective ((π.2 i).trans hi)⟩
      · rintro hx ⟨i,rfl⟩
        exact hx ⟨i,(π.2 i).symm⟩
    let e : Free r ≃ Free c := π.1.subtypeEquiv hf
    refine ⟨e,Subtype.ext (Equiv.ext fun x => ?_)⟩
    by_cases h : x∈Set.range r
    · obtain ⟨i,rfl⟩ := h
      exact (assemble_used r c e i).trans (π.2 i).symm
    · exact assemble_free r c e ⟨x,h⟩

theorem free_card [Fintype α] [Fintype ι] (r : ι ↪ α) :
    Nat.card (Free r)=Fintype.card α-Fintype.card ι := by
  classical
  change Nat.card ↥((Set.range r)ᶜ)=_
  rw [Nat.card_eq_fintype_card,Fintype.card_compl_set,Fintype.card_range]

end
end Conjectures.Rook

/-! # Matchings of one path and two disjoint paths

The edges selected in a linear path have nonconsecutive indices.
Deleting the last vertex gives the two terms of a Fibonacci recurrence.
-/

namespace Conjectures.Rook.Path
open Finset
noncomputable section

def Sparse (s : Finset ℕ) := ∀ i∈s, i+1∉s

def family (l : ℕ) : Finset (Finset ℕ) :=
  ((range (l-1)).powerset).filter (fun s => ∀ i∈s, i+1∉s)

theorem family_iff {l : ℕ} {s : Finset ℕ} :
    s∈family l ↔ (∀ i∈s, i<l-1) ∧ Sparse s := by
  simp only [family,mem_filter,mem_powerset,Sparse,Finset.subset_iff,mem_range]

theorem smaller {l : ℕ} {s : Finset ℕ} (hs : s∈family l) : l∉s := by
  intro h
  have := (family_iff.mp hs).1 l h
  omega

theorem last_cases (n : ℕ) : family (n+2)=family (n+1) ∪ (family n).image (insert n) := by
  ext s
  rw [mem_union,mem_image]
  constructor
  · intro hs
    obtain ⟨hb,hd⟩ := family_iff.mp hs
    by_cases h : n∈s
    · right
      refine ⟨s.erase n,family_iff.mpr ⟨?_,?_⟩,Finset.insert_erase h⟩
      · intro i hi
        obtain ⟨hne,hi⟩ := mem_erase.mp hi
        have hle := hb i hi
        have hprev : i+1≠n := by intro e; exact hd i hi (e ▸ h)
        omega
      · intro i hi he
        exact hd i (mem_of_mem_erase hi) (mem_of_mem_erase he)
    · left
      exact family_iff.mpr ⟨fun i hi => by
        have := hb i hi
        have hne : i≠n := fun e => h (e ▸ hi)
        omega,hd⟩
  · rintro (hs|⟨t,ht,rfl⟩)
    · obtain ⟨hb,hd⟩ := family_iff.mp hs
      exact family_iff.mpr ⟨fun i hi => by have := hb i hi; omega,hd⟩
    · obtain ⟨hb,hd⟩ := family_iff.mp ht
      refine family_iff.mpr ⟨?_,?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl|hi
        · omega
        · have := hb i hi; omega
      · intro i hi hi'
        rcases mem_insert.mp hi with rfl|hi <;> rcases mem_insert.mp hi' with he|he
        · omega
        · have := hb _ he; omega
        · have := hb _ hi; omega
        · exact hd i hi he

def eval (l : ℕ) (f : ℕ → ℤ) : ℤ := ∑ s ∈ family l, f s.card
def shift (f : ℕ → ℤ) (j : ℕ) := f (j+1)

theorem eval_zero (f : ℕ → ℤ) : eval 0 f=f 0 := by simp [eval,family,Finset.filter_singleton]
theorem eval_one (f : ℕ → ℤ) : eval 1 f=f 0 := by simp [eval,family,Finset.filter_singleton]

theorem eval_rec (n : ℕ) (f : ℕ → ℤ) : eval (n+2) f=eval (n+1) f+eval n (shift f) := by
  simp only [eval,last_cases]
  rw [sum_union]
  · congr 1
    rw [sum_image]
    · apply sum_congr rfl
      intro s hs
      rw [card_insert_of_notMem (smaller hs)]
      rfl
    · intro s hs t ht e
      simpa [smaller hs,smaller ht] using congrArg (fun u : Finset ℕ => u.erase n) e
  · apply disjoint_left.mpr
    intro s hs h
    obtain ⟨t,_,rfl⟩ := mem_image.mp h
    have he := (family_iff.mp hs).1 n (mem_insert_self ..)
    omega

def pair (a b : ℕ) (f : ℕ → ℤ) : ℤ := eval a (fun i => eval b (fun j => f (i+j)))

end
end Conjectures.Rook.Path

/-! # The number of matchings of each size in a path -/

namespace Conjectures.Rook.Path
open Finset
noncomputable section

def delta (j i : ℕ) : ℤ := if i=j then 1 else 0

theorem path_multiplicity (l j : ℕ) : eval l (delta j)=(Nat.choose (l-j) j:ℤ) := by
  induction l using Nat.twoStepInduction generalizing j with
  | zero =>
    rw [eval_zero]
    cases j <;> simp [delta]
  | one =>
    rw [eval_one]
    cases j with
    | zero => simp [delta]
    | succ j => cases j <;> simp [delta]
  | more l h₀ h₁ =>
    rw [eval_rec,h₁]
    cases j with
    | zero =>
      have h : shift (delta 0)=(fun _ => 0) := by funext i; simp [shift,delta]
      simp [h,eval]
    | succ j =>
      have h : shift (delta (j+1))=delta j := by funext i; simp [shift,delta]
      rw [h,h₀]
      by_cases hle : j≤l
      · rw [show l+2-(j+1)=(l-j)+1 by omega,Nat.choose_succ_succ,
          show l+1-(j+1)=l-j by omega,Nat.cast_add]
        ring
      · have hj : l+2-(j+1)<j+1 := by omega
        rw [Nat.choose_eq_zero_of_lt hj,
          Nat.choose_eq_zero_of_lt (show l-j<j by omega),
          Nat.choose_eq_zero_of_lt (show l+1-(j+1)<j+1 by omega)]
        simp

end
end Conjectures.Rook.Path

/-! # Completing a prescribed family of fixed points and transpositions

An involution specified on an embedded finite set is freely specified
by another involution on its complement. The construction uses actual
permutations and conjugation along the decomposition of the set.
-/

namespace Conjectures.Involution
open Finset Equiv Conjectures.Rook
noncomputable section
open scoped Classical
abbrev Inv (α : Type*) := {σ : Equiv.Perm α // Function.Involutive σ}
def number (n : ℕ) := Nat.card (Inv (Fin n))

def relabel {α β : Type*} (e : α ≃ β) : Inv α ≃ Inv β where
  toFun σ := ⟨e.permCongr σ.1, fun x => by simp only [Equiv.permCongr_apply,Equiv.symm_apply_apply,Equiv.apply_symm_apply]; rw [σ.2]; simp⟩
  invFun σ := ⟨e.symm.permCongr σ.1, fun x => by simp only [Equiv.permCongr_apply,Equiv.symm_apply_apply,Equiv.apply_symm_apply]; rw [σ.2]; simp⟩
  left_inv σ := Subtype.ext (by ext x; simp [Equiv.permCongr_apply])
  right_inv σ := Subtype.ext (by ext x; simp [Equiv.permCongr_apply])

theorem card_inv (α : Type*) [Finite α] : Nat.card (Inv α)=number (Nat.card α) := by
  exact Nat.card_congr (relabel (Finite.equivFin α))

variable {ι α : Type*}
abbrev Extends (r : ι ↪ α) (τ : Inv ι) := {σ : Inv α // ∀ i, σ.1 (r i)=r (τ.1 i)}

def patch (r : ι ↪ α) (τ : Inv ι) (φ : Inv (Free r)) : Inv α :=
  relabel (split r) ⟨τ.1.sumCongr φ.1, by rintro (i|x); exact congrArg Sum.inl (τ.2 i); exact congrArg Sum.inr (φ.2 x)⟩

theorem patch_used (r : ι ↪ α) (τ : Inv ι) (φ : Inv (Free r)) (i : ι) :
    (patch r τ φ).1 (r i)=r (τ.1 i) := by
  have e : (split r).symm (r i)=.inl i := (split r).symm_apply_eq.mpr (split_used r i).symm
  simp [patch,relabel,e,split_used]

theorem patch_free (r : ι ↪ α) (τ : Inv ι) (φ : Inv (Free r)) (x : Free r) :
    (patch r τ φ).1 x.val=(φ.1 x).val := by
  have e : (split r).symm x.val=.inr x := (split r).symm_apply_eq.mpr (split_free r x).symm
  simp [patch,relabel,e,split_free]

theorem free_iff (r : ι ↪ α) (τ : Inv ι) (σ : Extends r τ) (x : α) :
    x∉Set.range r ↔ σ.1.1 x∉Set.range r := by
  constructor
  · rintro h ⟨i,hi⟩
    apply h
    refine ⟨τ.1 i,?_⟩
    rw [←σ.2 i,hi,σ.1.2]
  · rintro h ⟨i,rfl⟩
    exact h ⟨τ.1 i,(σ.2 i).symm⟩

def completion (r : ι ↪ α) (τ : Inv ι) : Inv (Free r) ≃ Extends r τ := by
  let φ (s : Inv (Free r)) : Extends r τ := ⟨patch r τ s,patch_used r τ s⟩
  apply Equiv.ofBijective φ
  constructor
  · intro a b h
    apply Subtype.ext
    ext x
    have hh := congrArg (fun e : Extends r τ => e.1.1 x.val) h
    simpa only [φ,patch_free] using hh
  · intro σ
    let f : Inv (Free r) := ⟨σ.1.1.subtypeEquiv (free_iff r τ σ),
      fun x => Subtype.ext (σ.1.2 x.val)⟩
    refine ⟨f,Subtype.ext (Subtype.ext (Equiv.ext fun x => ?_))⟩
    by_cases h : x∈Set.range r
    · obtain ⟨i,rfl⟩ := h
      exact (patch_used r τ f i).trans (σ.2 i).symm
    · exact patch_free r τ f ⟨x,h⟩

theorem count_extensions [Fintype ι] [Fintype α] (r : ι ↪ α) (τ : Inv ι) :
    Nat.card (Extends r τ)=number (Fintype.card α-Fintype.card ι) := by
  rw [←Nat.card_congr (completion r τ),card_inv,free_card]

end
end Conjectures.Involution

/-! # Counting involutions by the partner of a distinguished point -/

namespace Conjectures.Involution
open Finset Equiv
noncomputable section
open scoped Classical

def identical (α : Type*) : Inv α := ⟨Equiv.refl _,fun _ => rfl⟩
def flip : Inv Bool := ⟨⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩,Bool.not_not⟩

def point {α : Type*} (x : α) : Unit ↪ α := ⟨fun _ => x,fun _ _ _ => Subsingleton.elim ..⟩
def pair {α : Type*} (x y : α) (h : x≠y) : Bool ↪ α :=
  ⟨fun b => if b then y else x,by rintro (_|_) (_|_) <;> simp_all [Ne.symm h]⟩

def fiber {α : Type*} (x y : α) := {σ : Inv α // σ.1 x=y}
instance {α : Type*} [Finite α] (x y : α) : Finite (fiber x y) :=
  inferInstanceAs (Finite {σ : Inv α // σ.1 x=y})

theorem fiber_fixed {α : Type*} [Fintype α] (x : α) :
    Nat.card (fiber x x)=number (Fintype.card α-1) := by
  have e : fiber x x ≃ Extends (point x) (identical Unit) :=
    Equiv.subtypeEquivRight (fun σ => ⟨fun h _ => h,fun h => h ()⟩)
  rw [Nat.card_congr e,count_extensions,Fintype.card_unit]

theorem fiber_pair {α : Type*} [Fintype α] (x y : α) (h : x≠y) :
    Nat.card (fiber x y)=number (Fintype.card α-2) := by
  have e : fiber x y ≃ Extends (pair x y h) flip := by
    apply Equiv.subtypeEquivRight
    intro σ
    constructor
    · intro he b
      cases b with
      | false => exact he
      | true => change σ.1 y=x; rw [←he,σ.2]
    · intro he
      exact he false
  rw [Nat.card_congr e,count_extensions,Fintype.card_bool]

theorem number_rec (n : ℕ) : number (n+2)=number (n+1)+(n+1)*number n := by
  let x : Fin (n+2) := 0
  have e := Equiv.sigmaFiberEquiv (fun σ : Inv (Fin (n+2)) => σ.1 x)
  have hh : number (n+2)=∑ y, Nat.card (fiber x y) := (Nat.card_congr e).symm.trans (by
    rw [Nat.card_sigma]; rfl)
  rw [hh,←add_sum_erase _ _ (mem_univ x),fiber_fixed,Fintype.card_fin]
  change number (n+1)+(∑ y∈univ.erase x, Nat.card (fiber x y))=_
  congr 1
  calc
    _ = ∑ _y∈univ.erase x, number n := by
      apply sum_congr rfl
      intro y hy
      rw [fiber_pair x y (Ne.symm (ne_of_mem_erase hy)),Fintype.card_fin,Nat.add_sub_cancel]
    _ = _ := by simp [card_erase_of_mem,card_univ,Fintype.card_fin]

theorem number_small (α : Type*) [Finite α] [Subsingleton α] :
    Nat.card (Inv α)=1 := by
  letI : Nonempty (Inv α) := ⟨identical α⟩
  haveI : Subsingleton (Inv α) := inferInstance
  exact Nat.card_unique

theorem number_zero : number 0=1 := number_small (Fin 0)
theorem number_one : number 1=1 := number_small (Fin 1)

theorem number_pos (n : ℕ) : 0<number n := by
  letI : Nonempty (Inv (Fin n)) := ⟨identical _⟩
  exact Nat.card_pos

end
end Conjectures.Involution

/-! # Binomial moments of adjacent transpositions

An involution's adjacent transpositions form a matching in the line
of n positions. A marked path matching using k edges prescribes k
two-cycles and leaves an arbitrary involution on n-2k points.
-/

namespace Conjectures.Involution
open Finset Equiv
open Conjectures.Rook
noncomputable section
open scoped Classical

def marks {n : ℕ} (σ : Inv (Fin n)) : Finset ℕ := (range n).filter fun i =>
  ∃ x : Fin n, x.val=i ∧ (σ.1 x).val=i+1

theorem mem_marks {n i : ℕ} {σ : Inv (Fin n)} : i∈marks σ ↔
    ∃ x : Fin n, x.val=i ∧ (σ.1 x).val=i+1 := by
  simp only [marks,mem_filter,mem_range,and_iff_right_iff_imp]
  rintro ⟨x,rfl,_⟩
  exact x.isLt

theorem marks_sparse {n : ℕ} (σ : Inv (Fin n)) : marks σ∈Path.family n := by
  apply Path.family_iff.mpr
  constructor
  · intro i hi
    obtain ⟨x,_,h⟩ := mem_marks.mp hi
    have := (σ.1 x).isLt
    omega
  · intro i hi hj
    obtain ⟨x,hx,hx'⟩ := mem_marks.mp hi
    obtain ⟨y,hy,hy'⟩ := mem_marks.mp hj
    have he : σ.1 x=y := Fin.ext (hx'.trans hy.symm)
    rw [←he,σ.2] at hy'
    omega

def port {n : ℕ} {s : Finset ℕ} (hs : s∈Path.family n) : (↥s × Bool) ↪ Fin n where
  toFun a := ⟨a.1.val+if a.2 then 1 else 0,by have := (Path.family_iff.mp hs).1 _ a.1.2; split <;> omega⟩
  inj' := by
    rintro ⟨⟨i,hi⟩,a⟩ ⟨⟨j,hj⟩,b⟩ e
    have eq := congrArg Fin.val e
    obtain ⟨_,sp⟩ := Path.family_iff.mp hs
    cases a <;> cases b <;> simp only [Bool.false_eq_true,if_false,if_true,add_zero] at eq
    · simp [eq]
    · exfalso; exact sp j hj (eq ▸ hi)
    · exfalso; exact sp i hi (eq.symm ▸ hj)
    · simp [Nat.add_right_cancel eq]

def flipPorts (s : Finset ℕ) : Inv (↥s × Bool) :=
  ⟨(Equiv.refl _).prodCongr flip.1, by rintro ⟨x,b⟩; cases b <;> rfl⟩

theorem prescribed_iff {n : ℕ} {s : Finset ℕ} (hs : s∈Path.family n) (σ : Inv (Fin n)) :
    s⊆marks σ ↔ ∀ a, σ.1 (port hs a)=port hs ((flipPorts s).1 a) := by
  constructor
  · rintro sub ⟨i,b⟩
    obtain ⟨x,hx,hy⟩ := mem_marks.mp (sub i.2)
    have e : port hs (i,false)=x := Fin.ext hx.symm
    have f : σ.1 x=port hs (i,true) := Fin.ext hy
    cases b with
    | false => exact (congrArg σ.1 e).trans f
    | true => change σ.1 (port hs (i,true))=port hs (i,false); rw [←f,σ.2,e]
  · intro h i hi
    let j : ↥s := ⟨i,hi⟩
    refine mem_marks.mpr ⟨port hs (j,false),rfl,?_⟩
    have eq := congrArg Fin.val (h (j,false))
    exact eq

theorem count_prescribed {n : ℕ} {s : Finset ℕ} (hs : s∈Path.family n) :
    Nat.card {σ : Inv (Fin n) // s⊆marks σ}=number (n-2*s.card) := by
  have e := Equiv.subtypeEquivRight (prescribed_iff hs)
  change Nat.card _=_
  rw [Nat.card_congr e]
  change Nat.card (Extends (port hs) (flipPorts s))=_
  rw [count_extensions]
  simp [mul_comm]

def shapes (n k : ℕ) := (Path.family n).filter fun s => s.card=k

theorem shape_count (n k : ℕ) : (shapes n k).card=(n-k).choose k := by
  have e := Path.path_multiplicity n k
  simp only [Path.eval,Path.delta,←sum_filter,sum_const,nsmul_eq_mul,mul_one] at e
  exact_mod_cast e

theorem subshapes {n : ℕ} (σ : Inv (Fin n)) (k : ℕ) :
    (marks σ).powersetCard k=(shapes n k).filter fun s => s⊆marks σ := by
  ext s
  simp only [mem_powersetCard,shapes,mem_filter]
  constructor
  · rintro ⟨sub,sz⟩
    obtain ⟨bound,sp⟩ := Path.family_iff.mp (marks_sparse σ)
    exact ⟨⟨Path.family_iff.mpr ⟨fun i hi => bound i (sub hi),fun i hi hj => sp i (sub hi) (sub hj)⟩,sz⟩,sub⟩
  · exact fun h => ⟨h.2,h.1.2⟩

theorem moments (n k : ℕ) :
    (∑ σ : Inv (Fin n), (marks σ).card.choose k)=(n-k).choose k*number (n-2*k) := by
  classical
  have h (σ : Inv (Fin n)) : (marks σ).card.choose k=
      ∑ s∈shapes n k, if s⊆marks σ then 1 else 0 := by
    rw [←card_powersetCard,subshapes,←sum_filter]
    simp
  simp_rw [h]
  rw [sum_comm]
  calc
    _ = ∑ _s∈shapes n k, number (n-2*k) := by
      apply sum_congr rfl
      intro s hs
      obtain ⟨hp,sz⟩ := mem_filter.mp hs
      have he := count_prescribed hp
      rw [sz] at he
      rw [←he,←sum_filter]
      simp [Fintype.card_subtype]
    _ = _ := by simp [shape_count]

end
end Conjectures.Involution

/-! # The ratio of successive involution counts

The classical recurrence bounds I(n+1)/I(n) between sqrt(n+1) and
1+sqrt(n). In particular the fixed-point term in the two-step
recurrence is of lower order than its transposition term.
-/

namespace Conjectures.Involution
open Filter
open scoped Topology
noncomputable section

def pop (n : ℕ) : ℝ := number n
theorem pop_pos (n : ℕ) : 0<pop n := by unfold pop; exact_mod_cast number_pos n

theorem pop_rec (n : ℕ) : pop (n+2)=pop (n+1)+((n:ℝ)+1)*pop n := by
  unfold pop
  exact_mod_cast number_rec n

def ratio (n : ℕ) := pop (n+1)/pop n
theorem ratio_pos (n : ℕ) : 0<ratio n := div_pos (pop_pos _) (pop_pos _)

theorem ratio_rec (n : ℕ) : ratio (n+1)=1+((n:ℝ)+1)/ratio n := by
  unfold ratio
  rw [pop_rec]
  field_simp [(pop_pos n).ne',(pop_pos (n+1)).ne']

theorem sqrt_aux (x : ℝ) (hx : 0≤x) :
    Real.sqrt (x+1)≤1+x/(1+Real.sqrt x) := by
  have hp : 0<1+Real.sqrt x := by positivity
  have he : 1+x/(1+Real.sqrt x)=((1+Real.sqrt x)+x)/(1+Real.sqrt x) := by
    field_simp
  rw [he]
  apply (le_div_iff₀ hp).mpr
  have alg (u : ℝ) : (u^2+1)*(1+u)^2 ≤ (1+u+u^2)^2 := by nlinarith [sq_nonneg u]
  have hsq := alg (Real.sqrt x)
  rw [Real.sq_sqrt hx] at hsq
  have hh : (Real.sqrt (x+1)*(1+Real.sqrt x))^2 ≤ ((1+Real.sqrt x)+x)^2 := by
    rwa [mul_pow,Real.sq_sqrt (by positivity)]
  nlinarith [show 0≤1+Real.sqrt x+x by positivity]

theorem ratio_bounds (n : ℕ) : Real.sqrt ((n:ℝ)+1)≤ratio n ∧ ratio n≤1+Real.sqrt n := by
  induction n with
  | zero => norm_num [ratio,pop,number_zero,number_one]
  | succ n ih =>
    rw [ratio_rec,Nat.cast_succ]
    have hs : Real.sqrt (n:ℝ)≤Real.sqrt ((n:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
    have hp := ratio_pos n
    have hq : 0<Real.sqrt ((n:ℝ)+1) := by positivity
    constructor
    · apply (sqrt_aux ((n:ℝ)+1) (by positivity)).trans
      gcongr
      exact ih.2.trans (by linarith)
    · have he : ((n:ℝ)+1)/Real.sqrt ((n:ℝ)+1)=Real.sqrt ((n:ℝ)+1) :=
        (div_eq_iff hq.ne').mpr (by nlinarith [Real.sq_sqrt (show 0≤(n:ℝ)+1 by positivity)])
      rw [←he]
      gcongr
      exact ih.1

theorem nat_plus_atTop (c : ℝ) : Tendsto (fun n : ℕ => (n:ℝ)+c) atTop atTop :=
  tendsto_atTop_add_const_right _ c tendsto_natCast_atTop_atTop

theorem ratio_small : Tendsto (fun n : ℕ => ratio n/((n:ℝ)+1)) atTop (𝓝 0) := by
  have h := nat_plus_atTop 1
  have ha := tendsto_inv_atTop_zero.comp h
  have hb := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h)
  apply squeeze_zero (fun n => div_nonneg (ratio_pos n).le (by positivity))
  · intro n
    calc
      _ ≤ (1+Real.sqrt ((n:ℝ)+1))/((n:ℝ)+1) := by
        gcongr
        exact (ratio_bounds n).2.trans (by gcongr; linarith)
      _ = ((n:ℝ)+1)⁻¹+(Real.sqrt ((n:ℝ)+1))⁻¹ := by
        rw [add_div,one_div,Real.sqrt_div_self]
  · simpa using ha.add hb

def factor (n k : ℕ) : ℝ := ((n:ℝ)+k+1)/((n:ℝ)+2*k+1+ratio (n+2*k))

theorem factor_le (n k : ℕ) : factor n k≤1 := by
  have h := ratio_pos (n+2*k)
  apply (div_le_one (by positivity)).mpr
  linarith

theorem factor_limit (k : ℕ) : Tendsto (fun n => factor n k) atTop (𝓝 1) := by
  have ha := ratio_small.comp (tendsto_add_atTop_nat (2*k))
  have hb := (tendsto_const_nhds (x := (k:ℝ))).mul
    (tendsto_inv_atTop_zero.comp (nat_plus_atTop (2*(k:ℝ)+1)))
  have denom : Tendsto (fun n : ℕ => 1+ratio (n+2*k)/((n:ℝ)+2*k+1)) atTop (𝓝 1) := by
    simpa [Function.comp_def,add_assoc] using (tendsto_const_nhds (x := (1:ℝ))).add ha
  have numer : Tendsto (fun n : ℕ => 1-(k:ℝ)/((n:ℝ)+2*k+1)) atTop (𝓝 1) := by
    simpa [Function.comp_def,div_eq_mul_inv,add_assoc] using (tendsto_const_nhds (x := (1:ℝ))).sub hb
  have lim := numer.div denom (by norm_num)
  convert lim using 1
  · funext n
    have hr := ratio_pos (n+2*k)
    have h₁ : (n:ℝ)+2*k+1≠0 := by positivity
    have h₂ : (n:ℝ)+2*k+1+ratio (n+2*k)≠0 := by positivity
    simp only [Pi.div_apply]
    unfold factor
    field_simp
    <;> ring
  · norm_num

end
end Conjectures.Involution

/-! # Bounds and limits for binomial moments of adjacent transpositions -/

namespace Conjectures.Involution
open Filter
open scoped Topology
noncomputable section

def moment (n k : ℕ) : ℝ := ((n-k).choose k:ℝ)*pop (n-2*k)/pop n

theorem moment_zero (n : ℕ) : moment n 0=1 := by simp [moment,(pop_pos n).ne']

theorem pop_two (n : ℕ) : pop (n+2)=((n:ℝ)+1+ratio n)*pop n := by
  rw [pop_rec,ratio]
  field_simp [(pop_pos n).ne']
  <;> ring

theorem moment_step (n k : ℕ) :
    moment (n+2*(k+1)) (k+1)=moment (n+2*k) k*factor n k/(k+1) := by
  have e := congrArg (fun z : ℕ => (z:ℝ)) (Nat.add_one_mul_choose_eq (n+k) k)
  push_cast at e
  unfold moment factor
  rw [show n+2*(k+1)-(k+1)=n+k+1 by omega,show n+2*k-k=n+k by omega,
    Nat.add_sub_cancel,Nat.add_sub_cancel,show n+2*(k+1)=n+2*k+2 by omega,pop_two]
  push_cast
  have a := pop_pos (n+2*k)
  have b := ratio_pos (n+2*k)
  have hp : (n:ℝ)+2*k+1+ratio (n+2*k)≠0 := by positivity
  field_simp
  linear_combination pop n*e*(-1)

theorem moment_nonneg (n k : ℕ) : 0≤moment n k := by
  have := pop_pos (n-2*k)
  have := pop_pos n
  unfold moment
  positivity

theorem moment_above {n k : ℕ} (h : n<2*k) : moment n k=0 := by
  have hk : n-k<k := by omega
  simp [moment,Nat.choose_eq_zero_of_lt hk]

theorem offset_bound (n k : ℕ) : moment (n+2*k) k≤1/(k.factorial:ℝ) := by
  induction k with
  | zero => simp [moment_zero]
  | succ k ih =>
    rw [moment_step,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    have h : moment (n+2*k) k*factor n k≤moment (n+2*k) k :=
      mul_le_of_le_one_right (moment_nonneg ..) (factor_le ..)
    have hk : 0<(k:ℝ)+1 := by positivity
    apply (div_le_iff₀ hk).mpr
    calc
      _ ≤ 1/(k.factorial:ℝ) := h.trans ih
      _ = _ := by field_simp

theorem moment_bound (n k : ℕ) : moment n k≤1/(k.factorial:ℝ) := by
  by_cases h : 2*k≤n
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' h
    exact offset_bound m k
  · rw [moment_above (by omega)]
    positivity

theorem offset_limit (k : ℕ) :
    Tendsto (fun n => moment (n+2*k) k) atTop (𝓝 (1/(k.factorial:ℝ))) := by
  induction k with
  | zero => simp [moment_zero,tendsto_const_nhds]
  | succ k ih =>
    simp only [moment_step]
    have h := (ih.mul (factor_limit k)).div_const ((k:ℝ)+1)
    simpa [Nat.factorial_succ,div_eq_mul_inv,mul_comm,mul_assoc,mul_left_comm] using h

theorem moment_limit (k : ℕ) : Tendsto (fun n => moment n k) atTop (𝓝 (1/(k.factorial:ℝ))) :=
  (tendsto_add_atTop_iff_nat (2*k)).mp (offset_limit k)

end
end Conjectures.Involution

/-! # Recovering point probabilities from binomial moments

Binomial inversion is finite at every n. Its alternating sum can
also be written as an infinite sum, since no involution on n points
has more than floor(n/2) adjacent transpositions.
-/

namespace Conjectures.Involution
open Finset
noncomputable section
open scoped Classical

def frequency (n r : ℕ) := ((univ : Finset (Inv (Fin n))).filter fun σ => (marks σ).card=r).card
def probability (n r : ℕ) : ℝ := frequency n r/pop n

theorem alt_choose (n a : ℕ) (h : a≤n) :
    (∑ j∈range (n+1), (-1:ℝ)^j*(a.choose j:ℝ))=if a=0 then 1 else 0 := by
  have e : (∑ j∈range (a+1), (-1:ℝ)^j*(a.choose j:ℝ))=if a=0 then 1 else 0 := by
    split <;> rename_i hx
    · subst a; simp
    · exact_mod_cast Int.alternating_sum_range_choose_of_ne hx
  rw [←e]
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ h))
  intro i _ hi
  rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hi; omega)]
  simp

theorem invert_binomial (n a r : ℕ) (ha : a≤n) :
    (∑ j∈range (n+1), (-1:ℝ)^j*((r+j).choose r:ℝ)*(a.choose (r+j):ℝ))=
      if a=r then 1 else 0 := by
  have term (j : ℕ) : (-1:ℝ)^j*((r+j).choose r:ℝ)*(a.choose (r+j):ℝ)=
      (a.choose r:ℝ)*((-1:ℝ)^j*((a-r).choose j:ℝ)) := by
    have e := Nat.choose_mul (n:=a) (k:=r+j) (s:=r) (by omega)
    rw [Nat.add_sub_cancel_left] at e
    have q := congrArg (fun z : ℕ => (z:ℝ)) e
    push_cast at q
    linear_combination (-1:ℝ)^j*q
  simp only [term,←mul_sum,alt_choose n (a-r) (by omega)]
  by_cases h : a=r
  · simp [h]
  · by_cases le : a<r
    · simp [Nat.choose_eq_zero_of_lt le,h]
    · simp [show a-r≠0 by omega,h]

theorem marks_bound {n : ℕ} (σ : Inv (Fin n)) : (marks σ).card≤n := by
  calc
    _ ≤ (range n).card := card_le_card (fun i hi => by
      obtain ⟨x,e,_⟩ := mem_marks.mp hi
      exact mem_range.mpr (e ▸ x.isLt))
    _ = _ := card_range n

theorem prob_sum (n r : ℕ) : probability n r=∑ j∈range (n+1),
    (-1:ℝ)^j*((r+j).choose r:ℝ)*moment n (r+j) := by
  have f : (frequency n r:ℝ)=∑ σ : Inv (Fin n), if (marks σ).card=r then 1 else 0 := by
    rw [←sum_filter]
    simp [frequency]
  have m (k : ℕ) : ∑ σ : Inv (Fin n), ((marks σ).card.choose k:ℝ)=
      ((n-k).choose k:ℝ)*pop (n-2*k) := by unfold pop; exact_mod_cast moments n k
  rw [probability,f]
  simp_rw [←invert_binomial n _ r (marks_bound _)]
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro j _
  rw [←mul_sum,m]
  unfold moment
  ring

theorem prob_tsum (n r : ℕ) : probability n r=∑' j : ℕ,
    (-1:ℝ)^j*((r+j).choose r:ℝ)*moment n (r+j) := by
  rw [prob_sum,tsum_eq_sum (s:=range (n+1))]
  intro j hj
  rw [moment_above (by simp only [mem_range] at hj; omega),mul_zero]

end
end Conjectures.Involution

/-! # OEIS A217876 — a Poisson law for neighboring transpositions

For a uniform involution the number of cycles (i,i+1) converges
in distribution to Poisson(1). The exact point probabilities come
from binomial inversion. The factorial bound on all moments gives
a uniform summable majorant, so each individual probability has
the claimed limit.
-/

namespace Conjectures.Involution
open Filter Finset
open scoped Topology
noncomputable section

theorem choose_factorial_inv (r j : ℕ) :
    ((r+j).choose r:ℝ)*(1/((r+j).factorial:ℝ))=(1/(r.factorial:ℝ))*(1/(j.factorial:ℝ)) := by
  have h := Nat.choose_mul_factorial_mul_factorial (show r≤r+j by omega)
  rw [Nat.add_sub_cancel_left] at h
  have eq := congrArg (fun n : ℕ => (n:ℝ)) h
  push_cast at eq
  field_simp
  linear_combination eq

def signedTerm (r n j : ℕ) : ℝ := (-1:ℝ)^j*((r+j).choose r:ℝ)*moment n (r+j)

theorem signed_limit (r j : ℕ) : Tendsto (fun n => signedTerm r n j) atTop
    (𝓝 ((1/(r.factorial:ℝ))*((-1:ℝ)^j/(j.factorial:ℝ)))) := by
  have e : (-1:ℝ)^j*((r+j).choose r:ℝ)*(1/((r+j).factorial:ℝ))=
      (1/(r.factorial:ℝ))*((-1:ℝ)^j/(j.factorial:ℝ)) := by
    rw [mul_assoc,choose_factorial_inv]
    ring
  rw [←e]
  exact (moment_limit (r+j)).const_mul _

theorem signed_bound (r n j : ℕ) : ‖signedTerm r n j‖≤(1/(r.factorial:ℝ))*(1/(j.factorial:ℝ)) := by
  rw [signedTerm,norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (moment_nonneg ..),←choose_factorial_inv]
  gcongr
  exact moment_bound ..

theorem poisson (r : ℕ) : Tendsto (fun n => probability n r) atTop
    (𝓝 (Real.exp (-1)/(r.factorial:ℝ))) := by
  have hs : Summable (fun j : ℕ => (1/(r.factorial:ℝ))*(1/(j.factorial:ℝ))) := by
    simpa only [one_pow] using (Real.summable_pow_div_factorial 1).mul_left (1/(r.factorial:ℝ))
  have h := tendsto_tsum_of_dominated_convergence hs (signed_limit r)
    (Filter.Eventually.of_forall fun n j => signed_bound r n j)
  have e : (∑' j : ℕ, (-1:ℝ)^j/(j.factorial:ℝ))=Real.exp (-1) := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  rw [tsum_mul_left,e] at h
  have he : (fun n => probability n r)=(fun n => ∑' j, signedTerm r n j) := funext fun n => prob_tsum n r
  rw [he,div_eq_inv_mul]
  simpa only [one_div] using h

theorem no_adjacent_limit : Tendsto (fun n => probability n 0) atTop (𝓝 (1/Real.exp 1)) := by
  simpa [Real.exp_neg,one_div] using poisson 0

end
end Conjectures.Involution

/-! # The ordinary series for avoiding adjacent pairs

The inclusion–exclusion sum is the coefficient form of
A(x) = I(x/(1+x²))/(1+x²), where I is the generating series
for unrestricted involutions.
-/

namespace Conjectures.Involution
open Finset PowerSeries
noncomputable section
open scoped Classical
abbrev PS := PowerSeries ℝ

def I : PS := mk pop
def B : PS := 1+X^2
def H : PS := expand 2 (by decide) (rescale (-1:ℝ) (invOneSubPow ℝ 1).val)
def arg : PS := X*H
def avoidingSeries : PS := H*I.subst arg

theorem BH : B*H=1 := by
  have e := (invOneSubPow ℝ 1).inv_val
  rw [invOneSubPow_inv_eq_one_sub_pow,pow_one] at e
  have he := congrArg (fun s : PS => expand 2 (by decide) (rescale (-1:ℝ) s)) e
  simpa [B,H,rescale_X,expand_X] using he

theorem arg_subst : HasSubst arg := HasSubst.of_constantCoeff_zero' (by simp [arg])

theorem H_power (m : ℕ) : H^(m+1)=expand 2 (by decide) (rescale (-1:ℝ) (invOneSubPow ℝ (m+1)).val) := by
  unfold H
  rw [←map_pow,←map_pow]
  congr 2
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ,ih,invOneSubPow_add ℝ (m+1) 1]; rfl

theorem H_coeff (m l : ℕ) : coeff l (H^(m+1))=
    if 2∣l then (-1:ℝ)^(l/2)*((m+l/2).choose m:ℝ) else 0 := by
  rw [H_power,coeff_expand]
  simp only [coeff_rescale,invOneSubPow_val_succ_eq_mk_add_choose,coeff_mk]

theorem reflect_even {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → ℕ → R) :
    (∑ d∈range (n+1), if 2∣n-d then f d ((n-d)/2) else 0)=
    ∑ j∈range (n/2+1), f (n-2*j) j := by
  rw [←sum_filter]
  apply sum_bij' (fun d _ => (n-d)/2) (fun j _ => n-2*j)
  · intro d hd; simp only [mem_filter,mem_range] at *; omega
  · intro j hj; simp only [mem_filter,mem_range] at *; omega
  · intro d hd; simp only [mem_filter,mem_range] at *; omega
  · intro j hj; simp only [mem_range] at *; omega
  · intro d hd; simp only [mem_filter,mem_range] at hd; congr 2 <;> omega

theorem freq_zero_sum (n : ℕ) : (frequency n 0:ℝ)=
    ∑ j∈range (n/2+1), (-1:ℝ)^j*((n-j).choose j:ℝ)*pop (n-2*j) := by
  have e := prob_sum n 0
  simp only [probability,moment,zero_add,Nat.choose_zero_right,Nat.cast_one,mul_one] at e
  have eq : (frequency n 0:ℝ)=∑ j∈range (n+1), (-1:ℝ)^j*((n-j).choose j:ℝ)*pop (n-2*j) := by
    apply (div_left_inj' (pop_pos n).ne').mp
    rw [sum_div]
    convert e using 2 <;> ring
  rw [eq]
  symm
  apply sum_subset (range_mono (by omega))
  intro j _ hj
  have h : n-j<j := by simp only [mem_range] at hj; omega
  simp [Nat.choose_eq_zero_of_lt h]

theorem coeff_avoiding (n : ℕ) : coeff n avoidingSeries=(frequency n 0:ℝ) := by
  have lift : (X*I).subst arg=X*avoidingSeries := by
    rw [subst_mul arg_subst,subst_X arg_subst,avoidingSeries,arg,mul_assoc]
  have work := congrArg (coeff (n+1)) lift
  rw [show X*avoidingSeries=avoidingSeries*X by ring,coeff_succ_mul_X,coeff_subst' arg_subst] at work
  have bound : Function.support (fun d => coeff d (X*I) • coeff (n+1) (arg^d)) ⊆
      (range (n+2) : Set ℕ) := by
    intro d hd
    by_contra hn
    have h : ¬d≤n+1 := by change d∉range (n+2) at hn; simp only [mem_range] at hn; omega
    apply hd
    simp [arg,mul_pow,coeff_X_pow_mul',h]
  rw [finsum_eq_sum_of_support_subset _ bound,sum_range_succ'] at work
  simp only [pow_zero,coeff_zero_eq_constantCoeff_apply,map_mul,constantCoeff_X,zero_mul,zero_smul,add_zero] at work
  rw [←work,freq_zero_sum,←reflect_even n (fun d j => (-1:ℝ)^j*((n-j).choose j:ℝ)*pop d)]
  apply sum_congr rfl
  intro d hd
  have hd' : d≤n := Nat.le_of_lt_succ (mem_range.mp hd)
  rw [mul_comm X I,coeff_succ_mul_X,I,coeff_mk,arg,mul_pow,coeff_X_pow_mul',if_pos (by omega),
    Nat.succ_sub_succ_eq_sub,H_coeff,smul_eq_mul]
  split <;> rename_i h
  · have he : d+(n-d)/2=n-(n-d)/2 := by omega
    have hj : (n-(n-d)/2)-d=(n-d)/2 := by omega
    rw [he,←Nat.choose_symm (by omega : d≤n-(n-d)/2),hj]
    ring
  · simp

end
end Conjectures.Involution

/-! # The fourth-order recurrence for zero neighboring transpositions

The ordinary-series substitution for avoiding adjacent pairs transports
the differential equation for the unrestricted involution numbers into
the recurrence in the title of OEIS A170941.
-/

namespace Conjectures.Involution
open PowerSeries Finset
noncomputable section

theorem pop_ode : X^3*derivative ℝ I=(1-X-X^2)*I-1 := by
  apply PowerSeries.ext
  intro n
  rw [sub_mul,sub_mul,one_mul,show X*I=X^1*I by rw [pow_one]]
  simp only [map_sub,coeff_X_pow_mul',coeff_derivative,I,coeff_mk,coeff_one]
  match n with
  | 0 | 1 | 2 => norm_num [pop,number_zero,number_one,number_rec]
  | m+3 =>
    simp only [show 3≤m+3 by omega,show 1≤m+3 by omega,show 2≤m+3 by omega,if_true,
      show m+3≠0 by omega,if_false,Nat.add_sub_cancel,show m+3-1=m+2 by omega,
      show m+3-2=m+1 by omega,sub_zero]
    have e := pop_rec (m+1)
    push_cast at *
    linarith

theorem dH : derivative ℝ H= -2*X*H^2 := by
  have h := congrArg (derivative ℝ) BH
  simp only [B,Derivation.leibniz,map_add,Derivation.map_one_eq_zero,derivative_pow,derivative_X,
    Nat.cast_ofNat,zero_add,Nat.reduceSub,pow_one,mul_one] at h
  have b := BH
  unfold B at b
  linear_combination H*h-(derivative ℝ H)*b

theorem darg : derivative ℝ arg=(1-X^2)*H^2 := by
  rw [arg,Derivation.leibniz,derivative_X,dH]
  have b := BH
  unfold B at b
  linear_combination -H*b

theorem avoiding_ode : X^3*derivative ℝ avoidingSeries=
    (1-X-X^2+X^3-X^4)*avoidingSeries-(1-X^2) := by
  have e := congrArg (substAlgHom arg_subst (R:=ℝ)) pop_ode
  simp only [map_mul,map_sub,map_pow,map_one,substAlgHom_X,coe_substAlgHom] at e
  have bh := BH
  unfold B at bh
  rw [avoidingSeries,Derivation.leibniz,derivative_subst arg_subst,dH,darg]
  unfold arg at e ⊢
  linear_combination (1-X^2)*e-(H*X^2-X^2+1)*(I.subst (X*H))*bh

theorem avoiding_rec (m : ℕ) : (frequency (m+4) 0:ℝ)=
    frequency (m+3) 0+((m:ℝ)+3)*frequency (m+2) 0-frequency (m+1) 0+frequency m 0 := by
  have h := congrArg (coeff (m+4)) avoiding_ode
  rw [sub_mul,add_mul,sub_mul,sub_mul,one_mul,show X*avoidingSeries=X^1*avoidingSeries by rw [pow_one]] at h
  simp only [map_sub,map_add,coeff_X_pow_mul',coeff_derivative,coeff_one,coeff_X_pow,
    show 1≤m+4 by omega,show 2≤m+4 by omega,show 3≤m+4 by omega,show 4≤m+4 by omega,
    if_true,show m+4≠0 by omega,show m+4≠2 by omega,show 2≠m+4 by omega,if_false,
    Nat.add_sub_cancel,show m+4-3=m+1 by omega,show m+4-2=m+2 by omega,
    show m+4-1=m+3 by omega,coeff_avoiding,Nat.cast_add,Nat.cast_one] at h
  linarith

end
end Conjectures.Involution

/-! # OEIS A170941 — the zero-adjacency limit

The sequence in the title is defined by its four seeds and its
fourth-order recurrence. It counts involutions with no adjacent
transpositions. Its ratio to the telephone numbers tends to 1/e.
-/

namespace Conjectures.Involution
open Filter Finset
open scoped Topology
noncomputable section

def avoid : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | m+4 => avoid (m+3)+((m:ℤ)+3)*avoid (m+2)-avoid (m+1)+avoid m

theorem avoid_card (n : ℕ) : (avoid n:ℝ)=(frequency n 0:ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [freq_zero_sum]
      norm_num [avoid,sum_range_succ,pop,number_zero,number_one,number_rec,Nat.choose]
    | m+4 =>
      rw [avoid,avoiding_rec]
      push_cast
      rw [ih _ (by omega),ih _ (by omega),ih _ (by omega),ih _ (by omega)]

def telephone : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | m+2 => telephone (m+1)+(m+1)*telephone m

theorem telephone_card (n : ℕ) : telephone n=number n := by
  induction n using Nat.twoStepInduction with
  | zero => exact number_zero.symm
  | one => exact number_one.symm
  | more n h₀ h₁ => rw [telephone,h₁,h₀,number_rec]

theorem avoid_limit : Tendsto (fun n => (avoid n:ℝ)/(telephone n:ℝ)) atTop (𝓝 (1/Real.exp 1)) := by
  simpa only [avoid_card,telephone_card,probability,pop] using no_adjacent_limit

end
end Conjectures.Involution

open Conjectures.Involution Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a170941.main := by
  classical
  have av (n : ℕ) : OMA.S_oeis_a170941.a n=avoid n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 | 1 | 2 | 3 => rfl
      | m+4 => rw [OMA.S_oeis_a170941.a,avoid,ih _ (by omega),ih _ (by omega),ih _ (by omega),ih _ (by omega)]
  have tel (n : ℕ) : OMA.S_oeis_a170941.I n=telephone n := by
    induction n using Nat.twoStepInduction with
    | zero => rfl
    | one => rfl
    | more n ha hb => rw [OMA.S_oeis_a170941.I,telephone,hb,ha]
  simp only [av,tel]
  refine ⟨fun n => ⟨?_,telephone_card n⟩,avoid_limit⟩
  have eq : (univ : Finset (Conjectures.Involution.Inv (Fin n))).filter OMA.S_oeis_a170941.avoids=
      univ.filter (fun σ => (marks σ).card=0) := by
    apply filter_congr
    intro σ _
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    simp only [OMA.S_oeis_a170941.avoids,mem_marks]
    constructor
    · rintro h i ⟨x,rfl,hx⟩
      exact h x hx
    · intro h x hx
      exact h x.val ⟨x,rfl,hx⟩
  rw [eq]
  exact_mod_cast avoid_card n
