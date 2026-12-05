import OMAStatements.S_oeis_a007052
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.OfFn
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Fin

/-! # The block-label words of Wiseman's ordered partitions

Write down the block labels of the elements in decreasing order.
For a pair of positions, the label of the smaller element is at most
one greater than the label of the larger. In a prefix built in increasing
element order, the only smaller label that may still be missing is the
one immediately below the maximum.
-/

namespace Conjectures.OrderedPartition
noncomputable section

def high : List ℕ → ℕ
  | [] => 0
  | x::w => max x (high w)

theorem le_high {w : List ℕ} {x : ℕ} (hx : x∈w) : x≤high w := by
  induction w with
  | nil => simp at hx
  | cons a w ih =>
    rcases List.mem_cons.mp hx with rfl|h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right ..)

theorem high_mem {w : List ℕ} (hw : w≠[]) : high w∈w := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    by_cases h : high w≤a
    · simp [high,max_eq_left h]
    · have hn : w≠[] := by rintro rfl; simp [high] at h
      exact List.mem_cons_of_mem _ (by simpa [high,max_eq_right (le_of_not_ge h)] using ih hn)

def ordered (w : List ℕ) := w.Pairwise (fun b a => a≤b+1)
def full (w : List ℕ) := ∀ j≤high w, j∈w
def admissible (w : List ℕ) := ordered w ∧ ∀ j, j+1<high w → j∈w

theorem ordered_cons {x : ℕ} {w : List ℕ} : ordered (x::w) ↔ ordered w ∧ high w≤x+1 := by
  rw [ordered,List.pairwise_cons]
  constructor
  · rintro ⟨h,hw⟩
    by_cases hn : w=[]
    · simp [hn,high,ordered]
    · exact ⟨hw,h _ (high_mem hn)⟩
  · rintro ⟨hw,h⟩
    exact ⟨fun j hj => (le_high hj).trans h,hw⟩

theorem full_iff {w : List ℕ} (hw : w≠[]) (ha : admissible w) :
    full w ↔ high w=0 ∨ high w-1∈w := by
  constructor
  · intro h
    exact Or.inr (h _ (by omega))
  · intro h j hj
    by_cases he : j=high w
    · exact he ▸ high_mem hw
    · rcases h with h|h
      · omega
      · by_cases e : j=high w-1
        · exact e ▸ h
        · exact ha.2 j (by omega)

theorem admissible_cons {w : List ℕ} (hw : w≠[]) (x : ℕ) :
    admissible (x::w) ↔ admissible w ∧ high w≤x+1 ∧ x≤high w+2 ∧ (high w<x → full w) := by
  constructor
  · rintro ⟨ho,hfill⟩
    obtain ⟨ho,hlo⟩ := ordered_cons.mp ho
    have ha : admissible w := by
      refine ⟨ho,fun j hj => ?_⟩
      have e := hfill j (lt_of_lt_of_le hj (le_max_right x (high w)))
      exact (List.mem_cons.mp e).resolve_left (by omega)
    have hi : x≤high w+2 := by
      by_contra! h
      have e := hfill (high w+1) (lt_of_lt_of_le (by omega) (le_max_left x (high w)))
      rcases List.mem_cons.mp e with h'|h'
      · omega
      · have := le_high h'; omega
    refine ⟨ha,hlo,hi,fun hx j hj => ?_⟩
    by_cases e : j=high w
    · exact e ▸ high_mem hw
    · have e' := hfill j (lt_of_lt_of_le (by omega) (le_max_left x (high w)))
      exact (List.mem_cons.mp e').resolve_left (by omega)
  · rintro ⟨ha,hlo,hi,hfull⟩
    refine ⟨ordered_cons.mpr ⟨ha.1,hlo⟩,fun j hj => ?_⟩
    change j+1<max x (high w) at hj
    by_cases h : high w<x
    · rw [max_eq_left h.le] at hj
      exact List.mem_cons_of_mem _ (hfull h j (by omega))
    · rw [max_eq_right (le_of_not_gt h)] at hj
      exact List.mem_cons_of_mem _ (ha.2 j hj)

end
end Conjectures.OrderedPartition

/-! # The three states of an admissible prefix -/

namespace Conjectures.OrderedPartition
open Finset
noncomputable section

inductive Status | small | big | gap deriving DecidableEq
open Status

def status (w : List ℕ) : Status :=
  if high w=0 then small else if high w-1∈w then big else gap

def letters (w : List ℕ) : Finset ℕ :=
  match status w with
  | small => {0,1,2}
  | big => {high w-1,high w,high w+1,high w+2}
  | gap => {high w-1,high w}

theorem legal {w : List ℕ} (hw : w≠[]) (ha : admissible w) (x : ℕ) :
    x∈letters w ↔ admissible (x::w) := by
  rw [admissible_cons hw,and_iff_right ha,full_iff hw ha]
  unfold letters status
  split_ifs with h₀ h
  all_goals simp_all only [Finset.mem_insert,Finset.mem_singleton]
  all_goals simp; constructor <;> intro hx <;> omega

theorem status_eq_full {w : List ℕ} (hw : w≠[]) (ha : admissible w) :
    full w ↔ status w≠gap := by
  rw [full_iff hw ha]
  unfold status
  split_ifs <;> simp_all

theorem status_same (w : List ℕ) : status (high w::w)=status w := by
  by_cases h : high w=0
  · simp [status,high,h]
  · have h' : high w-1≠high w := by omega
    simp [status,high,h,h']

theorem status_prev (w : List ℕ) (hm : high w≠0) : status ((high w-1)::w)=big := by
  simp [status,high,hm]

theorem status_up (w : List ℕ) (hw : w≠[]) : status ((high w+1)::w)=big := by
  simp [status,high,high_mem hw]

theorem status_jump (w : List ℕ) : status ((high w+2)::w)=gap := by
  have h : high w+1∉w := by intro hi; have := le_high hi; omega
  simp [status,high,h]

def weight (a b c : ℕ) : Status → ℕ
  | small => a
  | big => b
  | gap => c

theorem weight_step (w : List ℕ) (hw : w≠[]) (a b c : ℕ) :
    ∑ x ∈ letters w, weight a b c (status (x::w)) =
      weight (a+b+c) (3*b+c) (b+c) (status w) := by
  by_cases hm : high w=0
  · have hs : status w=small := by simp [status,hm]
    have h₀ := status_same w
    have h₁ := status_up w hw
    have h₂ := status_jump w
    simp only [hm,zero_add,hs] at h₀ h₁ h₂
    simp [letters,hs,h₀,h₁,h₂,weight,add_assoc]
  · have lt : high w-1<high w := by omega
    have ne₁ : high w-1≠high w+1 := by omega
    have ne₂ : high w-1≠high w+2 := by omega
    by_cases hf : high w-1∈w
    · have hs : status w=big := by simp [status,hm,hf]
      simp [letters,hs,lt.ne,ne₁,ne₂,status_same,status_prev w hm,status_up w hw,
        status_jump,weight]
      omega
    · have hs : status w=gap := by simp [status,hm,hf]
      simp [letters,hs,lt.ne,status_same,status_prev w hm,weight]

end
end Conjectures.OrderedPartition

/-! # Enumeration of the complete block-label words -/

namespace Conjectures.OrderedPartition
open Finset Status
noncomputable section

def children (w : List ℕ) := (letters w).image (fun x => x::w)

def layer : ℕ → Finset (List ℕ)
  | 0 => {[0],[1]}
  | n+1 => (layer n).biUnion children

theorem singleton_admissible (x : ℕ) : admissible [x] ↔ x=0 ∨ x=1 := by
  simp only [admissible,ordered,List.pairwise_singleton,true_and,high,max_zero,
    List.mem_singleton]
  constructor
  · intro h
    by_contra! e
    have := h 0 (by omega)
    omega
  · rintro (rfl|rfl) j hj <;> omega

theorem layer_iff (n : ℕ) (w : List ℕ) : w∈layer n ↔ w.length=n+1 ∧ admissible w := by
  induction n generalizing w with
  | zero =>
    cases w with
    | nil => simp [layer]
    | cons x w =>
      cases w with
      | nil => simp [layer,singleton_admissible]
      | cons y w => simp [layer]
  | succ n ih =>
    cases w with
    | nil => simp [layer,children]
    | cons x w =>
      have mem : x::w∈layer (n+1) ↔ w∈layer n ∧ x∈letters w := by
        simp [layer,children]
      rw [mem,ih]
      constructor
      · rintro ⟨⟨hl,ha⟩,hx⟩
        have hw : w≠[] := by rintro rfl; simp at hl
        exact ⟨by simp [hl],(legal hw ha x).mp hx⟩
      · rintro ⟨hl,ha⟩
        have hl' : w.length=n+1 := by simpa using hl
        have hw : w≠[] := by rintro rfl; simp at hl'
        have h := ((admissible_cons hw x).mp ha).1
        exact ⟨⟨hl',h⟩,(legal hw h x).mpr ha⟩

def weighted (n a b c : ℕ) := ∑ w ∈ layer n, weight a b c (status w)

theorem weighted_succ (n a b c : ℕ) :
    weighted (n+1) a b c = weighted n (a+b+c) (3*b+c) (b+c) := by
  unfold weighted
  rw [layer,Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro w hw
    have hl := ((layer_iff _ _).mp hw).1
    have hn : w≠[] := by rintro rfl; simp at hl
    rw [children,Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).1)]
    exact weight_step w hn a b c
  · intro u _ v _ h
    apply Finset.disjoint_left.mpr
    intro w hu hv
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y,_,hy⟩ := Finset.mem_image.mp hv
    exact h (List.cons.inj hy).2.symm

def counts : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | n+1 => (1+3*(counts n).1+(counts n).2,1+(counts n).1+(counts n).2)

theorem weighted_eq (n a b c : ℕ) : weighted n a b c=a+b*(counts n).1+c*(counts n).2 := by
  induction n generalizing a b c with
  | zero => simp [weighted,layer,status,high,weight,counts]
  | succ n ih => rw [weighted_succ,ih]; simp only [counts]; ring

def sequence : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | n+2 => 4*sequence (n+1)-2*sequence n

theorem complete_count (n : ℕ) : weighted n 1 1 0=sequence n := by
  simp only [weighted_eq,one_mul,zero_mul,add_zero]
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih₀ ih₁ =>
    rw [sequence,← ih₀,← ih₁]
    simp only [counts]
    omega

end
end Conjectures.OrderedPartition

/-! # Wiseman's ordered set partition conjecture (OEIS A007052)

Assign to each element its block number. Requiring the image to be an
initial interval forces all the ordered blocks to be nonempty. If an
element lies two or more blocks before another, it must be the smaller
element. The resulting count obeys the defining A007052 recurrence.
-/

namespace Conjectures.OrderedPartition
open Finset Status
noncomputable section

def packed {N : ℕ} (f : Fin N → ℕ) := ∃ b : ℕ, ∀ j : ℕ, (∃ i, f i=j) ↔ j<b

def restriction {N : ℕ} (f : Fin N → ℕ) := ∀ i j : Fin N, f i+1<f j → i<j

def Partitions (n : ℕ) := {f : Fin (n+1) → ℕ // packed f ∧ restriction f}

def wordOf {N : ℕ} (f : Fin N → ℕ) := List.ofFn fun i => f i.rev

theorem word_ne {n : ℕ} (f : Fin (n+1) → ℕ) : wordOf f≠[] := by simp [wordOf]

theorem word_mem {N : ℕ} (f : Fin N → ℕ) (j : ℕ) :
    j∈wordOf f ↔ ∃ i, f i=j := by
  rw [wordOf,List.mem_ofFn]
  exact ⟨fun ⟨i,h⟩ => ⟨i.rev,h⟩,fun ⟨i,h⟩ => ⟨i.rev,by simpa using h⟩⟩

theorem packed_iff {n : ℕ} (f : Fin (n+1) → ℕ) : packed f ↔ full (wordOf f) := by
  constructor
  · rintro ⟨b,h⟩ j hj
    have he := (h _).mp ((word_mem _ _).mp (high_mem (word_ne f)))
    exact (word_mem _ _).mpr ((h _).mpr (by omega))
  · intro h
    refine ⟨high (wordOf f)+1,fun j => ?_⟩
    rw [← word_mem]
    exact ⟨fun hj => Nat.lt_succ_of_le (le_high hj),fun hj => h _ (Nat.le_of_lt_succ hj)⟩

theorem restriction_iff {N : ℕ} (f : Fin N → ℕ) : restriction f ↔ ordered (wordOf f) := by
  rw [ordered,wordOf,List.pairwise_ofFn]
  constructor
  · intro h i j hij
    by_contra! e
    have := h i.rev j.rev e
    have h' : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
    exact (not_lt_of_ge h'.le) this
  · intro h i j he
    by_contra! hn
    have hne : j≠i := by rintro rfl; omega
    have h' := h (i := i.rev) (j := j.rev) (Fin.rev_lt_rev.mpr (lt_of_le_of_ne hn hne))
    simp at h'
    omega

def accepted (n : ℕ) := (layer n).filter fun w => status w≠gap

theorem word_accepted (n : ℕ) (f : Fin (n+1) → ℕ) :
    wordOf f∈accepted n ↔ packed f ∧ restriction f := by
  rw [accepted,Finset.mem_filter,layer_iff,packed_iff,restriction_iff]
  have hl : (wordOf f).length=n+1 := by simp [wordOf]
  constructor
  · rintro ⟨⟨_,ha⟩,hs⟩
    exact ⟨(status_eq_full (word_ne _) ha).mpr hs,ha.1⟩
  · rintro ⟨hf,ho⟩
    have ha : admissible (wordOf f) := ⟨ho,fun j hj => hf j (by omega)⟩
    exact ⟨⟨hl,ha⟩,(status_eq_full (word_ne _) ha).mp hf⟩

theorem all_words {N : ℕ} (w : List ℕ) (hw : w.length=N) :
    ∃ f : Fin N → ℕ, wordOf f=w := by
  subst N
  exact ⟨fun i => w.get i.rev,by simp [wordOf]⟩

def partitionEquiv (n : ℕ) : Partitions n ≃ ↥(accepted n) := by
  let φ (f : Partitions n) : ↥(accepted n) := ⟨wordOf f.1,(word_accepted _ _).mpr f.2⟩
  apply Equiv.ofBijective φ
  constructor
  · intro f g h
    apply Subtype.ext
    have he := List.ofFn_injective (congrArg Subtype.val h : wordOf f.1=wordOf g.1)
    funext i
    simpa using congrFun he i.rev
  · intro w
    have hl := ((layer_iff _ _).mp (Finset.mem_filter.mp w.2).1).1
    obtain ⟨f,hf⟩ := all_words _ hl
    have h := (word_accepted n f).mp (hf ▸ w.2)
    exact ⟨⟨f,h⟩,Subtype.ext hf⟩

theorem count_partitions (n : ℕ) : Nat.card (Partitions n)=sequence n := by
  rw [Nat.card_congr (partitionEquiv n),Nat.card_eq_fintype_card,Fintype.card_coe,
    ← complete_count,weighted,accepted,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro w _
  cases status w <;> simp [weight]

end
end Conjectures.OrderedPartition

/-! # Order-consecutive partitions as actual lists of blocks

We list the last block first. The full list and every nonempty tail must
have an interval as their union. Deleting the last block therefore leaves
an arbitrary smaller interval and an order-consecutive partition of it.
-/

namespace Conjectures.OrderedPartition
open Finset
noncomputable section

def interval (a n : ℕ) := Finset.Icc a (a+n)

def covered : List (Finset ℕ) → Finset ℕ
  | [] => ∅
  | b::w => b∪covered w

def proper : List (Finset ℕ) → Prop
  | [] => True
  | b::w => b.Nonempty ∧ Disjoint b (covered w) ∧
      (∃ a n : ℕ, covered (b::w)=interval a n) ∧ proper w

def Consecutive (a n : ℕ) := {w : List (Finset ℕ) // proper w ∧ covered w=interval a n}

theorem left_mem (a n : ℕ) : a∈interval a n := by simp [interval]
theorem right_mem (a n : ℕ) : a+n∈interval a n := by simp [interval]

theorem interval_unique {a b n m : ℕ} (h : interval a n=interval b m) : a=b ∧ n=m := by
  have h₁ := left_mem a n
  have h₂ := left_mem b m
  have h₃ := right_mem a n
  have h₄ := right_mem b m
  rw [h] at h₁ h₃
  rw [← h] at h₂ h₄
  simp only [interval,mem_Icc] at *
  omega

theorem nonempty_blocks {a n : ℕ} (w : Consecutive a n) : w.1≠[] := by
  intro h
  have hc := w.2.2
  rw [h] at hc
  have hm := left_mem a n
  rw [← hc] at hm
  exact (Finset.notMem_empty _ hm)

def solitary (a n : ℕ) : Consecutive a n :=
  ⟨[interval a n],by
    have h : (interval a n).Nonempty := ⟨a,left_mem _ _⟩
    simp [proper,covered,h]
    ⟩

abbrev Smaller (a n : ℕ) :=
  (m : Fin n) × (o : Fin (n-m.val+1)) × Consecutive (a+o.val) m.val

def grow {a n : ℕ} (d : Smaller a n) : Consecutive a n := by
  obtain ⟨m,o,w⟩ := d
  let b := interval a n \ interval (a+o.val) m.val
  have hs : interval (a+o.val) m.val ⊆ interval a n := by
    intro x hx
    simp only [interval,mem_Icc] at *
    omega
  have hb : b.Nonempty := by
    by_cases h : o.val=0
    · refine ⟨a+n,Finset.mem_sdiff.mpr ⟨right_mem _ _,?_⟩⟩
      simp only [interval,mem_Icc]
      omega
    · refine ⟨a,Finset.mem_sdiff.mpr ⟨left_mem _ _,?_⟩⟩
      simp only [interval,mem_Icc]
      omega
  have hc : covered (b::w.1)=interval a n := by
    rw [covered,w.2.2]
    exact Finset.sdiff_union_of_subset hs
  exact ⟨b::w.1,⟨hb,by rw [w.2.2]; exact disjoint_sdiff_self_left,
    ⟨a,n,hc⟩,w.2.1⟩,hc⟩

def wrap (a n : ℕ) : Unit ⊕ Smaller a n → Consecutive a n :=
  Sum.elim (fun _ => solitary a n) grow

theorem wrap_injective (a n : ℕ) : Function.Injective (wrap a n) := by
  intro p q h
  cases p with
  | inl p =>
    cases q with
    | inl q => rfl
    | inr q =>
      obtain ⟨m,o,w⟩ := q
      have ht := congrArg (fun v : Consecutive a n => v.1.tail) h
      exact False.elim (nonempty_blocks w ht.symm)
  | inr p =>
    obtain ⟨m,o,w⟩ := p
    cases q with
    | inl q =>
      have ht := congrArg (fun v : Consecutive a n => v.1.tail) h
      exact False.elim (nonempty_blocks w ht)
    | inr q =>
      obtain ⟨m',o',w'⟩ := q
      have ht : w.1=w'.1 := congrArg (fun v : Consecutive a n => v.1.tail) h
      have hi := interval_unique (w.2.2.symm.trans ((congrArg covered ht).trans w'.2.2))
      have hm : m=m' := Fin.ext hi.2
      subst m'
      have ho : o=o' := Fin.ext (by omega)
      subst o'
      obtain rfl := Subtype.ext ht
      rfl

theorem wrap_surjective (a n : ℕ) : Function.Surjective (wrap a n) := by
  rintro ⟨w,hp,hc⟩
  cases w with
  | nil =>
    have hm := left_mem a n
    rw [← hc] at hm
    exact False.elim (Finset.notMem_empty _ hm)
  | cons b bs =>
    obtain ⟨hb,hdis,_,hrest⟩ := hp
    cases bs with
    | nil =>
      refine ⟨.inl (),Subtype.ext ?_⟩
      change [interval a n]=[b]
      simp only [List.cons.injEq,and_true]
      simpa [covered] using hc.symm
    | cons b' tail =>
      obtain ⟨s,m,hs⟩ := hrest.2.2.1
      have hsub : interval s m⊆interval a n := by
        rw [← hs,← hc]
        exact Finset.subset_union_right
      have h₁ := hsub (left_mem s m)
      have h₂ := hsub (right_mem s m)
      simp only [interval,mem_Icc] at h₁ h₂
      have hlt : m<n := by
        by_contra! hn
        have hsa : s=a := by omega
        have hmn : m=n := by omega
        obtain ⟨x,hx⟩ := hb
        have hx' : x∈interval a n := by rw [← hc]; exact Finset.mem_union_left _ hx
        rw [← hsa,← hmn,← hs] at hx'
        exact Finset.disjoint_left.mp hdis hx hx'
      let i : Fin n := ⟨m,hlt⟩
      let o : Fin (n-i.val+1) := ⟨s-a,by dsimp [i]; omega⟩
      have hoff : a+o.val=s := by dsimp [o]; omega
      let w' : Consecutive (a+o.val) i.val := ⟨b'::tail,hrest,by simpa [hoff,i] using hs⟩
      refine ⟨.inr ⟨i,o,w'⟩,Subtype.ext ?_⟩
      change (interval a n \ interval (a+o.val) i.val)::b'::tail=b::b'::tail
      congr 1
      rw [hoff,← hc,← hs]
      change (b∪covered (b'::tail)) \ covered (b'::tail)=b
      ext x
      simp only [mem_sdiff,mem_union]
      have hd : x∈b → x∉covered (b'::tail) := fun h₁ h₂ => Finset.disjoint_left.mp hdis h₁ h₂
      tauto

def wrapEquiv (a n : ℕ) : Unit ⊕ Smaller a n ≃ Consecutive a n :=
  Equiv.ofBijective _ ⟨wrap_injective a n,wrap_surjective a n⟩

instance consecutiveFinite (a n : ℕ) : Finite (Consecutive a n) := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    let (m : Fin n) (o : Fin (n-m.val+1)) : Fintype (Consecutive (a+o.val) m.val) :=
      @Fintype.ofFinite _ (ih m.val m.isLt _)
    exact Finite.of_equiv _ (wrapEquiv a n)

end
end Conjectures.OrderedPartition

/-! # Equality with the original order-consecutive partition count

The next-to-last union has m+1 elements and may start in n−m+1 places.
The resulting sum over all preceding intervals has the same second-order
recurrence as Wiseman's restricted ordered partitions.
-/

namespace Conjectures.OrderedPartition
open Finset
noncomputable section

def smallerSum (v : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, (n-i+1)*v i

theorem smallerSum_succ (v : ℕ → ℕ) (n : ℕ) :
    smallerSum v (n+1)=smallerSum v n+(∑ i ∈ range n, v i)+2*v n := by
  simp only [smallerSum]
  rw [sum_range_succ,← sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have e := mem_range.mp hi
    rw [show n+1-i+1=n-i+1+1 by omega,add_mul,one_mul]
  · simp

theorem balance (n : ℕ) : sequence (n+2)+2*sequence n=4*sequence (n+1) := by
  rw [← complete_count,← complete_count,← complete_count]
  simp only [weighted_eq,counts,one_mul,zero_mul,add_zero]
  omega

theorem interval_sum (n : ℕ) : 1+smallerSum sequence n=sequence n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h₀ h₁ =>
    have s₁ := smallerSum_succ sequence n
    have s₂ := smallerSum_succ sequence (n+1)
    rw [Finset.sum_range_succ] at s₂
    have hb := balance n
    change smallerSum sequence (n+2)=_ at s₂
    omega

theorem count_consecutive (a n : ℕ) : Nat.card (Consecutive a n)=sequence n := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    let (m : Fin n) (o : Fin (n-m.val+1)) : Fintype (Consecutive (a+o.val) m.val) := Fintype.ofFinite _
    rw [← Nat.card_congr (wrapEquiv a n),Nat.card_sum,Nat.card_unique]
    change 1+Nat.card ((m : Fin n) × (o : Fin (n-m.val+1)) × Consecutive (a+o.val) m.val)=_
    rw [Nat.card_sigma]
    have h : ∀ m : Fin n, Nat.card ((o : Fin (n-m.val+1)) × Consecutive (a+o.val) m.val)=
        (n-m.val+1)*sequence m.val := by
      intro m
      rw [Nat.card_sigma]
      simp_rw [ih _ m.isLt]
      simp
    simp_rw [h]
    rw [Fin.sum_univ_eq_sum_range (fun i => (n-i+1)*sequence i)]
    exact interval_sum n

theorem wiseman (n : ℕ) : Nat.card (Partitions n)=Nat.card (Consecutive 0 n) :=
  (count_partitions n).trans (count_consecutive 0 n).symm

end
end Conjectures.OrderedPartition

open Conjectures.OrderedPartition in
theorem OMA.solution : type_of% @OMA.S_oeis_a007052.main := by
  intro n
  have cv (w : List (Finset ℕ)) : OMA.S_oeis_a007052.covered w=covered w := by
    induction w with
    | nil => rfl
    | cons b w ih => simp only [OMA.S_oeis_a007052.covered,covered,ih]
  have hp (w : List (Finset ℕ)) : OMA.S_oeis_a007052.proper w ↔ proper w := by
    induction w with
    | nil => rfl
    | cons b w ih => simp only [OMA.S_oeis_a007052.proper,proper,cv,interval,ih]
  have e : OMA.S_oeis_a007052.consecutive n ≃ Consecutive 0 n := Equiv.subtypeEquivProp (funext fun w => propext (by
    change (OMA.S_oeis_a007052.proper w ∧ OMA.S_oeis_a007052.covered w=Finset.Icc 0 n) ↔ _
    simp only [hp,cv,interval,Nat.zero_add]))
  have hseq (k : ℕ) : Conjectures.OrderedPartition.sequence k=OMA.S_oeis_a007052.sequence k := by
    induction k using Nat.twoStepInduction with
    | zero => rfl
    | one => rfl
    | more k h₀ h₁ => simp only [Conjectures.OrderedPartition.sequence,OMA.S_oeis_a007052.sequence,h₀,h₁]
  exact ⟨(wiseman n).trans (Nat.card_congr e).symm,(count_partitions n).trans (hseq n)⟩
