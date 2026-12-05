import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H2_R1
import Mathlib.Data.List.Nodup
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.Multiset.Filter
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Combinatorics.SimpleGraph.Matching

namespace M2AlspachSmall

open SimpleGraph

def host (n : ℕ) : SimpleGraph (Fin n) where
  Adj a b := a≠b ∧ (n%2=1 ∨ a.val/2≠b.val/2)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.imp id Ne.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n : ℕ) : DecidableRel (host n).Adj :=
  fun a b => inferInstanceAs (Decidable (a≠b ∧ (n%2=1 ∨ a.val/2≠b.val/2)))

def edgeEnds {n : ℕ} (e : Sym2 (Fin n)) : ℕ × ℕ :=
  Sym2.lift ⟨fun a b => (min a.val b.val,max a.val b.val),
    fun a b => Prod.ext (min_comm _ _) (max_comm _ _)⟩ e

def symLE {n : ℕ} (a b : Sym2 (Fin n)) : Prop :=
  (edgeEnds a).1<(edgeEnds b).1 ∨
    ((edgeEnds a).1=(edgeEnds b).1 ∧ (edgeEnds a).2≤(edgeEnds b).2)

instance symLEDecidable (n : ℕ) : DecidableRel (@symLE n) :=
  fun a b => inferInstanceAs (Decidable ((edgeEnds a).1<(edgeEnds b).1 ∨
    ((edgeEnds a).1=(edgeEnds b).1 ∧ (edgeEnds a).2≤(edgeEnds b).2)))

structure CertCycle {V : Type*} (G : SimpleGraph V) where
  base : V
  walk : G.Walk base base
  isCycle : walk.IsCycle

def CertCycle.edges {V : Type*} {G : SimpleGraph V} (c : CertCycle G) : List (Sym2 V) :=
  c.walk.edges

def CertCycle.length {V : Type*} {G : SimpleGraph V} (c : CertCycle G) : ℕ :=
  c.walk.length

section Parser

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def readWalk (a b : V) (l : List V) : Option (G.Walk a b) :=
  match l with
  | [] => if h : G.Adj a b then some (Walk.cons h Walk.nil) else none
  | x::xs => if h : G.Adj a x then (readWalk x b xs).map (Walk.cons h) else none

def readCycle (l : List V) : Option (CertCycle G) :=
  match l with
  | [] => none
  | a::xs =>
    match readWalk G a a xs with
    | none => none
    | some w =>
      if h : w.edges.Nodup ∧ 0<w.length ∧ w.support.tail.Nodup then
        some ⟨a,w,(Walk.isCycle_def w).mpr
          ⟨(Walk.isTrail_def w).mpr h.1,
            (by intro hn; have hh:=h.2.1; simpa [hn] using hh),h.2.2⟩⟩
      else none

def readFamily (data : List (List V)) : Option (List (CertCycle G)) :=
  data.mapM (readCycle G)

def hit (e : Sym2 V) (c : CertCycle G) : Bool := decide (e∈c.edges)

lemma card_filter (C : List (CertCycle G)) (e : Sym2 V)
    [d : DecidablePred (fun c : CertCycle G => e∈c.edges)] :
    (((C : List (CertCycle G)) : Multiset (CertCycle G)).filter (fun c => e∈c.edges)).card =
      C.countP (hit G e) := by
  have hf : (fun c : CertCycle G => @decide (e∈c.edges) (d c))=hit G e := by
    funext c
    by_cases hm : e∈c.edges <;> simp [hit,hm]
  change (C.filter (fun c : CertCycle G => @decide (e∈c.edges) (d c))).length =
    C.countP (hit G e)
  rw [hf]
  all_goals
    induction C with
    | nil => rfl
    | cons c C ih =>
      cases hh : hit G e c <;> simp [hh,ih]

lemma count_edges (C : List (CertCycle G)) (e : Sym2 V) :
    (C.flatMap CertCycle.edges).count e =
      C.countP (hit G e) := by
  induction C with
  | nil => simp
  | cons c C ih =>
    have hn : c.walk.edges.Nodup := (Walk.isTrail_def _).mp c.isCycle.isCircuit.isTrail
    have hbound : c.walk.edges.count e ≤ 1 :=
      (List.nodup_iff_count_le_one.mp hn) e
    by_cases hm : e∈c.walk.edges
    · have hp : 0<c.walk.edges.count e := List.count_pos_iff.mpr hm
      have hc : c.walk.edges.count e=1 := by omega
      simpa [List.flatMap_cons,List.count_append,CertCycle.edges,hit,hc,hm,Nat.add_comm] using congrArg Nat.succ ih
    · have hc : c.walk.edges.count e=0 := List.count_eq_zero.mpr hm
      simpa [List.flatMap_cons,List.count_append,CertCycle.edges,hit,hc,hm] using ih

end Parser

def mergeFuel {α : Type*} (cmp : α → α → Bool) : ℕ → List α → List α → List α
  | 0,as,bs => as++bs
  | fuel+1,[],bs => bs
  | fuel+1,as,[] => as
  | fuel+1,a::as,b::bs =>
    if cmp a b then a::mergeFuel cmp fuel as (b::bs)
    else b::mergeFuel cmp fuel (a::as) bs

lemma mergeFuel_perm {α : Type*} (cmp : α → α → Bool) (fuel : ℕ) (as bs : List α) :
    (mergeFuel cmp fuel as bs).Perm (as++bs) := by
  induction fuel generalizing as bs with
  | zero => exact List.Perm.refl _
  | succ fuel ih =>
    cases as with
    | nil => exact List.Perm.refl _
    | cons a as =>
      cases bs with
      | nil => simpa [mergeFuel] using (List.Perm.refl (a::as))
      | cons b bs =>
        cases hc : cmp a b
        · have hp := ((ih (a::as) bs).cons b).trans List.perm_middle.symm
          simpa [mergeFuel,hc] using hp
        · simpa [mergeFuel,hc] using (ih as (b::bs)).cons a

def sortFuel {α : Type*} (cmp : α → α → Bool) : ℕ → List α → List α
  | 0,l => l
  | fuel+1,[] => []
  | fuel+1,[a] => [a]
  | fuel+1,a::b::bs =>
    let l := a::b::bs
    let m := l.length/2
    mergeFuel cmp l.length (sortFuel cmp fuel (l.take m)) (sortFuel cmp fuel (l.drop m))

lemma sortFuel_perm {α : Type*} (cmp : α → α → Bool) (fuel : ℕ) (l : List α) :
    (sortFuel cmp fuel l).Perm l := by
  induction fuel generalizing l with
  | zero => exact List.Perm.refl _
  | succ fuel ih =>
    cases l with
    | nil => exact List.Perm.refl _
    | cons a as =>
      cases as with
      | nil => exact List.Perm.refl _
      | cons b bs =>
        let l := a::b::bs
        let m := l.length/2
        change (mergeFuel cmp l.length
          (sortFuel cmp fuel (l.take m)) (sortFuel cmp fuel (l.drop m))).Perm l
        have ht : (l.take m++l.drop m).Perm l := by
          simpa only [List.take_append_drop] using (List.Perm.refl l)
        exact (mergeFuel_perm cmp l.length _ _).trans
          (((ih (l.take m)).append (ih (l.drop m))).trans ht)

def checkedSort {α : Type*} (l : List α) (cmp : α → α → Bool) : List α :=
  sortFuel cmp 32 l

lemma checkedSort_perm {α : Type*} (l : List α) (cmp : α → α → Bool) :
    (checkedSort l cmp).Perm l := sortFuel_perm cmp 32 l

def EdgePair (n : ℕ) : Type :=
  {p : Fin n × Fin n // p.1<p.2 ∧ (n%2=1 ∨ p.1.val/2≠p.2.val/2)}

def edgePairEmbedding (n : ℕ) : EdgePair n ↪ Sym2 (Fin n) where
  toFun p := s(p.val.1,p.val.2)
  inj' := by
    intro x y h
    change s(x.val.1,x.val.2)=s(y.val.1,y.val.2) at h
    have hp := congrArg edgeEnds h
    change (min x.val.1.val x.val.2.val,max x.val.1.val x.val.2.val)=
      (min y.val.1.val y.val.2.val,max y.val.1.val y.val.2.val) at hp
    have hx : x.val.1.val≤x.val.2.val := x.property.1.le
    have hy : y.val.1.val≤y.val.2.val := y.property.1.le
    simp only [min_eq_left hx,max_eq_right hx,min_eq_left hy,max_eq_right hy,Prod.mk.injEq] at hp
    apply Subtype.ext
    exact Prod.ext (Fin.ext hp.1) (Fin.ext hp.2)

def edgePairs (n : ℕ) : List (Fin n × Fin n) :=
  ((List.finRange n).product (List.finRange n)).filter
    (fun p => decide (p.1<p.2 ∧ (n%2=1 ∨ p.1.val/2≠p.2.val/2)))

def rawEdges (n : ℕ) : List (Sym2 (Fin n)) :=
  (edgePairs n).map (fun p => s(p.1,p.2))

lemma rawEdges_nodup (n : ℕ) : (rawEdges n).Nodup := by
  unfold rawEdges
  apply List.Nodup.map_on
  · intro p hp q hq he
    have hpa : p.1<p.2 ∧ (n%2=1 ∨ p.1.val/2≠p.2.val/2) :=
      of_decide_eq_true (List.mem_filter.mp hp).2
    have hqa : q.1<q.2 ∧ (n%2=1 ∨ q.1.val/2≠q.2.val/2) :=
      of_decide_eq_true (List.mem_filter.mp hq).2
    have hh : (⟨p,hpa⟩ : EdgePair n)=(⟨q,hqa⟩ : EdgePair n) :=
      (edgePairEmbedding n).injective he
    exact congrArg (fun z : EdgePair n => z.val) hh
  · unfold edgePairs
    exact ((List.nodup_finRange n).product (List.nodup_finRange n)).filter _

lemma mem_rawEdges {n : ℕ} {e : Sym2 (Fin n)} :
    e∈rawEdges n ↔ e∈(host n).edgeFinset := by
  unfold rawEdges
  constructor
  · intro he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    unfold edgePairs at hp
    have hpa : p.1<p.2 ∧ (n%2=1 ∨ p.1.val/2≠p.2.val/2) :=
      of_decide_eq_true (List.mem_filter.mp hp).2
    exact (host n).mem_edgeFinset.mpr ⟨ne_of_lt hpa.1,hpa.2⟩
  · intro he
    induction e using Sym2.ind with
    | h a b =>
      have hab := (host n).mem_edgeFinset.mp he
      rcases lt_or_gt_of_ne hab.1 with hl|hr
      · apply List.mem_map.mpr
        refine ⟨(a,b),?_,rfl⟩
        unfold edgePairs
        apply List.mem_filter.mpr
        exact ⟨List.mem_product.mpr ⟨List.mem_finRange a,List.mem_finRange b⟩,
          by simp [hl,hab.2]⟩
      · apply List.mem_map.mpr
        refine ⟨(b,a),?_,Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)⟩
        unfold edgePairs
        apply List.mem_filter.mpr
        have hs : n%2=1 ∨ b.val/2≠a.val/2 := hab.2.imp id Ne.symm
        exact ⟨List.mem_product.mpr ⟨List.mem_finRange b,List.mem_finRange a⟩,
          by simp [hr,hs]⟩

def sortedEdges {n : ℕ} (C : List (CertCycle (host n))) : List (Sym2 (Fin n)) :=
  checkedSort (C.flatMap CertCycle.edges) (fun a b => decide (symLE a b))

def edgeCheck {n : ℕ} (C : List (CertCycle (host n))) : Prop :=
  sortedEdges C = checkedSort (rawEdges n) (fun a b => decide (symLE a b))

instance {n : ℕ} (C : List (CertCycle (host n))) : Decidable (edgeCheck C) :=
  inferInstanceAs (Decidable (sortedEdges C = checkedSort (rawEdges n) (fun a b => decide (symLE a b))))

lemma edgeCheck_sound {n : ℕ} (C : List (CertCycle (host n))) (h : edgeCheck C) :
    ∀ e∈(host n).edgeFinset, C.countP (hit (host n) e)=1 := by
  have hms : ((C.flatMap CertCycle.edges : List (Sym2 (Fin n))) : Multiset (Sym2 (Fin n))) =
      ((rawEdges n : List (Sym2 (Fin n))) : Multiset (Sym2 (Fin n))) := by
    have h0 : ((C.flatMap CertCycle.edges : List (Sym2 (Fin n))) : Multiset (Sym2 (Fin n))) =
        ((sortedEdges C : List (Sym2 (Fin n))) : Multiset (Sym2 (Fin n))) :=
      Quot.sound (checkedSort_perm _ _).symm
    have h1 : ((sortedEdges C : List (Sym2 (Fin n))) : Multiset (Sym2 (Fin n))) =
        ((checkedSort (rawEdges n) (fun a b => decide (symLE a b)) : List (Sym2 (Fin n))) : Multiset (Sym2 (Fin n))) :=
      congrArg (fun l : List (Sym2 (Fin n)) => (l:Multiset (Sym2 (Fin n)))) h
    have h2 : ((checkedSort (rawEdges n) (fun a b => decide (symLE a b)) : List (Sym2 (Fin n))) : Multiset (Sym2 (Fin n))) =
        ((rawEdges n : List (Sym2 (Fin n))) : Multiset (Sym2 (Fin n))) :=
      Quot.sound (checkedSort_perm _ _)
    exact h0.trans (h1.trans h2)
  intro e he
  rw [←count_edges (host n) C e]
  have hh := congrArg (Multiset.count e) hms
  have hcounts : (C.flatMap CertCycle.edges).count e=(rawEdges n).count e := by
    simpa using hh
  have hl : (rawEdges n).count e≤1 := List.nodup_iff_count_le_one.mp (rawEdges_nodup n) e
  have hp : 0<(rawEdges n).count e := List.count_pos_iff.mpr (mem_rawEdges.mpr he)
  omega

def unpackCycleAux : ℕ → ℕ → List ℕ
  | 0,_ => []
  | fuel+1,code => if code<32 then [] else code%32::unpackCycleAux fuel (code/32)

def unpackCycle (code : ℕ) : List ℕ := unpackCycleAux 32 code

structure Entry where
  n : ℕ
  t3 : ℕ
  t4 : ℕ
  t5 : ℕ
  k : ℕ
  data : List (List ℕ)

def Entry.wanted (e : Entry) : List ℕ :=
  [e.n]++List.replicate e.t3 3++List.replicate e.t4 4++
    List.replicate e.t5 5++(if e.k=0 then [] else [e.k])

def Entry.typed (e : Entry) (hn : 0<e.n) : List (List (Fin e.n)) :=
  e.data.map (List.map (fun v => ⟨v%e.n,Nat.mod_lt v hn⟩))

def checkEntry (e : Entry) : Bool :=
  if hn : 0<e.n then
    match readFamily (host e.n) (e.typed hn) with
    | none => false
    | some C => decide (edgeCheck C ∧
        checkedSort (C.map CertCycle.length) (fun a b : ℕ => decide (a≤b)) =
          checkedSort e.wanted (fun a b : ℕ => decide (a≤b)))
  else false

lemma checkEntry_sound (e : Entry) (h : checkEntry e=true) :
    ∃ C : List (CertCycle (host e.n)), edgeCheck C ∧
      ((C.map CertCycle.length : List ℕ) : Multiset ℕ) =
        ((e.wanted : List ℕ) : Multiset ℕ) := by
  unfold checkEntry at h
  split_ifs at h with hn
  · cases hd : readFamily (host e.n) (e.typed hn) with
    | none => simp [hd] at h
    | some C =>
      have hh : edgeCheck C ∧
          checkedSort (C.map CertCycle.length) (fun a b : ℕ => decide (a≤b)) =
            checkedSort e.wanted (fun a b : ℕ => decide (a≤b)) :=
        of_decide_eq_true (by simpa only [hd] using h)
      have hp := (checkedSort_perm (C.map CertCycle.length) (fun a b : ℕ => decide (a≤b))).symm
      rw [hh.2] at hp
      have hperm := hp.trans (checkedSort_perm e.wanted (fun a b : ℕ => decide (a≤b)))
      exact ⟨C,hh.1,Quot.sound hperm⟩

end M2AlspachSmall

namespace M2AlspachSmall

def profile (n a b c k : ℕ) : Multiset ℕ :=
  {n}+Multiset.replicate a 3+Multiset.replicate b 4+
    Multiset.replicate c 5+(if k=0 then 0 else {k})

lemma natList_coe_append (a b : List ℕ) :
    ((a++b : List ℕ) : Multiset ℕ)=(a:Multiset ℕ)+(b:Multiset ℕ) := rfl

lemma natList_coe_cons (n : ℕ) (a : List ℕ) :
    ((n::a : List ℕ) : Multiset ℕ)=n::ₘ(a:Multiset ℕ) := rfl

lemma natList_coe_nil : (([] : List ℕ) : Multiset ℕ)=0 := rfl

lemma wanted_profile (e : Entry) :
    ((e.wanted : List ℕ) : Multiset ℕ)=profile e.n e.t3 e.t4 e.t5 e.k := by
  by_cases hk : e.k=0 <;>
    simp [Entry.wanted,profile,hk,natList_coe_append,natList_coe_cons,
      natList_coe_nil,Multiset.coe_replicate,add_assoc]

lemma profile_sum (n a b c k : ℕ) :
    (profile n a b c k).sum=n+3*a+4*b+5*c+k := by
  by_cases hk : k=0 <;> simp [profile,hk,Multiset.sum_replicate,smul_eq_mul] <;> omega

lemma normalize {n : ℕ} (a : Multiset ℕ) (hn : 15≤n)
    (ha : ∀ x∈a,3≤x ∧ x≤n) (hcount : a.count n=1) :
    a=Multiset.replicate (a.count 3) 3+Multiset.replicate (a.count 4) 4+
      Multiset.replicate (a.count 5) 5+a.filter (fun x => 6≤x ∧ x<n)+{n} := by
  apply Multiset.ext.mpr
  intro x
  have hn3 : n≠3 := by omega
  have hn4 : n≠4 := by omega
  have hn5 : n≠5 := by omega
  by_cases h3 : x=3
  · subst x
    simp [Multiset.count_filter,Multiset.count_replicate,hn3,Ne.symm hn3]
  by_cases h4 : x=4
  · subst x
    simp [Multiset.count_filter,Multiset.count_replicate,hn4,Ne.symm hn4]
  by_cases h5 : x=5
  · subst x
    simp [Multiset.count_filter,Multiset.count_replicate,hn5,Ne.symm hn5]
  by_cases hxn : x=n
  · subst x
    simp [Multiset.count_filter,Multiset.count_replicate,hcount,hn3,hn4,hn5,Ne.symm hn3,Ne.symm hn4,Ne.symm hn5]
  by_cases hh : 6≤x ∧ x<n
  · simp [Multiset.count_filter,Multiset.count_replicate,hh,h3,h4,h5,hxn,
      Ne.symm h3,Ne.symm h4,Ne.symm h5,Ne.symm hxn]
  · have hx : x∉a := by intro hx; have := ha x hx; omega
    have hc : a.count x=0 := Multiset.count_eq_zero.mpr hx
    simp [Multiset.count_filter,Multiset.count_replicate,hh,hc,h3,h4,h5,hxn,
      Ne.symm h3,Ne.symm h4,Ne.symm h5,Ne.symm hxn]

lemma shape {n : ℕ} (a : Multiset ℕ) (hn : 15≤n)
    (ha : ∀ x∈a,3≤x ∧ x≤n) (hcount : a.count n=1)
    (hheavy : (a.filter (fun x => 6≤x ∧ x<n)).card≤1)
    (hnear : ∀ x, n≤x+4 → x<n → a.count x=0) :
    ∃ k : ℕ, (k=0 ∨ (6≤k ∧ k+5≤n)) ∧
      a=profile n (a.count 3) (a.count 4) (a.count 5) k := by
  let heavy := a.filter (fun x => 6≤x ∧ x<n)
  have hnormal := normalize a hn ha hcount
  change a=Multiset.replicate (a.count 3) 3+Multiset.replicate (a.count 4) 4+
    Multiset.replicate (a.count 5) 5+heavy+{n} at hnormal
  by_cases hz : heavy.card=0
  · have he : heavy=0 := Multiset.card_eq_zero.mp hz
    refine ⟨0,Or.inl rfl,?_⟩
    calc a=_ := hnormal
         _=profile n (a.count 3) (a.count 4) (a.count 5) 0 := by
           simp only [profile,he,if_pos rfl,add_zero]
           ac_rfl
  · have hc : heavy.card=1 := by change heavy.card≤1 at hheavy; omega
    obtain ⟨k,hk⟩ := Multiset.card_eq_one.mp hc
    have hm : k∈a ∧ (6≤k ∧ k<n) :=
      Multiset.mem_filter.mp (show k∈heavy by rw [hk]; simp)
    have hp : 0<a.count k := Multiset.count_pos.mpr hm.1
    have hu : k+5≤n := by
      by_contra! hu
      have hzero := hnear k (by omega) hm.2.2
      omega
    have hknz : k≠0 := by omega
    refine ⟨k,Or.inr ⟨hm.2.1,hu⟩,?_⟩
    calc a=_ := hnormal
         _=profile n (a.count 3) (a.count 4) (a.count 5) k := by
           simp only [profile,hk,if_neg hknz]
           ac_rfl

def orders : List ℕ := [15,16,17,18,19,20]

def budget (n : ℕ) : ℕ := if n%2=1 then n.choose 2 else n.choose 2-n/2

def ValidKey (n a b c k : ℕ) : Prop :=
  n∈orders ∧ 3*a+10≤n ∧ 2*b+6≤n ∧ 3≤c ∧
    (n=24 → 2≤b) ∧ (k=0 ∨ (6≤k ∧ k+5≤n)) ∧
    n+3*a+4*b+5*c+k=budget n

instance (n a b c k : ℕ) : Decidable (ValidKey n a b c k) :=
  inferInstanceAs (Decidable (n∈orders ∧ 3*a+10≤n ∧ 2*b+6≤n ∧ 3≤c ∧
    (n=24 → 2≤b) ∧ (k=0 ∨ (6≤k ∧ k+5≤n)) ∧ n+3*a+4*b+5*c+k=budget n))

def countFive (n a b k : ℕ) : ℕ := (budget n-n-3*a-4*b-k)/5

lemma validKey_bounds {n a b c k : ℕ} (h : ValidKey n a b c k) :
    n<27 ∧ a<6 ∧ b<11 ∧ k<22 ∧ c=countFive n a b k := by
  rcases h with ⟨hn,ha,hb,hc,h24,hk,hsum⟩
  have hnb : n≤26 := by
    simp [orders] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have hsub : budget n-n-3*a-4*b-k=5*c := by omega
  refine ⟨by omega,by omega,by omega,by rcases hk with hk|hk <;> omega,?_⟩
  simp [countFive,hsub]

end M2AlspachSmall

namespace M2AlspachSmall

open SimpleGraph

def matching (n : ℕ) : (completeGraph (Fin n)).Subgraph where
  verts := Set.univ
  Adj a b := a≠b ∧ a.val/2=b.val/2
  adj_sub h := h.1
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩

lemma host_odd {n : ℕ} (hn : Odd n) : host n=completeGraph (Fin n) := by
  ext a b
  simp [host,Nat.odd_iff.mp hn]

lemma host_even {n : ℕ} (hn : Even n) :
    host n=completeGraph (Fin n) \ (matching n).spanningCoe := by
  have hn0 : n%2=0 := Nat.even_iff.mp hn
  ext a b
  change (a≠b ∧ (n%2=1 ∨ a.val/2≠b.val/2)) ↔
    (a≠b ∧ ¬(a≠b ∧ a.val/2=b.val/2))
  constructor
  · intro h
    exact ⟨h.1,fun hh => (h.2.resolve_left (by omega)) hh.2⟩
  · intro h
    exact ⟨h.1,Or.inr (fun hh => h.2 ⟨h.1,hh⟩)⟩

lemma matching_perfect {n : ℕ} (hn : Even n) : (matching n).IsPerfectMatching := by
  have hn0 : n%2=0 := Nat.even_iff.mp hn
  apply Subgraph.isPerfectMatching_iff.mpr
  intro v
  let w : Fin n := ⟨if v.val%2=0 then v.val+1 else v.val-1,by
    split_ifs <;> omega⟩
  refine ⟨w,?_,?_⟩
  · change v≠w ∧ v.val/2=w.val/2
    constructor
    · intro h
      have hv := congrArg Fin.val h
      dsimp [w] at hv
      split_ifs at hv <;> omega
    · change v.val/2=(if v.val%2=0 then v.val+1 else v.val-1)/2
      split_ifs <;> omega
  · intro y hy
    change v≠y ∧ v.val/2=y.val/2 at hy
    have hne : v.val≠y.val := fun h => hy.1 (Fin.ext h)
    apply Fin.ext
    change y.val=(if v.val%2=0 then v.val+1 else v.val-1)
    split_ifs <;> omega

end M2AlspachSmall
namespace M2AlspachSmall

def SameKey (e : Entry) (n a b c k : ℕ) : Prop :=
  e.n=n ∧ e.t3=a ∧ e.t4=b ∧ e.t5=c ∧ e.k=k

def Entry.key (e : Entry) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (e.n,e.t3,e.t4,e.t5,e.k)

def admissibleKeys : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  orders.flatMap (fun n =>
    (List.range 6).flatMap (fun a =>
      (List.range 11).flatMap (fun b =>
        (List.range 22).filterMap (fun k =>
          let c := countFive n a b k
          if ValidKey n a b c k then some (n,a,b,c,k) else none))))

def coverCheck (catalog : List Entry) : Bool :=
  decide (catalog.map Entry.key=admissibleKeys)

lemma validKey_mem {n a b c k : ℕ} (hvalid : ValidKey n a b c k) :
    (n,a,b,c,k)∈admissibleKeys := by
  obtain ⟨hn,ha,hb,hk,hc⟩ := validKey_bounds hvalid
  unfold admissibleKeys
  apply List.mem_flatMap.mpr
  refine ⟨n,hvalid.1,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨a,List.mem_range.mpr ha,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨b,List.mem_range.mpr hb,?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨k,List.mem_range.mpr hk,?_⟩
  simp only [←hc,if_pos hvalid]

lemma lookup {catalog : List Entry} (hcover : coverCheck catalog=true)
    {n a b c k : ℕ} (hvalid : ValidKey n a b c k) :
    ∃ e∈catalog, SameKey e n a b c k := by
  unfold coverCheck at hcover
  have heq : catalog.map Entry.key=admissibleKeys := of_decide_eq_true hcover
  have hm := validKey_mem hvalid
  rw [←heq] at hm
  obtain ⟨e,hem,hkey⟩ := List.mem_map.mp hm
  refine ⟨e,hem,?_⟩
  simpa only [SameKey,Entry.key,Prod.mk.injEq] using hkey

lemma catalog_sound {catalog : List Entry}
    (hverified : catalog.all checkEntry=true) (hcover : coverCheck catalog=true)
    {n a b c k : ℕ} (hvalid : ValidKey n a b c k) :
    ∃ C : List (CertCycle (host n)), edgeCheck C ∧
      ((C.map CertCycle.length : List ℕ) : Multiset ℕ)=profile n a b c k := by
  obtain ⟨e,hem,hkey⟩ := lookup hcover hvalid
  have heCheck : checkEntry e=true := List.all_eq_true.mp hverified e hem
  obtain ⟨C,hEdge,hLen⟩ := checkEntry_sound e heCheck
  rcases e with ⟨en,ea,eb,ec,ek,data⟩
  dsimp [SameKey] at hkey
  rcases hkey with ⟨hen,hea,heb,hec,hek⟩
  subst en
  subst ea
  subst eb
  subst ec
  subst ek
  exact ⟨C,hEdge,hLen.trans (wanted_profile _)⟩

end M2AlspachSmall

namespace M2AlspachSmall

open SimpleGraph
open scoped Classical

def Decomp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Multiset (SimpleGraph.Cycle G)) : Prop :=
  ∀ e∈G.edgeFinset, (C.filter (fun c => e∈c.edges)).card=1

def lengths {V : Type*} {G : SimpleGraph V}
    (C : Multiset (SimpleGraph.Cycle G)) : Multiset ℕ :=
  C.map SimpleGraph.Cycle.length

def unwrap {V : Type*} {G : SimpleGraph V} (c : CertCycle G) : SimpleGraph.Cycle G :=
  ⟨c.base,c.walk,c.isCycle⟩

lemma family_decomposition {n : ℕ} (C : List (CertCycle (host n))) (h : edgeCheck C) :
    Decomp (host n) (((C : List (CertCycle (host n))) : Multiset (CertCycle (host n))).map unwrap) := by
  intro e he
  rw [Multiset.filter_map,Multiset.card_map]
  change ((((C : List (CertCycle (host n))) : Multiset (CertCycle (host n))).filter
    (fun c => e∈c.edges))).card=1
  rw [card_filter]
  exact edgeCheck_sound C h e he

lemma family_lengths {n : ℕ} (C : List (CertCycle (host n))) :
    lengths (((C : List (CertCycle (host n))) : Multiset (CertCycle (host n))).map unwrap) =
      ((C.map CertCycle.length : List ℕ) : Multiset ℕ) := by
  induction C with
  | nil => rfl
  | cons c C ih =>
    change c.walk.length::ₘ lengths ((C:Multiset (CertCycle (host n))).map unwrap) =
      c.walk.length::ₘ((C.map CertCycle.length:List ℕ):Multiset ℕ)
    exact congrArg (fun m : Multiset ℕ => c.walk.length::ₘm) ih

def GraphTransport : Prop :=
  ∀ {n : ℕ} {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj],
    (G ≃g H) → ∀ C : Multiset (SimpleGraph.Cycle G), Decomp G C →
      ∃ D : Multiset (SimpleGraph.Cycle H), Decomp H D ∧ lengths D=lengths C

def MatchingIso : Prop :=
  ∀ {n : ℕ}, Even n → ∀ I : (completeGraph (Fin n)).Subgraph, I.IsPerfectMatching →
    Nonempty ((host n) ≃g (completeGraph (Fin n) \ I.spanningCoe))

def isoEq {V : Type*} {G H : SimpleGraph V} (h : G=H) : G ≃g H := by
  subst H
  exact SimpleGraph.Iso.refl

def Realizes (n : ℕ) (a : Multiset ℕ) : Prop :=
  (Odd n → ∃ C : Multiset (SimpleGraph.Cycle (completeGraph (Fin n))),
    Decomp (completeGraph (Fin n)) C ∧ lengths C=a) ∧
  (Even n → ∀ I : (completeGraph (Fin n)).Subgraph, I.IsPerfectMatching →
    ∃ C : Multiset (SimpleGraph.Cycle (completeGraph (Fin n) \ I.spanningCoe)),
      Decomp (completeGraph (Fin n) \ I.spanningCoe) C ∧ lengths C=a)

lemma realizes_profile {catalog : List Entry}
    (hverified : catalog.all checkEntry=true) (hcover : coverCheck catalog=true)
    (htransport : GraphTransport) (hmatching : MatchingIso)
    {n a b c k : ℕ} (hvalid : ValidKey n a b c k) :
    Realizes n (profile n a b c k) := by
  obtain ⟨C,hEdge,hLen⟩ := catalog_sound hverified hcover hvalid
  let D := (((C : List (CertCycle (host n))) : Multiset (CertCycle (host n))).map unwrap)
  have hd : Decomp (host n) D := family_decomposition C hEdge
  have hl : lengths D=profile n a b c k := (family_lengths C).trans hLen
  constructor
  · intro ho
    obtain ⟨E,hE,hEL⟩ := htransport (isoEq (host_odd ho)) D hd
    exact ⟨E,hE,hEL.trans hl⟩
  · intro he I hi
    obtain ⟨f⟩ := hmatching he I hi
    obtain ⟨E,hE,hEL⟩ := htransport f D hd
    exact ⟨E,hE,hEL.trans hl⟩

lemma exceptional_realizes {catalog : List Entry}
    (hverified : catalog.all checkEntry=true) (hcover : coverCheck catalog=true)
    (htransport : GraphTransport) (hmatching : MatchingIso)
    {n : ℕ} (a : Multiset ℕ) (hn : 15≤n)
    (ha : ∀ x∈a,3≤x ∧ x≤n) (hsum : a.sum=budget n) (hcount : a.count n=1)
    (hheavy : (a.filter (fun x => 6≤x ∧ x<n)).card≤1)
    (hb3 : 3*a.count 3+10≤n) (hb4 : 2*a.count 4+6≤n)
    (hnear : ∀ x, n≤x+4 → x<n → a.count x=0)
    (hnlist : n∈orders) (h5 : 3≤a.count 5) (h24 : n=24 → 2≤a.count 4) :
    Realizes n a := by
  obtain ⟨k,hk,hshape⟩ := shape a hn ha hcount hheavy hnear
  have hs : n+3*a.count 3+4*a.count 4+5*a.count 5+k=budget n := by
    rw [←profile_sum,←hshape]
    exact hsum
  have hvalid : ValidKey n (a.count 3) (a.count 4) (a.count 5) k :=
    ⟨hnlist,hb3,hb4,h5,h24,hk,hs⟩
  have hh := realizes_profile hverified hcover htransport hmatching hvalid
  rw [←hshape] at hh
  exact hh

end M2AlspachSmall
namespace M2AlspachSmall
def catalog0 : List Entry := [
⟨15,0,0,18,0,([54801072858441502001184,43226176,42283104,39888000,41223328,45387072,47298944,47259745,46209153,42142945,48468321,45260930,44249314,48411938,45363363,46437700,48442788,47528230,47462759].map unpackCycle)⟩
]
def catalog1 : List Entry := [
⟨15,0,0,16,10,([54801072858441502001184,1521863086181378,44139776,44305697,48510277,44183810,47358145,46344417,45330593,46599330,46437600,47295648,43224256,45397120,47429926,41040066,48599330,47552642].map unpackCycle)⟩
]
def catalog2 : List Entry := [
⟨15,0,1,16,6,([54801072858441502001184,1478959428,1221677,44218658,48367777,46479717,46603427,43393184,46348385,46368064,45328577,42015873,44473635,41006144,45354178,39988320,45298816,47487232,43365636].map unpackCycle)⟩
]
def catalog3 : List Entry := [
⟨15,0,2,15,7,([54801072858441502001184,46614482182,1376430,1280137,43366627,48373091,45260100,45363424,48531809,38156352,47462596,43028736,42116290,42272929,46445664,47263936,47362369,46246081,40282275].map unpackCycle)⟩
]
def catalog4 : List Entry := [
⟨15,0,3,14,8,([54801072858441502001184,1377790497058,1245516,1288238,1120708,48503106,48566467,47522150,45556929,46601539,42085473,46275938,45384832,46435553,38843488,47460578,47420480,46310624,43422976].map unpackCycle)⟩
]
def catalog5 : List Entry := [
⟨15,0,4,13,9,([54801072858441502001184,42884447545417,1479915,1095948,1222786,1158156,46377218,44437731,44473408,41365665,47266113,45396162,47298720,43425955,38180961,45262017,43134209,42154112,43461824].map unpackCycle)⟩
]
def catalog6 : List Entry := [
⟨15,1,0,16,7,([54801072858441502001184,36954976490,42113,43424896,41201794,47328480,41357507,42084448,44080288,40185920,47528321,47458467,43168962,45199522,48443650,43455747,45365345,40152225,48601345].map unpackCycle)⟩
]
def catalog7 : List Entry := [
⟨15,1,1,15,8,([54801072858441502001184,1249842870594,1156456,46251,46607589,46369121,45234403,45299776,46250146,43458754,47395074,43395300,47424675,39954593,39060576,43034816,47487105,44315776,47517952].map unpackCycle)⟩
]
def catalog8 : List Entry := [
⟨15,1,2,14,9,([54801072858441502001184,39931629373453,1148104,1514636,33059,40999040,45229248,46207232,46348417,44248224,41268418,45199585,47493447,48603525,44508323,48507299,47450401,44119201,48305409].map unpackCycle)⟩
]
def catalog9 : List Entry := [
⟨15,1,3,15,0,([54801072858441502001184,1415305,1288581,1510440,46082,44305569,47453507,44477602,44250272,48566689,48477477,45553924,42023040,45363329,46207201,43462849,40966240,46376128,45321504,45199650].map unpackCycle)⟩
]
def catalog10 : List Entry := [
⟨15,1,3,13,10,([54801072858441502001184,1419483779894598,1093892,1124523,1127648,33998,47458529,44469505,45520993,43136161,44507296,42013792,46469312,43190400,48601474,43167970,45232419,46600419,48540901].map unpackCycle)⟩
]
def catalog11 : List Entry := [
⟨15,1,4,13,6,([54801072858441502001184,1114745864,1192137,1128618,1258787,1291596,34955,44281028,41363650,41040064,45556965,43360449,48346465,46604611,47318336,39231616,47263905,46437473,36967488,46401824].map unpackCycle)⟩
]
def catalog12 : List Entry := [
⟨16,0,0,18,6,([1791373951229701579280448,1147535784,47292802,46251073,43400418,48476514,44183714,49647841,45366599,45194497,42120416,45555840,45301029,47332513,43432065,48571523,39888992,43455683,43198624,48444736].map unpackCycle)⟩
]
def catalog13 : List Entry := [
⟨16,0,0,17,11,([1791373951229701579280448,44204904504364490,49683587,42089699,46246016,47649123,43136195,44543200,48477440,42436833,47496384,45353248,48502178,47520097,45556933,46500033,46348450,39102529,44216609].map unpackCycle)⟩
]
def catalog14 : List Entry := [
⟨16,0,1,17,7,([1791373951229701579280448,40167120271,1517673,49620129,44475589,44121377,43133122,43387040,48307520,45260865,46315713,40940736,46400640,45488224,47652096,45300964,46281955,47462755,49651843,48381187].map unpackCycle)⟩
]
def catalog15 : List Entry := [
⟨16,0,2,16,8,([1791373951229701579280448,1177205128428,1153194,1062028,49681764,49656101,45297923,45133920,49388898,40345761,49617185,43104450,40275072,43137184,44348578,37991489,48307520,42383584,44179681,47528193].map unpackCycle)⟩
]
def catalog16 : List Entry := [
⟨16,0,3,15,9,([1791373951229701579280448,44090064384367,1447337,1292644,1115560,45363426,46208353,46636387,45297792,48504226,49357985,40935584,43028736,44537025,48408803,47332544,48544864,44251267,47655203,44472612].map unpackCycle)⟩
]
def catalog17 : List Entry := [
⟨16,0,4,16,0,([1791373951229701579280448,1416677,1062179,1378758,1322049,45287584,49646850,46512354,45235393,47387938,43495616,49620163,49557793,42411136,48668896,48567556,48410851,46271808,46249121,47425665,44470497].map unpackCycle)⟩
]
def catalog18 : List Entry := [
⟨16,0,4,14,10,([1791373951229701579280448,1415424863832556,1212838,1414191,1520744,1088898,47352065,47453474,49526085,47496452,46315809,43396352,41002178,45332802,45551840,48443488,46284096,44154049,39955584,45295745].map unpackCycle)⟩
]
def catalog19 : List Entry := [
⟨16,0,5,14,6,([1791373951229701579280448,1585521706,1512653,1441892,1547659,1311077,1282465,46633313,49459457,40346785,38864000,44217604,48443684,46244194,48504163,49394914,41364675,43100384,47523008,48306496,47495490].map unpackCycle)⟩
]
def catalog20 : List Entry := [
⟨16,0,5,13,11,([1791373951229701579280448,38747893853625670,1159470,1224843,1479873,1390818,1312096,44337313,43169857,46638209,43202691,46414178,48670880,49614082,46371136,49455524,49656003,41167968,47426752,47398115].map unpackCycle)⟩
]
def catalog21 : List Entry := [
⟨16,1,0,17,8,([1791373951229701579280448,1311378769120,48492,46309732,45134080,49552741,42413250,46370146,47451520,40248481,38864000,48411874,48468256,49523140,44349536,40318083,49362241,47398177,44152098,49617187].map unpackCycle)⟩
]
def catalog22 : List Entry := [
⟨16,1,1,16,9,([1791373951229701579280448,47329808823398,1054084,47405,47523009,44250241,44217572,47462720,39921760,48436516,46349443,45552900,48305504,43104480,46501120,41008289,43490561,46640386,46378049,49557794].map unpackCycle)⟩
]
def catalog23 : List Entry := [
⟨16,1,2,17,0,([1791373951229701579280448,1345984,1182924,41381,43463877,48440740,47522944,47418657,39924832,49590630,46176576,42053792,45201632,49461571,42413217,38081601,45235521,44273922,45366498,49361121,45592839].map unpackCycle)⟩
]
def catalog24 : List Entry := [
⟨16,1,2,15,10,([1791373951229701579280448,1478993664818466,1160647,1223752,36294,42404033,46406721,41289889,49389986,49422689,47387937,49491333,44544294,45587587,46246112,48602533,39134304,43427968,45234496,48533920].map unpackCycle)⟩
]
def catalog25 : List Entry := [
⟨16,1,3,15,6,([1791373951229701579280448,1425087619,1480865,1453193,1416640,41381,41330816,47325411,41303169,44285024,47649152,43419808,42339520,48413955,45263139,46349605,49645953,43199746,42412225,43456577,45549889].map unpackCycle)⟩
]
def catalog26 : List Entry := [
⟨16,1,3,14,11,([1791373951229701579280448,45470794575577315,1094884,1115339,1224813,35306,45592801,49523873,46210369,48472419,45235296,43203841,44183843,46337152,47528196,48441636,43157696,47483136,48668832,48404898].map unpackCycle)⟩
]
def catalog27 : List Entry := [
⟨16,1,4,14,7,([1791373951229701579280448,34744873219,1292449,1520962,1544294,1087848,46304,49515873,45497607,49396066,45268292,47296738,44273955,47452545,38215745,42120320,44250401,48531840,43157696,44505248,46343493].map unpackCycle)⟩
]
def catalog28 : List Entry := [
⟨16,1,5,13,8,([1791373951229701579280448,1315342231621,1195047,1513824,1479049,1127745,1447368,40291,39070849,45551873,46513410,48534882,47455617,43485377,43133154,44338304,47429957,47647936,49617315,39301216,46349536].map unpackCycle)⟩
]
def catalog29 : List Entry := [
⟨16,2,0,18,0,([1791373951229701579280448,43017,36331,44252451,49625378,44213442,47517985,44285089,46445765,49679553,49550756,48409792,46348384,47646880,47462531,47418626,41364608,45486336,46410977,37990465,45161729].map unpackCycle)⟩
]
def catalog30 : List Entry := [
⟨16,2,0,16,10,([1791373951229701579280448,1518785371578594,46532,48166,45584611,45333764,49687813,43485441,45555808,45294721,47460483,48343168,41290944,47416704,44284064,47266113,39196737,46445730,44242210,48540070].map unpackCycle)⟩
]
def catalog31 : List Entry := [
⟨16,2,1,16,6,([1791373951229701579280448,1286781001,1326468,43431,36192,48508132,49527140,49656034,45162721,42339552,48341152,44512513,40313987,49615267,44219683,40338560,44242208,43321537,47352192,46347329,47493281].map unpackCycle)⟩
]
def catalog32 : List Entry := [
⟨16,2,1,15,11,([1791373951229701579280448,47393673845310852,1228046,46215,44225,47649120,48563328,48440451,43071713,42089537,49591457,47393059,49624323,43400389,46513379,45363395,42174656,44114080,46312672,46377122].map unpackCycle)⟩
]
def catalog33 : List Entry := [
⟨16,2,2,15,7,([1791373951229701579280448,41107700992,1378724,1290401,37230,38342,40211521,49482081,42315971,44250369,45326496,46211201,49684930,47417633,49456516,47496517,46251232,44506240,48670947,48533600,47294752].map unpackCycle)⟩
]
def catalog34 : List Entry := [
⟨16,2,3,14,8,([1791373951229701579280448,1351846668705,1182991,1259810,1323493,32972,35239,47462624,48664832,48372994,38123616,42315905,44282144,49515906,46303585,43132993,44543169,49392801,47392069,47486147,44252451].map unpackCycle)⟩
]
def catalog35 : List Entry := [
⟨16,2,4,13,9,([1791373951229701579280448,48566452292617,1288328,1193995,1477059,1483818,44239,34184,40273024,41034945,45488289,47651136,46281984,41303171,41269408,45266146,49620423,45365571,49583426,43098274,46251266].map unpackCycle)⟩
]
def catalog36 : List Entry := [
⟨16,2,5,14,0,([1791373951229701579280448,1290496,1246510,1476931,1228171,1189347,36874,38310,43391072,46245056,47522976,46282018,47650177,48568672,40347810,44277921,48510179,45551875,37992513,45235425,49645825,49556706].map unpackCycle)⟩
]
def catalog37 : List Entry := [
⟨16,2,5,12,10,([1791373951229701579280448,1316195354673377,1543528,1256684,1552645,1123334,1484942,36160,42022,48441637,46445765,41237699,49648961,47430947,48466080,49421570,47221088,46281984,46217473,45550721,46502147].map unpackCycle)⟩
]
def catalog38 : List Entry := [
⟨17,0,0,22,9,([58612145460442042151831584,42299321200907,46671202,45222145,48770210,50572706,45194304,43139266,48610532,47720673,49585601,43424929,50508929,44318817,46605505,43104416,46437636,49450176,46348613,48503200,46471296,49424803,46642435,42444896].map unpackCycle)⟩
]
def catalog39 : List Entry := [
⟨17,0,1,23,0,([58612145460442042151831584,1192394,44570754,44220545,45295876,47324480,50440610,46480512,50794785,41427008,45625570,47719783,49517954,46439521,47462625,47686019,40254626,43071584,49581312,48434336,49392897,45586693,45556928,45524129,48411841].map unpackCycle)⟩
]
def catalog40 : List Entry := [
⟨17,0,1,21,10,([58612145460442042151831584,1164606398693774,1321442,41336000,49517888,47365248,45202720,42446944,48340032,49652961,50732355,45554818,43455747,45517985,48374946,50798981,47397186,43395266,50762114,47454593,44475588,50474241,43524225,44575937].map unpackCycle)⟩
]
def catalog41 : List Entry := [
⟨17,0,2,21,6,([58612145460442042151831584,1255258378,1278255,1130852,44508323,48769413,48644256,48475297,48372898,44537092,45553986,44286080,44473441,46277858,50639073,47716481,46252289,49427809,43355329,47484160,40254560,49488256,42448066,45294656,49652130].map unpackCycle)⟩
]
def catalog42 : List Entry := [
⟨17,0,2,20,11,([58612145460442042151831584,39600389254953194,1246508,1424802,46607655,43199712,45519073,42308835,47485283,47431973,48544994,43104418,49393825,38246497,37830752,39299136,46631168,46404932,46665922,44081344,48447904,50801064,48507265,50665889].map unpackCycle)⟩
]
def catalog43 : List Entry := [
⟨17,0,3,20,7,([58612145460442042151831584,49607447620,1346607,1063180,1485287,49714499,49450400,49488292,42445920,49693090,47486209,48414979,38836352,50566531,43191520,40214592,44306721,45615424,41298114,48765314,46434657,45391172,50673889,48545921,46607588].map unpackCycle)⟩
]
def catalog44 : List Entry := [
⟨17,0,3,19,12,([58612145460442042151831584,1274670441192203781,1097998,1259819,1479937,50536867,41432259,50797988,50740650,43429123,37077056,48343296,38026337,48574722,49616324,45560036,45260097,44246146,45160576,41270434,43069601,40346784,43386080,49322368].map unpackCycle)⟩
]
def catalog45 : List Entry := [
⟨17,0,4,19,8,([58612145460442042151831584,1451010343105,1519688,1179757,1446991,1516773,48476450,41040066,50801794,48564576,40154176,48342369,43166916,46269728,44576004,50731492,45521219,46405729,44436704,47416480,49529088,50499041,50763011,49558853,47687937].map unpackCycle)⟩
]
def catalog46 : List Entry := [
⟨17,0,5,18,9,([58612145460442042151831584,51692116027464,1415557,1254640,1516679,1162656,1452200,44251395,48570563,42089664,42373313,48772290,50605508,39268482,50663779,44532864,44272801,47484289,50509153,43070689,50631906,39300160,46218464,45330720,49693033].map unpackCycle)⟩
]
def catalog47 : List Entry := [
⟨17,1,0,22,6,([58612145460442042151831584,1560422885,44456,40377472,48578820,50698369,50631010,39335042,49658244,46665056,48278816,45332773,43071681,48503075,49585542,47493446,46304450,47260033,49679682,44211264,41399457,47418624,49555680,39060576,49395009].map unpackCycle)⟩
]
def catalog48 : List Entry := [
⟨17,1,0,21,11,([58612145460442042151831584,47781872160455688,37964,42152163,46410947,50740484,50608513,40185985,46436544,42378434,49386753,49627590,49594788,50511266,49647938,43366530,37994592,45168928,39132224,48346432,43166945,39036001,47364320,47549761].map unpackCycle)⟩
]
def catalog49 : List Entry := [
⟨17,1,1,21,7,([58612145460442042151831584,36789420335,1248590,45217,44115041,50403617,40241281,48533857,49484001,47393025,44570884,44281024,50634180,49653124,47486306,46470208,48631010,49693098,49557733,50576803,42317024,48513187,47364448,48770144,49389728].map unpackCycle)⟩
]
def catalog50 : List Entry := [
⟨17,1,1,20,12,([58612145460442042151831584,1485138131194788976,1415501,47179,45268032,42319042,49580448,44545154,50763138,49526020,42447072,43420832,40272992,48341312,43458755,43368705,46436707,45332673,44515555,44570917,48372097,50729281,41042081,48638181].map unpackCycle)⟩
]
def catalog51 : List Entry := [
⟨17,1,2,20,8,([58612145460442042151831584,1284738490818,1540417,1291401,42338,47359362,43423808,47293632,47563041,49725897,42379394,50445634,49463522,50665956,50609505,49684807,46348611,46470240,48632001,41288864,48601344,45332608,42308836,42121313,41004161].map unpackCycle)⟩
]
def catalog52 : List Entry := [
⟨17,1,3,19,9,([58612145460442042151831584,39590485336450,1260867,1512738,1413159,43532,46380356,47324482,50472162,39992482,48479492,48567523,44313664,47679744,44245153,50607267,47397123,50640229,43495584,49390976,45581408,45199553,50706817,48276672,50799974].map unpackCycle)⟩
]
def catalog53 : List Entry := [
⟨17,1,4,20,0,([58612145460442042151831584,1287523,1196234,1054188,1128749,47361,43102369,48637091,48415012,48761120,48479526,50706755,44576997,47717733,50606273,46276770,46467297,49618049,42284256,47285568,47398241,49713506,45523040,40214592,49387648,40123522].map unpackCycle)⟩
]
def catalog54 : List Entry := [
⟨17,1,4,18,10,([58612145460442042151831584,1304312177372397,1096006,1576229,1129668,1157536,45582,50476226,48447906,47554755,45593894,45166784,47462753,45400323,50697473,42287328,46403811,48536640,49580352,43137184,46381153,43395201,49616260,41389217,49454401].map unpackCycle)⟩
]
def catalog55 : List Entry := [
⟨17,1,5,18,6,([58612145460442042151831584,1612920042,1092617,1194088,1381763,1542368,1347629,39279,47290690,49624419,43496611,50761955,47449184,44317921,49424833,44448928,39895168,46279841,42143808,48447872,46414118,48766338,43399397,43232514,45400226,48611589].map unpackCycle)⟩
]
def catalog56 : List Entry := [
⟨17,1,5,17,11,([58612145460442042151831584,36277599481565453,1458415,1092677,1390640,1450310,1058211,48269,46380353,47261921,40288385,45520196,49623329,44139776,46308644,46603394,46241920,41264291,48535811,49397954,40348832,49594629,50801922,49559616,48415072].map unpackCycle)⟩
]
def catalog57 : List Entry := [
⟨17,2,0,21,8,([58612145460442042151831584,1480740452357,43431,39401,45227296,40936544,49524004,41362595,47493349,49660130,47300898,49720515,45564066,48341345,44150945,49461441,49546656,46639233,48502082,50674056,44439808,47393028,40372352,46274624,46675202].map unpackCycle)⟩
]
def catalog58 : List Entry := [
⟨17,2,1,20,9,([58612145460442042151831584,37801622339886,1091821,36111,41286,44153088,44504324,47460674,50673000,47687840,48275520,47724901,47397091,38184032,49428864,41258176,45585505,50442530,45622434,49589442,39028865,41304257,50576769,49484065,46343396].map unpackCycle)⟩
]
def catalog59 : List Entry := [
⟨17,2,2,21,0,([58612145460442042151831584,1379681,1548678,47172,40357,43170020,44278980,42089698,38116449,50475233,43401440,45397120,46632225,46480674,50641250,48631201,49321344,49720482,50707619,40214624,42272961,48339360,39138368,50542853,44578054,44515584].map unpackCycle)⟩
]
def catalog60 : List Entry := [
⟨17,2,2,19,10,([58612145460442042151831584,1589180920831360,1543617,1579049,37984,37068,40930496,43199616,45553920,49715264,48497984,49490180,45200513,50470305,48575780,46637217,42380515,46416195,49660322,50576675,50511170,48637282,43235490,46470370,46676261].map unpackCycle)⟩
]
def catalog61 : List Entry := [
⟨17,2,3,19,6,([58612145460442042151831584,1577166989,1446990,1327307,1086697,37350,36078,48378048,43451520,43530500,41422912,45557988,42154144,47392096,46176576,40966241,45330753,50765281,47515905,44577029,46639363,46435682,49558821,50445602,49649058,47562915].map unpackCycle)⟩
]
def catalog62 : List Entry := [
⟨17,2,3,18,11,([58612145460442042151831584,46377448209818019,1390951,1245296,1327522,47340,44325,45522210,50630882,41422912,47496421,43453665,48312608,44579010,48415073,45365376,50729377,45299012,47681792,49646976,44076192,49483009,49557827,46342469,40189089].map unpackCycle)⟩
]
def catalog63 : List Entry := [
⟨17,2,4,18,7,([58612145460442042151831584,34677635596,1289473,1477956,1425602,1225929,40975,45185,49420641,40348800,47689921,49617155,45553760,47267040,43428961,39167040,48272704,50607425,50765091,48546019,50498946,50671844,43399428,48469250,41236610,44314786].map unpackCycle)⟩
]
def catalog64 : List Entry := [
⟨17,2,4,17,12,([58612145460442042151831584,1626299822909169679,1156577,1415246,1376390,1345037,36075,41358,43453632,48446560,48768193,50510147,50540834,47390883,46243904,41200800,47352160,49456258,47562114,45620385,50667876,46478593,47419713,41237633,46382340].map unpackCycle)⟩
]
def catalog65 : List Entry := [
⟨17,2,5,17,8,([58612145460442042151831584,1660445524039,1344972,1215691,1553578,1195111,1128457,44552,45098,48376067,44508256,50797891,44251394,39267425,47453571,46415008,49682689,39334018,49583328,49651074,47430850,41205953,47712608,40283264,45389953,50472353].map unpackCycle)⟩
]
def catalog66 : List Entry := [
⟨18,0,0,24,6,([1914234025367423132845150272,1379022017,47425826,44475586,47753413,44512352,50660768,43529472,48533827,44544293,49595846,49393856,50834627,51593443,48500064,41269408,46184576,49552834,49514849,46515428,41304193,51523074,49463556,42512545,51552321,46410914].map unpackCycle)⟩
]
def catalog67 : List Entry := [
⟨18,0,0,23,11,([1914234025367423132845150272,43958594270671886,44151969,48416161,51721409,38189121,49625377,45550849,51845411,42405984,47418562,51744258,51688966,40256640,45295908,44287236,43526306,50563392,49583458,49459488,46284960,49557732,50740584,45628640,46505218].map unpackCycle)⟩
]
def catalog68 : List Entry := [
⟨18,0,1,23,7,([1914234025367423132845150272,47546993936,1550887,50564288,39108704,49817824,47716672,42185856,48468352,50474210,40222882,44151009,43427971,49588675,43067553,51519907,48678180,48413825,51848389,47395077,47269057,48446722,46640385,45264961,51743201,51785160].map unpackCycle)⟩
]
def catalog69 : List Entry := [
⟨18,0,1,22,12,([1914234025367423132845150272,1380615245962447340,1151488,48440448,43451584,43432065,48407874,51849638,48611619,46447811,47257952,50533795,44578016,49427712,46677152,44220644,50598242,51555716,45333827,45588641,49399105,51645665,46705922,46406721,51622050].map unpackCycle)⟩
]
def catalog70 : List Entry := [
⟨18,0,2,22,8,([1914234025367423132845150272,1388495340880,1540553,1164516,47662209,51812801,48376227,48504229,42318049,47266112,50767175,42089699,50474208,42509440,42447074,43393185,46705857,49497153,49464642,45590722,49812803,50436482,43522210,45196480,43167840,46673056].map unpackCycle)⟩
]
def catalog71 : List Entry := [
⟨18,0,2,21,13,([1914234025367423132845150272,56965058662922136040,1580045,1259689,51721671,48797089,51524833,51488162,42375233,46705857,44352709,44508289,49496225,43388096,49594695,45321536,44179682,49819876,50475170,50444416,48508000,49656067,46634240,49360032,48611586].map unpackCycle)⟩
]
def catalog72 : List Entry := [
⟨18,0,3,21,9,([1914234025367423132845150272,45162699464718,1556844,1246339,1449509,48803905,51462529,49497441,43551969,42342561,51812804,50537859,46285088,50563264,50665829,48677122,49461602,44507298,48472419,45333764,41328736,47360228,45589664,49620384,44153984,47517987].map unpackCycle)⟩
]
def catalog73 : List Entry := [
⟨18,0,4,22,0,([1914234025367423132845150272,1088622,1223753,1180074,1057168,49425793,46269728,49685635,46349603,46703938,44282016,45622464,48542816,49811680,45551875,51524803,50511171,50605543,49562818,45301825,51748097,48578983,47265953,44251397,44602561,51852450,42386658].map unpackCycle)⟩
]
def catalog74 : List Entry := [
⟨18,0,4,20,10,([1914234025367423132845150272,1656122562971011,1256896,1385645,1291816,1577446,44254436,41236673,48467138,46382405,44149984,48793921,48404771,47394947,38215776,51495329,43463940,47498596,42353825,47252768,49327488,46448898,43494562,50504034,50740384,45628672].map unpackCycle)⟩
]
def catalog75 : List Entry := [
⟨18,0,5,20,6,([1914234025367423132845150272,1449560104,1360207,1147281,1416645,1195281,1063205,51850757,47498592,51809634,51589473,47433025,47365476,48668833,50768034,46414021,44503296,48341218,50596032,46213345,49490210,43191425,49529025,50470275,41002112,49819936,49680707].map unpackCycle)⟩
]
def catalog76 : List Entry := [
⟨18,0,5,19,11,([1914234025367423132845150272,40938606510026992,1057830,1556585,1260805,1225969,1059882,50698533,50640066,51685894,46446918,51820739,43133090,51659170,50742400,51715137,49614274,42020001,47233184,47331555,48598400,49459329,46513377,41263200,49385728,49684708].map unpackCycle)⟩
]
def catalog77 : List Entry := [
⟨18,0,6,19,7,([1914234025367423132845150272,49970000905,1219080,1443172,1549634,1492033,1514848,1380869,39105665,47649058,48575650,48510177,48611750,39259264,51556580,49458436,44271873,42056928,50569602,49645761,49562982,51711265,51687779,50742464,44548390,49682528,46252352].map unpackCycle)⟩
]
def catalog78 : List Entry := [
⟨18,0,6,18,12,([1914234025367423132845150272,1379416506649258531,1086735,1491335,1584233,1096104,1391808,1126955,49687779,41168992,46447841,46348516,50578691,48603267,48565664,49461504,49430786,45596832,50414880,45302084,47757604,45270145,51590433,47522881,44206273,47356226].map unpackCycle)⟩
]
def catalog79 : List Entry := [
⟨18,1,0,23,8,([1914234025367423132845150272,1286694020497,49293,48378017,44213377,39300224,47361409,51451137,45618369,41035841,46633218,46351491,49557730,46677216,45202626,49580480,50543010,45367590,50571456,50672835,45550912,51748259,47757568,43556960,43336931,48542983].map unpackCycle)⟩
]
def catalog80 : List Entry := [
⟨18,1,0,22,13,([1914234025367423132845150272,49044659580274349060,44102,51775649,51753218,46631233,48307584,50729250,48801158,48383169,43461761,47650145,42412229,49463553,51815749,47530277,51623043,43201632,47725792,49581376,42306752,50571750,50699523,50478432,49549539].map unpackCycle)⟩
]
def catalog81 : List Entry := [
⟨18,1,1,22,9,([1914234025367423132845150272,39039679868295,1542568,43169,44475584,47392864,43334851,47296705,49650115,44569794,51822947,42185859,41366688,50571712,41461889,49516800,48377058,46633248,50832772,49464673,45565221,50733410,48546053,46303489,48514113,51775777].map unpackCycle)⟩
]
def catalog82 : List Entry := [
⟨18,1,2,23,0,([1914234025367423132845150272,1131565,1218960,43015,44213442,51587525,40306849,50637222,47365312,47656131,48279712,48502115,44611873,48480580,43493472,43435139,42509441,45491265,49661153,51777795,50607332,50762208,46214272,45628672,46410979,50445538,49683714].map unpackCycle)⟩
]
def catalog83 : List Entry := [
⟨18,1,2,21,10,([1914234025367423132845150272,1318318980056134,1385517,1421830,50222,40414337,46701921,49431809,39364673,44183777,43562244,46347395,50700740,45265154,46637218,45203712,46438496,49658182,47265984,43432162,50765282,50662624,48346272,44218656,49812771,50642247].map unpackCycle)⟩
]
def catalog84 : List Entry := [
⟨18,1,3,21,6,([1914234025367423132845150272,1208135760,1153357,1549864,1514539,45201,46403680,43388160,50736355,50573792,46350593,41168064,47725920,48502080,42383554,48578915,45269282,51745059,49516867,49356097,47433026,49620390,49464740,51451297,40417345,43169921,48535713].map unpackCycle)⟩
]
def catalog85 : List Entry := [
⟨18,1,3,20,11,([1914234025367423132845150272,49858805895303592,1158694,1507754,1459312,41999,44348512,44246147,49627427,44611873,51680580,42513635,48501123,51614177,51558818,48382369,42445952,49493154,46645509,50575717,45619360,50411712,46335200,41299138,42183745,46211425].map unpackCycle)⟩
]
def catalog86 : List Entry := [
⟨18,1,4,20,7,([1914234025367423132845150272,52690294177,1282560,1161382,1314127,1444299,33135,49458241,41388193,50826466,42351810,47432002,49594756,50699651,50601285,47716736,46699777,44082336,48481633,40209537,45368644,51525923,42087520,40182912,51849641,48666912,51814854].map unpackCycle)⟩
]
def catalog87 : List Entry := [
⟨18,1,4,19,12,([1914234025367423132845150272,1477474768489156833,1491022,1613283,1425795,1517640,37894,50825600,50675077,49496160,50569700,49594625,41296000,45499712,48474528,46435649,47491203,42513635,51552676,47361250,48339361,51591297,45229249,39109697,43461826,45660322].map unpackCycle)⟩
]
def catalog88 : List Entry := [
⟨18,1,5,19,8,([1914234025367423132845150272,1599170886989,1286288,1221708,1475971,1346897,1416239,49346,45294913,44238112,48567361,51456129,42408097,45623522,47400194,49458626,42315971,48533859,48411904,51624067,51552740,39337056,50606307,47755392,47496420,46675168,50639328].map unpackCycle)⟩
]
def catalog89 : List Entry := [
⟨18,1,5,18,13,([1914234025367423132845150272,55883237285999935685,1159217,1346893,1552936,1292706,1085958,33093,49526017,47718625,44286017,43528353,50437504,41464928,44576002,47358080,46402914,51524802,48348322,40250499,48407940,48797024,49424672,49661254,48577830,51689830].map unpackCycle)⟩
]
def catalog90 : List Entry := [
⟨18,1,6,18,9,([1914234025367423132845150272,45088041469187,1227854,1485348,1153425,1225962,1518630,1548809,45568,40385632,50674819,47714627,50501954,45201728,46513379,49489217,49680832,47651968,42083488,51847526,48542785,45659330,42118370,47455617,43074785,51654817,46449826].map unpackCycle)⟩
]
def catalog91 : List Entry := [
⟨18,2,0,24,0,([1914234025367423132845150272,48297,35978,51723779,50707552,47463811,49515808,42089667,49361153,48504163,42307808,50599300,47334658,46498944,48601380,48802976,45168960,47427776,43401442,48547201,41366721,50542754,51815750,43529377,51620257,44210241,51560770].map unpackCycle)⟩
]
def catalog92 : List Entry := [
⟨18,2,0,22,10,([1914234025367423132845150272,1496616866455939,49568,47239,43432001,47752578,51456417,42120418,46663841,44533953,41170049,49457601,48404899,50665861,46705824,49683780,49816896,50572676,50698723,43204864,43494531,51591460,41394304,45368416,48598208,42419427].map unpackCycle)⟩
]
def catalog93 : List Entry := [
⟨18,2,1,22,6,([1914234025367423132845150272,1356932619,1164495,46250,37255,44341410,48444709,46446918,43030624,47649059,49595841,49614272,41364674,40380544,44272896,44608737,45203680,46240097,47262880,50834816,42189889,50765282,46667010,51658881,47334561,49459460,49694120].map unpackCycle)⟩
]
def catalog94 : List Entry := [
⟨18,2,1,21,11,([1914234025367423132845150272,52108474370342059,1286193,32909,34178,50736224,45232352,50700675,45592865,45658274,49523904,48467200,44286112,49809633,50607332,49594790,49549602,47529091,42503362,48502178,51820866,48342433,51714341,44185793,39011457,48801093].map unpackCycle)⟩
]
def catalog95 : List Entry := [
⟨18,2,2,21,7,([1914234025367423132845150272,43132691600,1257825,1475050,40014,36324,50832832,48610564,49357249,47655041,48446851,47365348,41988224,51618148,51655745,47722755,41338017,44609825,51590434,45649218,46219488,50508003,44239008,44570917,45258848,43101376,45622599].map unpackCycle)⟩
]
def catalog96 : List Entry := [
⟨18,2,2,20,12,([1914234025367423132845150272,1343770350526247041,1121647,1248592,33253,50474,50445440,46665824,47725856,45620544,50509122,41396416,44512484,49485121,47463814,47326402,47493345,43104449,51624226,51519715,45234241,45303043,48400769,51742977,51781989,46512389].map unpackCycle)⟩
]
def catalog97 : List Entry := [
⟨18,2,3,20,8,([1914234025367423132845150272,1107402441838,1196425,1123754,1541574,33192,45412,43549824,47331617,51820772,47423619,44186849,51626402,48798117,41239714,45658339,45365313,45557954,46218497,50629890,40156321,46310723,39140448,50606275,50707840,49812672,45302080].map unpackCycle)⟩
]
def catalog98 : List Entry := [
⟨18,2,3,19,13,([1914234025367423132845150272,38458612345138096354,1188332,1054795,1227085,40064,41345,48668834,47429890,47226112,47334659,50775400,48799076,51455425,48442464,51687651,51790181,49656003,50576706,49361056,50630016,44210464,40385697,44252291,49588353,44568865].map unpackCycle)⟩
]
def catalog99 : List Entry := [
⟨18,2,4,19,9,([1914234025367423132845150272,52783338492973,1424775,1610019,1247689,1151456,49477,44590,44533920,51559938,46339426,43170018,46314561,50734566,49529121,49561955,50474371,46695776,40214657,48378113,40937600,47324416,48510240,44352771,51623366,48575683,47753443].map unpackCycle)⟩
]
def catalog100 : List Entry := [
⟨18,2,5,20,0,([1914234025367423132845150272,1123777,1477648,1550539,1328259,1613186,41134,46246,51816902,47662402,51755233,48350368,48379138,47498624,44086496,41231554,50440354,40380544,49483106,43102401,49388896,43523328,43171044,49590433,45269121,46502145,46645608,49561988].map unpackCycle)⟩
]
def catalog101 : List Entry := [
⟨18,2,5,18,10,([1914234025367423132845150272,1566087122532613,1121382,1089969,1160207,1128609,1579492,40331,50569,46403680,42053760,46637281,46345474,50611552,41026752,43101344,47331681,49645857,48795969,51586499,50575683,43432133,49594530,50764098,47430981,51620258,51724773].map unpackCycle)⟩
]
def catalog102 : List Entry := [
⟨18,2,6,18,6,([1914234025367423132845150272,1192304041,1060332,1325200,1226758,1091659,1255949,1450033,42469,40419,49558848,49616289,50825632,49494436,39367776,42510464,43333856,48799043,48546945,48612546,45227267,46309507,43135201,50572483,46673154,40157249,46434465,50540901].map unpackCycle)⟩
]
def catalog103 : List Entry := [
⟨18,2,6,17,11,([1914234025367423132845150272,43152812343340272,1061957,1095788,1154377,1125857,1611208,1065350,46224,33071,46645504,50704645,45265120,50434434,48546112,38117472,49428835,45300897,42024161,47455361,51624260,43168994,48436546,51852482,51492161,43435201,44606659].map unpackCycle)⟩
]
def catalog104 : List Entry := [
⟨19,0,0,29,7,([62574584129372145924557604896,45240862194,47496548,49432866,43203808,49618213,49685856,49725731,49556577,48547170,47258977,52803111,52861285,50706661,51557603,42372257,47518784,52642017,50732161,46315713,51585184,48827713,48514432,44503298,52825282,42471616,52967816,50667616,51842562,44435584,51714436].map unpackCycle)⟩
]
def catalog105 : List Entry := [
⟨19,0,0,28,12,([62574584129372145924557604896,1768314184762758509,46347589,47486179,50509283,50759841,50404768,51552673,52859201,41404576,49627589,49660129,50644456,50537956,49695010,51714528,44288194,48580865,44146752,46473346,48384354,52895267,51653860,46435521,43366656,45652097,48631136,46708832,40120448,45300004].map unpackCycle)⟩
]
def catalog106 : List Entry := [
⟨19,0,1,28,8,([62574584129372145924557604896,1113983400195,1100164,52924707,45682883,50645155,49629603,43435105,46352611,48841027,52696354,51681701,44218656,46439585,50765285,40348832,47526050,47334593,45523270,44505348,48382146,49359073,50414913,41462914,37989440,49841504,49693032,48800128,42481888,51781120,48630017].map unpackCycle)⟩
]
def catalog107 : List Entry := [
⟨19,0,1,27,13,([62574584129372145924557604896,50855013267154352177,1414386,48476421,46604640,48596224,48579843,48832642,49661380,50800040,46637377,46469474,46673092,52827684,44249376,52740225,51679456,47555680,51813731,49366208,50923680,41467075,49727813,44541122,52639237,49394849,50563489,41194593,43073729,52927811].map unpackCycle)⟩
]
def catalog108 : List Entry := [
⟨19,0,2,27,9,([62574584129372145924557604896,37640472892998,1191370,1615233,43233537,47465697,47433984,41071744,48837959,47291522,50572546,47753478,52802852,48501122,52535778,50678244,52967553,51517730,48646432,49326144,48400737,44448864,46344352,46316867,51842240,51881123,50367840,40348833,51750405,50542883,51790182].map unpackCycle)⟩
]
def catalog109 : List Entry := [
⟨19,0,2,26,14,([62574584129372145924557604896,1330706991467598037324,1361959,1220672,46416034,50740486,48515462,48645377,42053856,50800900,50376992,46315648,51520960,48828611,50775490,45620544,52962791,47285440,49490016,51681697,52636835,51553635,43429091,45582625,44186785,49884289,45661506,52606178,51726754,47518948].map unpackCycle)⟩
]
def catalog110 : List Entry := [
⟨19,0,3,28,0,([62574584129372145924557604896,1426592,1128772,1329453,51619268,46613796,41364608,48271776,52896260,51581184,49594596,51493377,48442597,49848640,43163840,50700384,46343232,43102465,42447010,51783010,50775366,46209121,45271233,49883558,52829665,50735330,50664867,47267137,41335969,41500835,52792642,52866531].map unpackCycle)⟩
]
def catalog111 : List Entry := [
⟨19,0,3,26,10,([62574584129372145924557604896,1457249405189191,1053806,1194508,1256497,48802017,50674055,48481666,48542021,48610696,52894085,46734691,46175584,51680480,51813861,49844451,51495074,47683845,42443873,50922976,52924739,47292770,47224928,42379328,44319009,44246144,50403457,52793602,43368640,43594882,52639236].map unpackCycle)⟩
]
def catalog112 : List Entry := [
⟨19,0,4,26,6,([62574584129372145924557604896,1355060269,1065198,1542282,1092722,1260561,46646597,49455425,51784101,45269312,41225378,48580837,47552834,41404576,49726691,49652964,51690754,48602498,51524833,45649186,42514528,38125632,52797634,46249248,47711424,52861316,43139169,48435457,46676097,42542275,52897286,50934216].map unpackCycle)⟩
]
def catalog113 : List Entry := [
⟨19,0,4,25,11,([62574584129372145924557604896,49800808867769864,1153359,1245314,1293475,1190157,51645858,43424002,47237376,45520129,49719752,50775395,49422690,45598916,49491169,51881317,51491296,48351584,43189344,44147872,51619334,50796932,46698785,48541858,46600416,50671680,52838629,48831813,39340161,50415937,44611810].map unpackCycle)⟩
]
def catalog114 : List Entry := [
⟨19,0,5,25,7,([62574584129372145924557604896,38165352897,1411561,1579596,1321184,1445025,1644039,51556641,49616097,45585665,39892128,52923713,50710657,52729187,52967586,52771176,48837991,49530208,43134147,48512419,47464544,42153187,50761986,49848708,51851750,48542784,48443618,50633856,51724418,46209344,51517728,44451106].map unpackCycle)⟩
]
def catalog115 : List Entry := [
⟨19,0,5,24,12,([62574584129372145924557604896,1805030320279402665,1323083,1129805,1645924,1261900,1162793,49489120,43494592,49458468,49718657,52933163,46382340,50627936,46605376,47563141,45564131,50514307,50935938,38281312,42535072,47782208,52763777,48566466,42153186,48448769,51847490,44602465,51814561,47301857,48469315].map unpackCycle)⟩
]
def catalog116 : List Entry := [
⟨19,0,6,24,8,([62574584129372145924557604896,1390027509130,1582210,1475047,1087595,1220978,1350797,1514026,50678022,52961766,52933892,51825032,42059840,51693794,47384833,47520034,44117184,49420674,48772258,47562019,44544289,39103616,43461856,51877216,49391745,39132257,48382048,50562432,50499009,51788005,51757444,48799109].map unpackCycle)⟩
]
def catalog117 : List Entry := [
⟨19,0,6,23,13,([62574584129372145924557604896,40624772700403347749,1127690,1423910,1392781,1293387,1212626,1314860,50404513,45269217,51757479,50732483,52967586,50634054,48304352,51452353,51689797,51726788,44450913,47751361,41985088,46337282,46309731,47365443,46633280,46742820,49563942,43423872,47555680,49400160,52870500].map unpackCycle)⟩
]
def catalog118 : List Entry := [
⟨19,1,0,28,9,([62574584129372145924557604896,38776191827361,45349,48835872,52865481,52759841,52929957,52635139,48375011,51677633,46743713,50415873,45564033,49559745,44253409,44218594,51851591,51724645,50599136,46371136,45331520,49619332,49693094,46342274,42319008,45517986,49853698,51776992,37962848,47328448,51743938].map unpackCycle)⟩
]
def catalog119 : List Entry := [
⟨19,1,0,27,14,([62574584129372145924557604896,1663720275942952667505,40260,51611040,41330848,47357316,47561954,50767207,43224225,48482661,52861445,51885317,49623202,51783137,49693024,50668003,49889540,50644226,50474240,46418210,45550849,52828515,48631105,48825728,39953537,48384322,52630050,40322144,44238976,51722534].map unpackCycle)⟩
]
def catalog120 : List Entry := [
⟨19,1,1,29,0,([62574584129372145924557604896,1558724,47399,48382274,52570306,47526018,44637313,44549248,47360260,45333796,52862275,48579811,52600321,50933986,48628960,48833953,47466848,49395042,49725829,48612774,39272545,49694152,49497377,51424736,42116289,51653923,46220448,43524192,42345536,50498752,42151074,46350691].map unpackCycle)⟩
]
def catalog121 : List Entry := [
⟨19,1,1,27,10,([62574584129372145924557604896,1620216355339404,1349899,50607,52929922,49695015,49463681,49623266,51782118,49645824,46344256,44150944,47532226,51724418,48567586,43133185,51423456,52610339,52864520,43468928,45685856,50693312,48766368,50766278,50438305,38028385,47364321,48383331,47550659,47394020,45565157].map unpackCycle)⟩
]
def catalog122 : List Entry := [
⟨19,1,2,27,6,([62574584129372145924557604896,1581517317,1061190,1161451,50217,43520227,51520736,38224992,47329568,52737348,45589700,48531585,48604322,48770208,49842528,44608768,50448448,49720514,45692129,47462722,46672098,48643397,48841126,51593477,42540193,46702913,52928001,47368385,49551457,44642563,49492131,47750531].map unpackCycle)⟩
]
def catalog123 : List Entry := [
⟨19,1,2,26,11,([62574584129372145924557604896,54433023210455492,1350701,1460707,38922,38252608,49365376,47685984,42087648,50600224,51781728,49662209,43369730,48510274,47398114,52739234,40443010,47780035,51817926,41432227,45301857,46378113,51556545,51523907,44287268,50808133,45267235,52773157,50924993,52894881,44511521].map unpackCycle)⟩
]
def catalog124 : List Entry := [
⟨19,1,3,26,7,([62574584129372145924557604896,36926947506,1553960,1186913,1418446,43237,49450305,42404001,48406721,51689861,47359361,52794881,51857697,45163745,49581504,48477476,47724872,47399171,45517056,49422691,50930052,47530340,47788128,50448706,50578624,51521731,51453312,41261184,44612672,40355970,52673926,49661322].map unpackCycle)⟩
]
def catalog125 : List Entry := [
⟨19,1,3,25,12,([62574584129372145924557604896,1527359414742519880,1492326,1051951,1618177,51306,52735073,49662145,47792481,48831777,52568418,49881539,39234689,46381377,48602437,47420768,50576547,41466051,42109152,48316576,51556804,44187936,46449856,50766912,49617188,46282050,51648640,51884226,49548706,51724675,50607590].map unpackCycle)⟩
]
def catalog126 : List Entry := [
⟨19,1,4,25,8,([62574584129372145924557604896,1256528023016,1222731,1451430,1062440,1088069,50244,50612642,52770050,47720709,47323393,52965635,48833896,45691204,52922817,47562915,50574820,50628768,50542945,38219840,41034946,49459329,48569637,41075809,48544963,48803008,51711328,49650784,51776801,46646560,44085472,51625286].map unpackCycle)⟩
]
def catalog127 : List Entry := [
⟨19,1,4,24,13,([62574584129372145924557604896,38563313742342601928,1651874,1450320,1195120,1262957,51598,52959684,52806090,50514114,52740515,52705377,49880514,50605249,50566592,44611878,39954592,37957728,51486881,41234595,45262049,49464576,45397312,43034688,47326592,47463714,47433089,42086626,49645697,51821954,51879268].map unpackCycle)⟩
]
def catalog128 : List Entry := [
⟨19,1,5,24,9,([62574584129372145924557604896,39800676000781,1518081,1119472,1152273,1441993,1194538,46663,48772256,50504928,48546181,51563012,42478720,50545955,51877184,49321312,37135424,48604290,45205793,52806884,51817697,46382434,51778018,47259777,41235650,49494243,48643496,52830530,46471265,44540097,52890881,46352707].map unpackCycle)⟩
]
def catalog129 : List Entry := [
⟨19,1,5,23,14,([62574584129372145924557604896,1601679533922387889602,1197071,1320965,1475823,1120708,1644035,44520,50795940,47718528,50575622,50696416,50672898,50733153,41980096,52708740,47485250,48837728,47757702,48548033,44510403,46635296,45140032,45686051,49883297,51680641,46482793,46378146,51494178,49845474,41237667].map unpackCycle)⟩
]
def catalog130 : List Entry := [
⟨19,1,6,25,0,([62574584129372145924557604896,1558569,1608046,1179981,1281296,1065349,1122790,36018,37111872,46614720,49678624,48315808,51779840,45134048,52797828,46480745,45533478,44638370,50929058,41073794,49522945,50546147,47452355,50665893,40314977,45322531,50709729,50634180,51823049,44182689,51553697,48350337,48514373].map unpackCycle)⟩
]
def catalog131 : List Entry := [
⟨19,1,6,23,10,([62574584129372145924557604896,1559263365375410,1289696,1510662,1581102,1248642,1615200,1553733,39983,46439521,49683779,46601312,46415141,51779875,52572675,47295648,43586816,43136161,50566208,48545920,44089536,52964769,51724711,45659329,47462626,42289380,51878017,44254466,49879396,52803714,48832866,51849698].map unpackCycle)⟩
]
def catalog132 : List Entry := [
⟨19,2,0,28,6,([62574584129372145924557604896,1460021345,48197,33063,50576514,43494626,52662626,51614978,48569730,47687874,38283328,48477505,49843425,51521792,49562944,46647621,49497539,47755524,46187872,45270307,42152065,52569475,52836865,43454657,38843488,50504896,48604576,52896102,42546371,50542755,52961701,52803081].map unpackCycle)⟩
]
def catalog133 : List Entry := [
⟨19,2,0,27,11,([62574584129372145924557604896,56587953497145835,42160,33933,44288196,52762884,45299008,51720384,44538145,39954593,44568802,42352834,42469504,43138112,48383072,50696577,50570624,47728800,50809219,51657090,48545157,48346369,42448099,45659298,52735394,48598306,51846501,45356129,52542689,51615201,51890601].map unpackCycle)⟩
]
def catalog134 : List Entry := [
⟨19,2,1,27,7,([62574584129372145924557604896,38159122955,1651970,38337,39049,46404833,48645380,48503170,46284035,49694976,46670181,50800897,48834953,50933190,48480419,48797792,52636163,43520227,51462561,52602977,49394882,39894176,49618278,43501792,51682724,51756453,47486016,44612834,51817600,45125952,44468513,45402242].map unpackCycle)⟩
]
def catalog135 : List Entry := [
⟨19,2,1,26,12,([62574584129372145924557604896,1778128231408347553,1449090,38147,47696,47746432,51783936,51722632,48799043,51682756,51580130,49845698,48279712,49559904,43065536,38250560,50664672,47786178,44187873,52673732,45331618,52702722,52838657,46347524,45233441,39298177,50645347,50514017,47551779,49685697,50773350].map unpackCycle)⟩
]
def catalog136 : List Entry := [
⟨19,2,2,26,8,([62574584129372145924557604896,1216924950535,1094084,1654053,45610,36208,52837928,46680424,52634116,46348548,48834819,42387681,47398149,52533761,52726946,39992417,40153184,44254500,51559747,49524897,49365152,49725899,50628992,48578789,51746113,48313633,45398242,47324448,51619904,48793728,47747425,45331776].map unpackCycle)⟩
]
def catalog137 : List Entry := [
⟨19,2,2,25,13,([62574584129372145924557604896,38339583446734809669,1281035,1129039,34340,36134,43587712,45302052,50701796,52574497,43231362,47397092,50934053,52804802,40968385,40241312,50612642,52672003,41403456,51743040,50566625,46384449,48769408,49624320,46637219,48348577,45270113,47755523,47561093,45365571,48800069].map unpackCycle)⟩
]
def catalog138 : List Entry := [
⟨19,2,3,25,9,([62574584129372145924557604896,53269644971561,1391660,1651719,1255505,36133,38962,51724517,49854791,51653031,44639457,41003170,52829637,51417408,51759556,48645537,48497824,45168928,46250176,49644640,50925857,42119296,50478144,52925858,47715683,42536130,50705538,45366468,46347554,43495686,50607587,50734438].map unpackCycle)⟩
]
def catalog139 : List Entry := [
⟨19,2,3,24,14,([62574584129372145924557604896,1820732223161493469769,1311152,1608069,1356230,43506,36363,51589600,46709856,48794816,51657924,46384451,51812609,46418113,50540004,50729312,52832516,43496707,52532705,47792355,52604162,45555873,47565028,41200704,43424928,47360225,41363586,43137186,50410817,48764193,48546114].map unpackCycle)⟩
]
def catalog140 : List Entry := [
⟨19,2,4,26,0,([62574584129372145924557604896,1379878,1289484,1195425,1130962,32997,42096,48513154,44503298,47751492,51529985,51777826,44604544,51744960,48807174,43554048,47451362,48633920,48400769,50694624,47532416,45298784,48473475,45556931,52864486,41500865,49882469,52532513,50514273,44285025,49686689,47432069,50769386].map unpackCycle)⟩
]
def catalog141 : List Entry := [
⟨19,2,4,24,10,([62574584129372145924557604896,1132618680775914,1090952,1655086,1545607,1558730,35885,47360,46700673,49426625,49686982,50739558,46740674,50600228,46246016,50794849,52568385,51726564,50664898,44482786,48349345,50701536,51846306,51547361,45335843,52708773,49367136,43592965,45593888,39171136,51880352,43486466].map unpackCycle)⟩
]
def catalog142 : List Entry := [
⟨19,2,5,24,6,([62574584129372145924557604896,1218692144,1477925,1126854,1543424,1360242,1607822,41285,44525,48578978,47515936,44449856,52759714,49617250,51709024,46401760,50510176,48840896,39367808,50800039,48349441,52863431,47398049,52600163,46342501,51660995,42447076,46277859,45235425,46705953,49846401,52930084,52831425].map unpackCycle)⟩
]
def catalog143 : List Entry := [
⟨19,2,5,23,11,([62574584129372145924557604896,36541597941436967,1359915,1483075,1392801,1512552,1424519,42528,35346,51757153,48644225,41369793,47431937,50776416,52661633,49400097,48805219,51890371,46376032,52764133,47356992,52708740,51721346,51591525,47688073,49492128,45366566,46403938,42018944,48374946,44212416,43460802].map unpackCycle)⟩
]
def catalog144 : List Entry := [
⟨19,2,6,23,7,([62574584129372145924557604896,41916313134,1212802,1490248,1412402,1648868,1523875,1050767,34093,41361,46634305,39200865,51724675,46380358,44183840,48646401,52607298,49517921,52860449,50443393,42116323,50579552,49849539,47750498,47712480,52932006,50936169,50609444,51591458,48306304,45234432,51519680,49491202].map unpackCycle)⟩
]
def catalog145 : List Entry := [
⟨19,2,6,22,12,([62574584129372145924557604896,1378186536563576835,1294508,1392206,1416207,1452166,1587363,1095145,50626,41517,51745251,51877124,51789029,51592448,42288355,49360129,46413953,50612612,43399396,46249090,48447872,48343265,52738403,45124896,47424704,41495746,50697506,50768033,44643521,52962725,44255296,50661536].map unpackCycle)⟩
]
def catalog146 : List Entry := [
⟨19,3,0,27,8,([62574584129372145924557604896,1480700894276,34097,45586,38344,39362657,51620003,44611811,41305217,51748130,51879072,52643237,50579813,50794720,52925825,52569250,52735395,45369665,47790434,50707873,48273760,41991296,43421888,47452544,49584192,49494338,47719814,48532866,50674946,50606563,48638147,50536772].map unpackCycle)⟩
]
def catalog147 : List Entry := [
⟨19,3,0,26,13,([62574584129372145924557604896,43181863575935361033,51243,35373,37167,51546625,49849570,46701698,48383298,45649186,51660864,39919745,38345824,45622468,50931108,48541921,46312737,49650849,44222561,47788289,52927910,41361568,48834947,48644522,46635328,47463587,49614176,47680704,50605477,50539968,48769286].map unpackCycle)⟩
]
def catalog148 : List Entry := [
⟨19,3,1,26,9,([62574584129372145924557604896,55461298612655,1155622,40098,45609,34828,52627713,52697602,47728930,49695042,45533314,51812802,52795779,52673893,45366465,45389952,50604224,49628515,44510436,51881476,49320192,49455492,43136224,47462789,48771392,47228000,51626144,47486275,41238625,48350369,51846529,41203875].map unpackCycle)⟩
]
def catalog149 : List Entry := [
⟨19,3,1,25,14,([62574584129372145924557604896,1328498248557305907370,1509648,34150,43424,40337,52764162,44452067,44239073,52898273,50661665,52938056,49596834,45695138,52638948,41259072,47495397,49725828,46412929,47555745,50472323,50644064,48611524,51586145,51558660,48643329,51746176,48348320,45192448,49651904,42514627].map unpackCycle)⟩
]
def catalog150 : List Entry := [
⟨19,3,2,27,0,([62574584129372145924557604896,1220168,1127942,43121,34091,47116,51759397,50927973,52773253,52831746,52866564,52904033,49876322,50608480,50563457,46701924,45592904,41290913,49717638,48413953,47360193,49612960,49389697,44090624,40110208,51881376,49526084,41039043,37012544,48372002,43460832,48448931,51846436].map unpackCycle)⟩
]
def catalog151 : List Entry := [
⟨19,3,2,25,10,([62574584129372145924557604896,1522281514798290,1477061,1148305,48428,37186,38439,50414784,46676162,50540996,37960768,46471428,51522753,43201665,46731552,41296034,50632067,45565218,52727042,51750344,45626663,45598016,51817632,48467297,48840867,48565664,50666977,42289376,52865507,47466657,52933857,44219649].map unpackCycle)⟩
]
def catalog152 : List Entry := [
⟨19,3,3,25,6,([62574584129372145924557604896,1449607209,1605959,1480163,1313356,37387,35121,39980,40971360,45333792,45524197,47434081,49658084,48546019,49851648,49882274,49685601,47683876,51723521,48399488,52577729,44156097,50775200,42512547,50506115,52701379,52771077,47452224,46216384,44572866,50540994,46680260,48837956].map unpackCycle)⟩
]
def catalog153 : List Entry := [
⟨19,3,3,24,11,([62574584129372145924557604896,56625090892477647,1158288,1051173,1316330,45318,51236,40241,49844480,51657856,51821953,49661315,46613600,40413281,49515777,47267104,43103393,47329601,50607457,45681856,48375971,50538720,41339076,45626662,39330946,43366594,45365541,48777474,52895074,44504290,50678146,52674949].map unpackCycle)⟩
]
def catalog154 : List Entry := [
⟨19,3,4,24,7,([62574584129372145924557604896,34478301543,1585194,1230991,1358019,1058157,45330,40417,35142,49489122,43068609,52929958,51694086,50707849,45229217,46710022,45650112,49628416,49727843,51850400,52676002,51546561,37797952,52765089,50448832,42412129,46207296,50803013,46371075,41427107,47420804,48474531,50763204].map unpackCycle)⟩
]
def catalog155 : List Entry := [
⟨19,3,4,23,12,([62574584129372145924557604896,1491059896278520395,1164737,1294496,1411366,1152328,46624,45647,33931,49714465,47299745,52739429,51754213,51880098,48603525,49515872,49497348,50699552,52864551,47462692,47531398,51523809,52536833,44124417,46614721,50931940,46676194,46246016,40188034,42025056,39958592,48447808].map unpackCycle)⟩
]
def catalog156 : List Entry := [
⟨19,3,5,23,8,([62574584129372145924557604896,1412183606658,1065007,1188430,1452449,1223751,1359281,36296,32902,51402,47785315,52802855,52573411,50927010,52931714,52838753,51749286,47714592,45556896,41428161,43392129,51526753,46636356,41365600,48762177,42503329,46350597,46415168,51560770,42285250,51878144,48413760,48801954].map unpackCycle)⟩
]
def catalog157 : List Entry := [
⟨19,3,5,22,13,([62574584129372145924557604896,56900134109941400716,1325248,1226065,1186304,1486401,1216041,41035,42375,48530,52730404,43436227,52957474,52897285,52695459,43032672,50607297,44577030,49725798,48766370,47751488,40249474,49550788,45263076,44150946,49625472,46210209,39306304,49651139,51850337,45137120,51611072].map unpackCycle)⟩
]
def catalog158 : List Entry := [
⟨19,3,6,22,9,([62574584129372145924557604896,55459144181968,1545224,1164524,1282369,1230924,1513609,1575981,44047,41393,37376,47420771,47394052,52866596,39238786,48466336,45234337,48771201,50706693,50612583,51554818,50628801,48800931,46606400,46631169,51716486,43489539,52769313,43403456,49387809,44550371,41207904,51879232].map unpackCycle)⟩
]
def catalog159 : List Entry := [
⟨19,3,6,21,14,([62574584129372145924557604896,1344543027780738100528,1460647,1424557,1548460,1245508,1345027,1123886,39982,46598,32847,39265410,50802981,48839968,47499424,50570434,50673920,48602275,45621573,46680288,38348896,52708578,52791681,47269025,49726791,51744995,45364550,45200513,40418401,46276803,49492225,51784164].map unpackCycle)⟩
]
def catalog160 : List Entry := [
⟨20,0,0,32,0,([2041959551668366052728347234368,42514497,51710433,51625218,50833634,45326498,43076833,52674978,46209345,53878209,40279169,44469472,50664865,45727905,51563844,53946662,48679235,50449824,47500548,45659395,53978628,50605510,46673091,48417024,52830660,48842121,49497381,46503104,49680672,52637856,45598816,51494016,43592835].map unpackCycle)⟩
]
def catalog161 : List Entry := [
⟨20,0,0,30,10,([2041959551668366052728347234368,1314167866867817,49588675,44677409,51712449,51844419,50678208,44480770,44538976,45554819,53724739,46703811,42054881,41174144,47499490,46383392,51760418,38056001,52573728,49464514,42305696,53617218,49680736,50711012,47781056,53692805,50613669,53887393,50969953,40280225,49491329,50831750].map unpackCycle)⟩
]
def catalog162 : List Entry := [
⟨20,0,0,29,15,([2041959551668366052728347234368,41958428156004275585547,47299872,52864192,49620064,46451008,44153121,48309408,53946889,45566176,51820672,48799046,51713473,47462626,52809026,52573411,46713027,52828709,53580322,42511588,50763011,47816065,50543841,42188929,50736322,40022081,49652100,53741729,49812833,49910114,54010341].map unpackCycle)⟩
]
def catalog163 : List Entry := [
⟨20,0,1,30,6,([2041959551668366052728347234368,1444399214,1197066,53856705,48581728,43469952,48680228,48516290,49913286,53656098,49827200,40221856,45497568,47329536,52702720,49385826,42438882,52674820,42385537,49627529,45654243,51778819,52829541,50531713,50502018,44155170,47400227,52993442,41227329,51553697,44484902,44610721,43337921].map unpackCycle)⟩
]
def catalog164 : List Entry := [
⟨20,0,1,29,11,([2041959551668366052728347234368,56592248065765519,1612865,44254337,51723456,52999492,44156192,51759426,51780933,53819944,47720742,52640160,52890818,53922182,48316609,48547936,48416996,53943717,49362048,45166752,42093792,43425954,53784834,47288609,50828644,46245025,50642145,49398113,53841153,53977315,50740583,50966888].map unpackCycle)⟩
]
def catalog165 : List Entry := [
⟨20,0,2,29,7,([2041959551668366052728347234368,50552030625,1513864,1065315,45265985,51742881,53647906,48413890,44118176,43172098,44641541,40976577,48601409,50572673,45712672,42576001,45590820,54012326,53946921,50732355,40157312,49821129,47499459,43404419,47824260,53720323,49531296,46731520,48383363,52924643,51978723,52905184,51649984].map unpackCycle)⟩
]
def catalog166 : List Entry := [
⟨20,0,2,28,12,([2041959551668366052728347234368,1773756396760305931,1573452,1125482,51492992,48566368,53000548,51591460,49887460,48664962,47300737,53944547,52872483,49628547,42505411,51453409,49498336,46640353,42436800,50832711,53719398,46451014,46319968,45723905,44570913,53758017,45626629,50596001,50967842,47533216,44220704,53777826].map unpackCycle)⟩
]
def catalog167 : List Entry := [
⟨20,0,3,28,8,([2041959551668366052728347234368,1729985987630,1580041,1445188,1509645,51847264,48340224,48481540,51558691,45567107,53819587,49431971,51973634,45658340,44606593,52573504,45367424,49565088,46418112,50372768,53854535,53882081,47417697,53980354,50963878,52871655,50743589,49681826,49449345,44249378,40355905,52765893,43493537].map unpackCycle)⟩
]
def catalog168 : List Entry := [
⟨20,0,3,27,13,([2041959551668366052728347234368,40976334989128472068,1409447,1343938,1088071,41526400,54009380,48872676,48472193,49424611,47329506,52571587,53918019,53754145,50679171,53841090,47754499,44475488,48810405,52894018,49629478,46732609,52794560,47399265,51687782,51559778,50631938,50766304,46631072,51429632,42512545,49819713].map unpackCycle)⟩
]
def catalog169 : List Entry := [
⟨20,0,4,27,9,([2041959551668366052728347234368,43372777680420,1647074,1058182,1681570,1324321,50473250,51691842,48535970,41461954,46708994,51588161,51562816,51649859,49890730,43595973,52645155,40346753,47431875,41497731,48384387,52804704,53920003,47656197,48858528,48418017,50962560,49918208,53850596,46667108,46185632,45628640,45330593].map unpackCycle)⟩
]
def catalog170 : List Entry := [
⟨20,0,4,26,14,([2041959551668366052728347234368,1815167358695561629131,1224905,1450035,1065032,1358884,50829377,46681281,43522209,48415137,45621473,50571459,51451201,40312992,47782245,49465698,53659042,48680162,46380322,49916328,47324515,53757155,43628768,53846596,46502147,45598816,49426723,51789123,46744704,52771369,51712448,52897088].map unpackCycle)⟩
]
def catalog171 : List Entry := [
⟨20,0,5,28,0,([2041959551668366052728347234368,1556652,1517771,1151218,1101101,1122309,49878372,49662149,52892932,51980709,39110721,45716801,52857184,45500679,49392897,50709960,51658052,46412929,43142403,50475297,50641024,51681729,41366721,47753504,48872738,51580352,51793315,51625154,49361088,53690755,46377056,44578016,54004962,50580802].map unpackCycle)⟩
]
def catalog172 : List Entry := [
⟨20,0,5,26,10,([2041959551668366052728347234368,1591615324165459,1120752,1191985,1508722,1450355,1520778,53940481,41176193,50608356,49432835,50766305,47751233,39888000,54013059,44354721,53978534,53717410,49614240,52860386,50678247,50740579,44253474,50513216,52729952,43403461,48547042,51975522,41289888,48340320,51588483,51845504,48612741].map unpackCycle)⟩
]
def catalog173 : List Entry := [
⟨20,0,5,25,15,([2041959551668366052728347234368,58276122142095143115276,1540389,1646189,1245577,1097962,1322061,45726945,49650753,49393026,49682788,49819078,45265120,46415137,46768356,46741731,47432961,48272640,51978369,54010306,40482978,52738594,50515234,53811779,52771237,52569504,43336899,51812512,51691845,50480224,44469376,50762051].map unpackCycle)⟩
]
def catalog174 : List Entry := [
⟨20,0,6,26,6,([2041959551668366052728347234368,1083231435,1613970,1588396,1281474,1376677,1120781,1461519,52595200,42486944,51560576,43527429,50441377,49627360,48515269,46400704,48668768,45162721,48613761,49655873,47426689,51760610,51846465,52673826,53724482,49421699,52926787,46451012,47790409,53818921,53621955,51780036,51586179,47823139].map unpackCycle)⟩
]
def catalog175 : List Entry := [
⟨20,0,6,25,11,([2041959551668366052728347234368,44518142447827075,1458342,1411464,1198496,1672712,1378727,1348975,49811682,49529124,50958594,47721860,50441440,45302084,41305217,45718785,48482656,51755073,46762273,51451264,52831426,46648611,48450977,39963809,49620390,52738374,52905152,44480672,51978691,42513504,51726821,44217603,52601315].map unpackCycle)⟩
]
def catalog176 : List Entry := [
⟨20,0,7,25,7,([2041959551668366052728347234368,47759507782,1181097,1161458,1646769,1461666,1379335,1322064,1349646,52831552,46287136,49883264,51464608,42420384,46516421,46401857,47531395,50732453,48567586,49630370,42383521,49595749,51822881,51858723,47397220,48383169,49562849,45304897,53975553,41389250,53624323,42572931,45727971,50699524].map unpackCycle)⟩
]
def catalog177 : List Entry := [
⟨20,0,7,24,12,([2041959551668366052728347234368,1676907491281372774,1187171,1122317,1453222,1581475,1295694,1195625,1247808,52865318,51979686,44252451,52773059,44182721,45686082,44665120,52897316,51562755,48407939,51813472,49401249,47656196,45626528,51760257,50376160,48514113,48382336,40939648,50580930,49827079,49459426,42355873,46637218].map unpackCycle)⟩
]
def catalog178 : List Entry := [
⟨20,1,0,30,7,([2041959551668366052728347234368,54201321760,38161,51726752,44217600,47752519,47500614,50968010,50762049,52727106,47290657,39330944,43402437,50832832,41042112,45625440,49388928,51846659,51462401,53724515,52990211,48515203,41498753,53976420,48603362,48446849,48865669,49547617,53875170,52828517,40473665,53853345,46516418].map unpackCycle)⟩
]
def catalog179 : List Entry := [
⟨20,1,0,29,12,([2041959551668366052728347234368,1592571210780253739,43469,48800962,51591458,51717505,49694121,51482912,51661093,52990338,52645155,52825280,46668096,46773445,47787201,47427842,49883298,47335584,42420448,45266016,50766304,48417920,50599396,49627297,53744067,53842241,48867393,54013383,44281091,45194497,50445537,45596898].map unpackCycle)⟩
]
def catalog180 : List Entry := [
⟨20,1,1,29,8,([2041959551668366052728347234368,1566628685894,1322496,40338,46513410,49684898,42183745,53756130,43557026,51623426,52695490,48499937,51518945,51760352,51846467,46713185,47749476,47298912,52860259,47663393,48543040,37797984,44504257,53942853,52761888,40355971,40189088,49430912,44584228,53814660,49584515,53985571,50548101].map unpackCycle)⟩
]
def catalog181 : List Entry := [
⟨20,1,1,28,13,([2041959551668366052728347234368,49655986364478862609,1188975,52645,47486017,51808545,46449825,51586370,53000480,53787842,50645474,52577666,50596289,51610752,51721731,53887457,45618433,54008228,47431811,47782048,46319876,45500741,49684933,44150976,52668611,48835811,42576992,53685507,45551840,45600068,49552832,53946855].map unpackCycle)⟩
]
def catalog182 : List Entry := [
⟨20,1,2,28,9,([2041959551668366052728347234368,37423535404038,1511922,1163499,42090,51588608,51745985,45237408,49694155,51982690,46253280,48579872,52797536,46452065,42404992,49401152,52670659,47402211,52642180,46774434,48548166,44538149,53659905,52860386,43521282,50830786,49919425,53755172,54015298,43419873,50598209,47455361,50666916].map unpackCycle)⟩
]
def catalog183 : List Entry := [
⟨20,1,2,27,14,([2041959551668366052728347234368,1192159725013129871526,1290507,1490990,33189,53687425,47818945,49624289,51492097,43435169,47793346,46635361,46769347,53942661,52642117,53724483,53855618,53754404,51661184,46446916,45498661,44644514,43488512,52668707,49549602,52927746,45596931,49421408,52803808,50696642,48349312,50563424].map unpackCycle)⟩
]
def catalog184 : List Entry := [
⟨20,1,3,29,0,([2041959551668366052728347234368,1147372,1475790,1188402,52522,48792864,48547137,51487872,51586468,51625250,51790117,46451012,45659364,47529091,53908932,42385537,47790400,47387970,50666947,44249315,48499906,53947971,50695649,50580966,40938688,53692642,45596935,50398368,50966885,53846501,49885442,46189824,52595040,52696450].map unpackCycle)⟩
]
def catalog185 : List Entry := [
⟨20,1,3,27,10,([2041959551668366052728347234368,1604744805423648,1358083,1228178,1412238,51208,49890755,48679008,44644547,47401187,53941635,51620355,48575751,48318817,44353664,51723492,47435076,47748418,50758880,47498597,51780962,51644577,46209184,49365184,53686562,45286688,53975333,50646277,53853476,53887233,50827649,49556609,50704644].map unpackCycle)⟩
]
def catalog186 : List Entry := [
⟨20,1,3,26,15,([2041959551668366052728347234368,46750152265345540626513,1097297,1324480,1544198,34990,51845541,47749281,51524928,47498336,46702949,45656224,52601344,49463680,43200736,52862310,47818978,41042115,44584129,50575683,52734439,49662274,50405601,46645538,46415137,49915011,52705571,48352513,46288227,53889153,45566017,53940578].map unpackCycle)⟩
]
def catalog187 : List Entry := [
⟨20,1,4,27,6,([2041959551668366052728347234368,1596230888,1583147,1610341,1644558,1444167,46184,37989472,52531552,46516547,51755203,53846467,50445666,44248224,52570562,48417028,51983815,49531268,47823140,48805089,50464160,43419872,53723558,47531205,51685856,46696704,53810433,51662337,46416165,50734565,50842918,49481889,40258625,46631201].map unpackCycle)⟩
]
def catalog188 : List Entry := [
⟨20,1,4,26,11,([2041959551668366052728347234368,37233295241684077,1655818,1544467,1513874,1361098,44036,52641123,49884357,52694496,49596577,42436800,44544261,52863330,52666884,47367426,50510081,43207842,48312480,51812866,45616321,54015298,50640096,50677095,48614689,47812896,46708832,47654276,53873889,46377089,51514689,53943843,48581860].map unpackCycle)⟩
]
def catalog189 : List Entry := [
⟨20,1,5,26,7,([2041959551668366052728347234368,39777289359,1291372,1575115,1681423,1354317,1458408,42436,52736487,51792361,49496353,49617186,50826528,52706659,46353701,50481347,46516386,52514176,50958721,47715521,44572737,53910049,40324192,45716737,41263233,42572931,51745091,45266048,45550818,48416066,51620000,51657122,47528160,48805120].map unpackCycle)⟩
]
def catalog190 : List Entry := [
⟨20,1,5,25,12,([2041959551668366052728347234368,1739587419199967475,1260811,1446181,1165549,1682945,1063080,43110,45332801,48867553,49658145,42408097,47646913,48797987,46353537,52743590,43434176,53978434,53880357,53753379,47532389,47781188,50674850,47269216,51527840,46744834,45499618,52695522,49877347,46369920,50740448,49815648,50569603].map unpackCycle)⟩
]
def catalog191 : List Entry := [
⟨20,1,6,25,8,([2041959551668366052728347234368,1253407195719,1442889,1226272,1560067,1415682,1677870,1281608,43053,49498560,49526978,47645888,48535970,48408771,49885381,48613796,52737250,51975554,41240704,44111136,53906690,50766176,46638176,49817889,46415203,51679555,53788803,53822852,50732389,53882375,50611425,51519649,42577025,53658977].map unpackCycle)⟩
]
def catalog192 : List Entry := [
⟨20,1,6,24,13,([2041959551668366052728347234368,57142002001211047233,1197159,1674607,1316043,1446919,1360210,1672333,41038,39956608,46665824,50540803,49696195,50377056,52839843,47484224,48611584,51843552,54009092,50510146,52704580,45332772,48839937,53757254,49597765,53717282,53855525,43205857,45171873,52794786,49525953,47782977,49498274].map unpackCycle)⟩
]
def catalog193 : List Entry := [
⟨20,1,7,24,9,([2041959551668366052728347234368,50628120644200,1573289,1295760,1087813,1390596,1129638,1483107,1460531,50317,47825058,50763010,53818821,51562913,51590370,46310722,44575904,52774178,42514497,51977539,52899360,44550273,48449796,53939713,46446817,45717793,43499712,43134147,53715460,49651078,45485312,46415072,49680480,53973219].map unpackCycle)⟩
]
def catalog194 : List Entry := [
⟨20,1,7,23,14,([2041959551668366052728347234368,1785889007544797533766,1686632,1459463,1425455,1640999,1199433,1063525,1191021,39215,49827204,49692800,42445028,52927940,49463522,51512544,53710338,53845409,50646112,46416195,52874435,51979715,52801824,44642496,45566209,45267200,46309441,47662440,51714497,44117185,40282274,47367458,43435205].map unpackCycle)⟩
]
def catalog195 : List Entry := [
⟨20,2,0,29,9,([2041959551668366052728347234368,43417163085889,46664,38929,52996519,51822919,48680163,47258753,47292640,50611655,51748226,51688579,44217539,46698816,51559745,50448706,53811587,50740320,45486371,39198848,52823296,48382304,49433888,52571394,42413253,49564833,49827170,53548545,43174082,50645478,48863521,45267137,49662409].map unpackCycle)⟩
]
def catalog196 : List Entry := [
⟨20,2,0,28,14,([2041959551668366052728347234368,1704676089041228562609,34195,37099,46449888,51781120,49618176,48466240,52774311,47533281,38090848,52577472,45500704,51983491,51747137,52603394,51646850,52932867,53856708,40255617,49423555,50533763,43101249,53589186,50960865,45626625,48545953,47369506,49559909,42580130,49919426,43494661].map unpackCycle)⟩
]
def catalog197 : List Entry := [
⟨20,2,1,30,0,([2041959551668366052728347234368,1259081,45572,50280,47419681,46445697,43337859,49595716,51525922,53818628,47361152,48680229,43529312,47750466,51580224,51550529,49661386,52998304,50664931,48351393,48467328,53954915,48603298,49494273,50515137,53844033,45500641,50841792,50541026,49547488,52698466,45632768,53976450,53879303].map unpackCycle)⟩
]
def catalog198 : List Entry := [
⟨20,2,1,28,10,([2041959551668366052728347234368,1167138682452392,1067116,48363,50602,46773541,53843361,53720645,51546528,39007328,53622275,53744962,49461568,50843072,50964969,42477792,45197504,43591808,44338305,50564578,49548737,51985603,50704868,50729185,52568418,51661156,48836871,43206882,40312897,51779937,46220577,48612546,51848583].map unpackCycle)⟩
]
def catalog199 : List Entry := [
⟨20,2,1,27,15,([2041959551668366052728347234368,52259753412989062094405,1343823,47155,39433,53000384,44517570,52705570,48613762,48679203,48481573,52766115,52932900,51465505,41305250,49431810,40190017,51709152,45659459,46353732,44285125,53718211,46773475,46669057,46501984,49389696,47318176,49922465,50828641,50482432,50707717,53846437].map unpackCycle)⟩
]
def catalog200 : List Entry := [
⟨20,2,2,28,6,([2041959551668366052728347234368,1186415689,1219056,1474962,40257,52328,53677570,47729987,52642179,44571744,50466273,51714499,50595008,51757350,53844385,51779649,46773537,48864609,39201921,53784804,49911138,52797826,45588608,51625348,47332674,52929860,48678180,49461536,52729376,52994469,41494688,48305408,42547426,47528199].map unpackCycle)⟩
]
def catalog201 : List Entry := [
⟨20,2,2,27,11,([2041959551668366052728347234368,51337314872371689,1132718,1656044,37355,42195,44580096,49913984,52927840,40975520,48446848,49389793,47466688,51647776,42014881,48509121,51588161,47385985,53811713,43528321,46514338,53855621,50966818,47434085,47748418,53618210,50580932,50761955,45555011,52905289,52771107,48670851,51530147].map unpackCycle)⟩
]
def catalog202 : List Entry := [
⟨20,2,3,27,7,([2041959551668366052728347234368,47616332357,1389763,1318432,1344001,38510,52643,49922469,53821602,53679425,42577057,53777668,53887463,49628320,50700774,52930056,50572771,49682785,50476290,45232387,51981768,45650144,40177760,44106880,48375168,52771232,41231553,51677569,48833953,51591459,52825314,52872583,48351426,51846562].map unpackCycle)⟩
]
def catalog203 : List Entry := [
⟨20,2,3,26,12,([2041959551668366052728347234368,1773759178109977888,1675718,1550467,1575347,47464,45129,53752162,46276673,53888257,46382336,46309603,53981379,45334787,49663204,41241762,49597890,52673058,40942784,45287744,50711008,51559940,47754368,39011424,52987328,44606593,47335585,50677953,47716643,50645443,52860227,47654214,48575781].map unpackCycle)⟩
]
def catalog204 : List Entry := [
⟨20,2,4,26,8,([2041959551668366052728347234368,1530456968463,1508787,1362058,1121318,1409555,46630,51584,52806022,50539905,45232417,46407011,46768482,42119396,50834888,42025089,52704775,42501280,53788993,49910849,53810660,53679394,53720195,51562948,47364387,38059104,43198688,51688903,52772067,48810410,47267008,51485122,49875264,51711424].map unpackCycle)⟩
]
def catalog205 : List Entry := [
⟨20,2,4,25,13,([2041959551668366052728347234368,42950238707595496737,1409474,1651242,1188877,1091667,37360,51560,46637185,45232385,49655873,50734273,49355136,46316835,47824097,51454401,52930978,50611490,41176226,42378400,50645413,47654214,50699683,50679142,50968768,53679459,44289155,41044163,52899363,53000288,52672837,51558528,44188896].map unpackCycle)⟩
]
def catalog206 : List Entry := [
⟨20,2,5,25,9,([2041959551668366052728347234368,56401748099277,1323553,1292419,1119599,1517707,1674639,49157,43433,49819012,46219393,46675072,54010084,51622180,52827396,53877249,50666979,49466593,49558752,52710759,53689666,44645665,48867489,40214593,47368545,43173120,42407107,45160768,48448835,51976483,52905315,51459168,48679202,48547232].map unpackCycle)⟩
]
def catalog207 : List Entry := [
⟨20,2,5,24,14,([2041959551668366052728347234368,1665478760378863272133,1674247,1328432,1214698,1446155,1478225,38927,52398,50503908,49529221,46378144,51628325,41339041,46708963,52823552,52710786,52896134,45694208,45626625,44567810,49827170,51744194,53619906,48662816,51525952,53913030,47228032,51590465,51723395,53775553,49391745,44678438].map unpackCycle)⟩
]
def catalog208 : List Entry := [
⟨20,2,6,26,0,([2041959551668366052728347234368,1649184,1318373,1448019,1577419,1156141,1542372,41571,46254,47498500,51816740,47812930,47466624,46279938,41980000,50776552,52830658,47434022,45693218,51497122,46713027,51593281,51753253,48799104,43495584,50646471,48578945,48441571,44149985,50445632,53810529,45305056,49808576,53853381,49922209].map unpackCycle)⟩
]
def catalog209 : List Entry := [
⟨20,2,6,24,10,([2041959551668366052728347234368,1355256949711214,1638500,1094794,1548745,1449071,1645925,1350064,34867,33322,47419747,42051809,52698659,48480643,53722627,43626691,42338528,46514436,50464128,48836900,53912100,50679045,48872576,51760321,50408929,48798049,45696288,43435169,47528096,48679202,47359298,49629376,52926626,49457346].map unpackCycle)⟩
]
def catalog210 : List Entry := [
⟨20,2,6,23,15,([2041959551668366052728347234368,43774127332225840617962,1089966,1179949,1578187,1124584,1094131,1183177,35378,33354,52907334,48578754,48444740,48516288,53655778,44144929,53921097,40248385,47730018,53625123,49583490,51693989,50443489,47234208,51497121,45260929,49877347,46385411,46416100,51790308,49562976,42319072,51621248].map unpackCycle)⟩
]
def catalog211 : List Entry := [
⟨20,2,7,24,6,([2041959551668366052728347234368,1389495557,1507718,1392147,1164658,1095751,1187400,1064131,1119600,34412,42538,50370880,44570785,51415232,45304097,49912225,52992288,47532192,45164672,42412256,47748419,51844514,50776453,53955045,52574498,51656135,53910914,53785124,49663234,53718467,46506211,49582435,43528323,50576643,50606564].map unpackCycle)⟩
]
def catalog212 : List Entry := [
⟨20,2,7,23,11,([2041959551668366052728347234368,48843762995332302,1640997,1482768,1390735,1543538,1222145,1678410,1481088,50450,38406,49498533,39931040,43199650,48863557,49681666,52741315,47818114,50969954,53753921,50744680,46415139,49810689,49520768,46285153,43335904,45660452,52895072,51792192,48284768,47648065,41235585,41337987,52675908].map unpackCycle)⟩
]
def catalog213 : List Entry := [
⟨20,3,0,29,6,([2041959551668366052728347234368,1410575365,36048,41553,35433,51746978,45270209,39426113,51811617,54007265,48410881,52803845,46517377,50700705,50598242,53886307,49565090,51775744,48864515,44678370,52828610,51848579,48677252,46384256,52898345,49814976,50637284,50665760,52641059,40279136,44634336,44475523,52923808,47783236].map unpackCycle)⟩
]
def catalog214 : List Entry := [
⟨20,3,0,28,11,([2041959551668366052728347234368,50948330227182048,36043,52748,38191,49914241,49563011,46640386,49885543,49426658,50829701,46448896,50706695,45686913,42118275,45653088,48483682,52573408,50470208,43109504,51679680,40372384,52990275,50776515,51582371,50677921,47499458,53651746,51816513,48416065,53786817,47814945,47664454].map unpackCycle)⟩
]
def catalog215 : List Entry := [
⟨20,3,1,28,7,([2041959551668366052728347234368,42422322216,1448403,51205,46218,44035,48382208,50831488,49415360,51518784,43135200,47459712,52705636,51661955,45658370,52827395,52933131,46438753,50442305,53853411,50506978,51629574,49627553,43562209,51977669,47662403,53922113,48826529,48548034,49490371,43324611,47402306,53978533,53777890].map unpackCycle)⟩
]
def catalog216 : List Entry := [
⟨20,3,1,27,12,([2041959551668366052728347234368,1343323295398304833,1679876,39311,48650,46664,50761186,50509123,50377856,47497408,47432038,47825282,38869088,44256546,44210464,52734406,44647617,51727849,44284196,49325440,52514016,51559680,53955051,52575459,46732643,53649859,51514626,48410978,53875041,48612612,48804065,46406785,51621121].map unpackCycle)⟩
]
def catalog217 : List Entry := [
⟨20,3,2,27,8,([2041959551668366052728347234368,1283190172073,1290340,1263886,48499,33318,43047,47230176,45352224,51981505,48802945,53587329,48611712,50824352,49529088,52543616,44637280,51792327,52579554,51813636,49886660,44222756,47730052,50540802,46317858,43400451,48865701,49628421,49588675,39961762,53647842,47814979,51681698,48549186].map unpackCycle)⟩
]
def catalog218 : List Entry := [
⟨20,3,2,26,13,([2041959551668366052728347234368,54624550801340670378,1218578,1526855,48296,33994,51633,49433761,47823937,48446689,43486337,50841953,49661056,51596673,53720259,45721894,52743428,50546916,51622082,44602660,51843488,45499655,41006240,47717698,48670085,42320034,50664800,50608482,46664994,43460704,48318784,46254336,48836867].map unpackCycle)⟩
]
def catalog219 : List Entry := [
⟨20,3,3,26,9,([2041959551668366052728347234368,54062099208804,1125833,1377767,1414528,39954,52301,43215,46513314,46648481,49550786,50832709,49387680,49878308,42476738,51687938,44124448,43621441,46347555,42354880,51780966,50711940,50371008,47720544,50964935,51980416,51759530,53594561,45369473,48664931,48865508,51847299,51809505,47432961].map unpackCycle)⟩
]
def catalog220 : List Entry := [
⟨20,3,3,25,14,([2041959551668366052728347234368,1602741679791665094895,1592612,1448359,1556739,46414,50354,37217,49909985,53845313,48483489,40482881,50679201,46311713,49696005,49617058,47366370,45301029,49562948,49876288,42026208,41492611,52797892,51814788,48837760,52738242,48801187,51593632,50742626,46212288,45500611,45622368,50442528].map unpackCycle)⟩
]
def catalog221 : List Entry := [
⟨20,3,4,27,0,([2041959551668366052728347234368,1425731,1192529,1094926,1547337,49765,38926,33994,50416897,46669889,53625057,49820801,43522209,51646817,50442496,53882115,45726981,46647559,46349666,51779042,46436576,49428832,38091872,52563488,52636899,51759431,47434947,48482595,51727654,48837826,52602178,47823010,51689893,43428000,47757632].map unpackCycle)⟩
]
def catalog222 : List Entry := [
⟨20,3,4,25,10,([2041959551668366052728347234368,1458417518845299,1311203,1198281,1678860,1443023,43584,49506,36977,52839650,52997511,46254432,48833922,52703429,46312708,47791462,45565123,51424384,43550912,48514374,50548160,41040032,47429728,48565473,43490562,43103297,53558529,50449889,43332869,53913096,47332513,44584065,50763076,53820933].map unpackCycle)⟩
]
def catalog223 : List Entry := [
⟨20,3,4,24,15,([2041959551668366052728347234368,58276989163285533243430,1056266,1324140,1542314,1153040,41553,44068,52685,51816896,47236224,51712418,48799142,51790249,51558627,48373059,43468931,50706692,53823780,44337377,43198529,43517184,50963842,42183874,53742946,52797927,45596933,49496225,49907072,45488288,52608096,53886531,53692805].map unpackCycle)⟩
]
def catalog224 : List Entry := [
⟨20,3,5,25,6,([2041959551668366052728347234368,1349529707,1583279,1127470,1678916,1125585,1457481,33189,47715,50313,48797060,45658340,51655015,51820771,51722592,51980513,50574660,42089698,44151936,44240001,45721665,52804704,50697664,49887488,43594944,53913030,52704771,43203843,52642053,49367425,42570945,40255650,46775586,50416929,54011041].map unpackCycle)⟩
]
def catalog225 : List Entry := [
⟨20,3,5,24,11,([2041959551668366052728347234368,52967882388704458,1575305,1291346,1414723,1396128,1425676,42127,47655,38502,53583330,45599970,46681447,46761184,45567264,49814656,49552707,40349792,52925952,51589280,46705924,46738561,50764129,48447619,50663843,48384194,42050753,44507201,51814562,52734504,47515937,51688609,48679237,51984677].map unpackCycle)⟩
]
def catalog226 : List Entry := [
⟨20,3,6,24,7,([2041959551668366052728347234368,51979592064,1119815,1511978,1246345,1158642,1513481,1608065,41136,46314,44646,51780000,52992096,51824837,47360194,49496453,41466016,45655201,49399040,45272384,48613504,52833802,52895074,47653220,47499521,48870659,48308449,42447076,46285027,53880295,43100225,53612034,53973313,50629089,54017353].map unpackCycle)⟩
]
def catalog227 : List Entry := [
⟨20,3,6,23,12,([2041959551668366052728347234368,1235570845022493969,1518707,1638543,1678405,1358095,1611110,1379794,49165,48513,33059,49399232,51624096,44512480,46217408,45330688,48368865,52673731,50565379,47334787,47754630,46744869,51712289,53880388,50646372,52634949,52696258,49662373,40485025,45364546,49630626,44572737,50416897,53985633].map unpackCycle)⟩
]
def catalog228 : List Entry := [
⟨20,3,7,23,8,([2041959551668366052728347234368,1690578230354,1575947,1264780,1515757,1516883,1541196,1392899,1231273,33092,50530,39953,44516514,47753410,50768354,51647809,52764102,48350498,53654786,51779012,48273568,52899008,45269187,50633121,47809792,43103361,46681441,50580768,52739588,49423744,53987688,53879363,42446052,41299075,49531267].map unpackCycle)⟩
]
def catalog229 : List Entry := [
⟨20,3,7,22,13,([2041959551668366052728347234368,49113201484772117744,1460299,1325377,1296817,1191982,1316363,1120307,1057905,48332,36192,41186,45658177,51655170,51556577,52995459,46763264,44611746,43072673,48313504,48829635,44215427,50443393,49658273,45725990,52796870,41340096,50767174,53753159,44539008,52761088,53789156,52739332,52940296].map unpackCycle)⟩
]
def joined0 : List Entry := catalog1++catalog2
def joined1 : List Entry := catalog0++joined0
def joined2 : List Entry := catalog3++catalog4
def joined3 : List Entry := catalog5++catalog6
def joined4 : List Entry := joined2++joined3
def joined5 : List Entry := joined1++joined4
def joined6 : List Entry := catalog8++catalog9
def joined7 : List Entry := catalog7++joined6
def joined8 : List Entry := catalog10++catalog11
def joined9 : List Entry := catalog12++catalog13
def joined10 : List Entry := joined8++joined9
def joined11 : List Entry := joined7++joined10
def joined12 : List Entry := joined5++joined11
def joined13 : List Entry := catalog15++catalog16
def joined14 : List Entry := catalog14++joined13
def joined15 : List Entry := catalog17++catalog18
def joined16 : List Entry := catalog19++catalog20
def joined17 : List Entry := joined15++joined16
def joined18 : List Entry := joined14++joined17
def joined19 : List Entry := catalog22++catalog23
def joined20 : List Entry := catalog21++joined19
def joined21 : List Entry := catalog24++catalog25
def joined22 : List Entry := catalog26++catalog27
def joined23 : List Entry := joined21++joined22
def joined24 : List Entry := joined20++joined23
def joined25 : List Entry := joined18++joined24
def joined26 : List Entry := joined12++joined25
def joined27 : List Entry := catalog29++catalog30
def joined28 : List Entry := catalog28++joined27
def joined29 : List Entry := catalog31++catalog32
def joined30 : List Entry := catalog33++catalog34
def joined31 : List Entry := joined29++joined30
def joined32 : List Entry := joined28++joined31
def joined33 : List Entry := catalog36++catalog37
def joined34 : List Entry := catalog35++joined33
def joined35 : List Entry := catalog38++catalog39
def joined36 : List Entry := catalog40++catalog41
def joined37 : List Entry := joined35++joined36
def joined38 : List Entry := joined34++joined37
def joined39 : List Entry := joined32++joined38
def joined40 : List Entry := catalog43++catalog44
def joined41 : List Entry := catalog42++joined40
def joined42 : List Entry := catalog45++catalog46
def joined43 : List Entry := catalog47++catalog48
def joined44 : List Entry := joined42++joined43
def joined45 : List Entry := joined41++joined44
def joined46 : List Entry := catalog49++catalog50
def joined47 : List Entry := catalog51++catalog52
def joined48 : List Entry := joined46++joined47
def joined49 : List Entry := catalog53++catalog54
def joined50 : List Entry := catalog55++catalog56
def joined51 : List Entry := joined49++joined50
def joined52 : List Entry := joined48++joined51
def joined53 : List Entry := joined45++joined52
def joined54 : List Entry := joined39++joined53
def joined55 : List Entry := joined26++joined54
def joined56 : List Entry := catalog58++catalog59
def joined57 : List Entry := catalog57++joined56
def joined58 : List Entry := catalog60++catalog61
def joined59 : List Entry := catalog62++catalog63
def joined60 : List Entry := joined58++joined59
def joined61 : List Entry := joined57++joined60
def joined62 : List Entry := catalog65++catalog66
def joined63 : List Entry := catalog64++joined62
def joined64 : List Entry := catalog67++catalog68
def joined65 : List Entry := catalog69++catalog70
def joined66 : List Entry := joined64++joined65
def joined67 : List Entry := joined63++joined66
def joined68 : List Entry := joined61++joined67
def joined69 : List Entry := catalog72++catalog73
def joined70 : List Entry := catalog71++joined69
def joined71 : List Entry := catalog74++catalog75
def joined72 : List Entry := catalog76++catalog77
def joined73 : List Entry := joined71++joined72
def joined74 : List Entry := joined70++joined73
def joined75 : List Entry := catalog78++catalog79
def joined76 : List Entry := catalog80++catalog81
def joined77 : List Entry := joined75++joined76
def joined78 : List Entry := catalog82++catalog83
def joined79 : List Entry := catalog84++catalog85
def joined80 : List Entry := joined78++joined79
def joined81 : List Entry := joined77++joined80
def joined82 : List Entry := joined74++joined81
def joined83 : List Entry := joined68++joined82
def joined84 : List Entry := catalog87++catalog88
def joined85 : List Entry := catalog86++joined84
def joined86 : List Entry := catalog89++catalog90
def joined87 : List Entry := catalog91++catalog92
def joined88 : List Entry := joined86++joined87
def joined89 : List Entry := joined85++joined88
def joined90 : List Entry := catalog94++catalog95
def joined91 : List Entry := catalog93++joined90
def joined92 : List Entry := catalog96++catalog97
def joined93 : List Entry := catalog98++catalog99
def joined94 : List Entry := joined92++joined93
def joined95 : List Entry := joined91++joined94
def joined96 : List Entry := joined89++joined95
def joined97 : List Entry := catalog101++catalog102
def joined98 : List Entry := catalog100++joined97
def joined99 : List Entry := catalog103++catalog104
def joined100 : List Entry := catalog105++catalog106
def joined101 : List Entry := joined99++joined100
def joined102 : List Entry := joined98++joined101
def joined103 : List Entry := catalog107++catalog108
def joined104 : List Entry := catalog109++catalog110
def joined105 : List Entry := joined103++joined104
def joined106 : List Entry := catalog111++catalog112
def joined107 : List Entry := catalog113++catalog114
def joined108 : List Entry := joined106++joined107
def joined109 : List Entry := joined105++joined108
def joined110 : List Entry := joined102++joined109
def joined111 : List Entry := joined96++joined110
def joined112 : List Entry := joined83++joined111
def joined113 : List Entry := joined55++joined112
def joined114 : List Entry := catalog116++catalog117
def joined115 : List Entry := catalog115++joined114
def joined116 : List Entry := catalog118++catalog119
def joined117 : List Entry := catalog120++catalog121
def joined118 : List Entry := joined116++joined117
def joined119 : List Entry := joined115++joined118
def joined120 : List Entry := catalog123++catalog124
def joined121 : List Entry := catalog122++joined120
def joined122 : List Entry := catalog125++catalog126
def joined123 : List Entry := catalog127++catalog128
def joined124 : List Entry := joined122++joined123
def joined125 : List Entry := joined121++joined124
def joined126 : List Entry := joined119++joined125
def joined127 : List Entry := catalog130++catalog131
def joined128 : List Entry := catalog129++joined127
def joined129 : List Entry := catalog132++catalog133
def joined130 : List Entry := catalog134++catalog135
def joined131 : List Entry := joined129++joined130
def joined132 : List Entry := joined128++joined131
def joined133 : List Entry := catalog137++catalog138
def joined134 : List Entry := catalog136++joined133
def joined135 : List Entry := catalog139++catalog140
def joined136 : List Entry := catalog141++catalog142
def joined137 : List Entry := joined135++joined136
def joined138 : List Entry := joined134++joined137
def joined139 : List Entry := joined132++joined138
def joined140 : List Entry := joined126++joined139
def joined141 : List Entry := catalog144++catalog145
def joined142 : List Entry := catalog143++joined141
def joined143 : List Entry := catalog146++catalog147
def joined144 : List Entry := catalog148++catalog149
def joined145 : List Entry := joined143++joined144
def joined146 : List Entry := joined142++joined145
def joined147 : List Entry := catalog151++catalog152
def joined148 : List Entry := catalog150++joined147
def joined149 : List Entry := catalog153++catalog154
def joined150 : List Entry := catalog155++catalog156
def joined151 : List Entry := joined149++joined150
def joined152 : List Entry := joined148++joined151
def joined153 : List Entry := joined146++joined152
def joined154 : List Entry := catalog158++catalog159
def joined155 : List Entry := catalog157++joined154
def joined156 : List Entry := catalog160++catalog161
def joined157 : List Entry := catalog162++catalog163
def joined158 : List Entry := joined156++joined157
def joined159 : List Entry := joined155++joined158
def joined160 : List Entry := catalog164++catalog165
def joined161 : List Entry := catalog166++catalog167
def joined162 : List Entry := joined160++joined161
def joined163 : List Entry := catalog168++catalog169
def joined164 : List Entry := catalog170++catalog171
def joined165 : List Entry := joined163++joined164
def joined166 : List Entry := joined162++joined165
def joined167 : List Entry := joined159++joined166
def joined168 : List Entry := joined153++joined167
def joined169 : List Entry := joined140++joined168
def joined170 : List Entry := catalog173++catalog174
def joined171 : List Entry := catalog172++joined170
def joined172 : List Entry := catalog175++catalog176
def joined173 : List Entry := catalog177++catalog178
def joined174 : List Entry := joined172++joined173
def joined175 : List Entry := joined171++joined174
def joined176 : List Entry := catalog180++catalog181
def joined177 : List Entry := catalog179++joined176
def joined178 : List Entry := catalog182++catalog183
def joined179 : List Entry := catalog184++catalog185
def joined180 : List Entry := joined178++joined179
def joined181 : List Entry := joined177++joined180
def joined182 : List Entry := joined175++joined181
def joined183 : List Entry := catalog187++catalog188
def joined184 : List Entry := catalog186++joined183
def joined185 : List Entry := catalog189++catalog190
def joined186 : List Entry := catalog191++catalog192
def joined187 : List Entry := joined185++joined186
def joined188 : List Entry := joined184++joined187
def joined189 : List Entry := catalog193++catalog194
def joined190 : List Entry := catalog195++catalog196
def joined191 : List Entry := joined189++joined190
def joined192 : List Entry := catalog197++catalog198
def joined193 : List Entry := catalog199++catalog200
def joined194 : List Entry := joined192++joined193
def joined195 : List Entry := joined191++joined194
def joined196 : List Entry := joined188++joined195
def joined197 : List Entry := joined182++joined196
def joined198 : List Entry := catalog202++catalog203
def joined199 : List Entry := catalog201++joined198
def joined200 : List Entry := catalog204++catalog205
def joined201 : List Entry := catalog206++catalog207
def joined202 : List Entry := joined200++joined201
def joined203 : List Entry := joined199++joined202
def joined204 : List Entry := catalog209++catalog210
def joined205 : List Entry := catalog208++joined204
def joined206 : List Entry := catalog211++catalog212
def joined207 : List Entry := catalog213++catalog214
def joined208 : List Entry := joined206++joined207
def joined209 : List Entry := joined205++joined208
def joined210 : List Entry := joined203++joined209
def joined211 : List Entry := catalog216++catalog217
def joined212 : List Entry := catalog215++joined211
def joined213 : List Entry := catalog218++catalog219
def joined214 : List Entry := catalog220++catalog221
def joined215 : List Entry := joined213++joined214
def joined216 : List Entry := joined212++joined215
def joined217 : List Entry := catalog222++catalog223
def joined218 : List Entry := catalog224++catalog225
def joined219 : List Entry := joined217++joined218
def joined220 : List Entry := catalog226++catalog227
def joined221 : List Entry := catalog228++catalog229
def joined222 : List Entry := joined220++joined221
def joined223 : List Entry := joined219++joined222
def joined224 : List Entry := joined216++joined223
def joined225 : List Entry := joined210++joined224
def joined226 : List Entry := joined197++joined225
def joined227 : List Entry := joined169++joined226
def joined228 : List Entry := joined113++joined227
def catalog : List Entry := joined228
lemma append_checked (as bs : List Entry) (ha : as.all checkEntry=true)
    (hb : bs.all checkEntry=true) : (as++bs).all checkEntry=true := by
  rw [List.all_append,ha,hb]
  rfl
set_option maxRecDepth 12000 in
set_option maxHeartbeats 200000000 in
lemma catalog_ok : catalog.all checkEntry=true ∧ coverCheck catalog=true := by
  have verified0 : catalog0.all checkEntry=true := by decide +kernel
  have verified1 : catalog1.all checkEntry=true := by decide +kernel
  have verified2 : catalog2.all checkEntry=true := by decide +kernel
  have verified3 : catalog3.all checkEntry=true := by decide +kernel
  have verified4 : catalog4.all checkEntry=true := by decide +kernel
  have verified5 : catalog5.all checkEntry=true := by decide +kernel
  have verified6 : catalog6.all checkEntry=true := by decide +kernel
  have verified7 : catalog7.all checkEntry=true := by decide +kernel
  have verified8 : catalog8.all checkEntry=true := by decide +kernel
  have verified9 : catalog9.all checkEntry=true := by decide +kernel
  have verified10 : catalog10.all checkEntry=true := by decide +kernel
  have verified11 : catalog11.all checkEntry=true := by decide +kernel
  have verified12 : catalog12.all checkEntry=true := by decide +kernel
  have verified13 : catalog13.all checkEntry=true := by decide +kernel
  have verified14 : catalog14.all checkEntry=true := by decide +kernel
  have verified15 : catalog15.all checkEntry=true := by decide +kernel
  have verified16 : catalog16.all checkEntry=true := by decide +kernel
  have verified17 : catalog17.all checkEntry=true := by decide +kernel
  have verified18 : catalog18.all checkEntry=true := by decide +kernel
  have verified19 : catalog19.all checkEntry=true := by decide +kernel
  have verified20 : catalog20.all checkEntry=true := by decide +kernel
  have verified21 : catalog21.all checkEntry=true := by decide +kernel
  have verified22 : catalog22.all checkEntry=true := by decide +kernel
  have verified23 : catalog23.all checkEntry=true := by decide +kernel
  have verified24 : catalog24.all checkEntry=true := by decide +kernel
  have verified25 : catalog25.all checkEntry=true := by decide +kernel
  have verified26 : catalog26.all checkEntry=true := by decide +kernel
  have verified27 : catalog27.all checkEntry=true := by decide +kernel
  have verified28 : catalog28.all checkEntry=true := by decide +kernel
  have verified29 : catalog29.all checkEntry=true := by decide +kernel
  have verified30 : catalog30.all checkEntry=true := by decide +kernel
  have verified31 : catalog31.all checkEntry=true := by decide +kernel
  have verified32 : catalog32.all checkEntry=true := by decide +kernel
  have verified33 : catalog33.all checkEntry=true := by decide +kernel
  have verified34 : catalog34.all checkEntry=true := by decide +kernel
  have verified35 : catalog35.all checkEntry=true := by decide +kernel
  have verified36 : catalog36.all checkEntry=true := by decide +kernel
  have verified37 : catalog37.all checkEntry=true := by decide +kernel
  have verified38 : catalog38.all checkEntry=true := by decide +kernel
  have verified39 : catalog39.all checkEntry=true := by decide +kernel
  have verified40 : catalog40.all checkEntry=true := by decide +kernel
  have verified41 : catalog41.all checkEntry=true := by decide +kernel
  have verified42 : catalog42.all checkEntry=true := by decide +kernel
  have verified43 : catalog43.all checkEntry=true := by decide +kernel
  have verified44 : catalog44.all checkEntry=true := by decide +kernel
  have verified45 : catalog45.all checkEntry=true := by decide +kernel
  have verified46 : catalog46.all checkEntry=true := by decide +kernel
  have verified47 : catalog47.all checkEntry=true := by decide +kernel
  have verified48 : catalog48.all checkEntry=true := by decide +kernel
  have verified49 : catalog49.all checkEntry=true := by decide +kernel
  have verified50 : catalog50.all checkEntry=true := by decide +kernel
  have verified51 : catalog51.all checkEntry=true := by decide +kernel
  have verified52 : catalog52.all checkEntry=true := by decide +kernel
  have verified53 : catalog53.all checkEntry=true := by decide +kernel
  have verified54 : catalog54.all checkEntry=true := by decide +kernel
  have verified55 : catalog55.all checkEntry=true := by decide +kernel
  have verified56 : catalog56.all checkEntry=true := by decide +kernel
  have verified57 : catalog57.all checkEntry=true := by decide +kernel
  have verified58 : catalog58.all checkEntry=true := by decide +kernel
  have verified59 : catalog59.all checkEntry=true := by decide +kernel
  have verified60 : catalog60.all checkEntry=true := by decide +kernel
  have verified61 : catalog61.all checkEntry=true := by decide +kernel
  have verified62 : catalog62.all checkEntry=true := by decide +kernel
  have verified63 : catalog63.all checkEntry=true := by decide +kernel
  have verified64 : catalog64.all checkEntry=true := by decide +kernel
  have verified65 : catalog65.all checkEntry=true := by decide +kernel
  have verified66 : catalog66.all checkEntry=true := by decide +kernel
  have verified67 : catalog67.all checkEntry=true := by decide +kernel
  have verified68 : catalog68.all checkEntry=true := by decide +kernel
  have verified69 : catalog69.all checkEntry=true := by decide +kernel
  have verified70 : catalog70.all checkEntry=true := by decide +kernel
  have verified71 : catalog71.all checkEntry=true := by decide +kernel
  have verified72 : catalog72.all checkEntry=true := by decide +kernel
  have verified73 : catalog73.all checkEntry=true := by decide +kernel
  have verified74 : catalog74.all checkEntry=true := by decide +kernel
  have verified75 : catalog75.all checkEntry=true := by decide +kernel
  have verified76 : catalog76.all checkEntry=true := by decide +kernel
  have verified77 : catalog77.all checkEntry=true := by decide +kernel
  have verified78 : catalog78.all checkEntry=true := by decide +kernel
  have verified79 : catalog79.all checkEntry=true := by decide +kernel
  have verified80 : catalog80.all checkEntry=true := by decide +kernel
  have verified81 : catalog81.all checkEntry=true := by decide +kernel
  have verified82 : catalog82.all checkEntry=true := by decide +kernel
  have verified83 : catalog83.all checkEntry=true := by decide +kernel
  have verified84 : catalog84.all checkEntry=true := by decide +kernel
  have verified85 : catalog85.all checkEntry=true := by decide +kernel
  have verified86 : catalog86.all checkEntry=true := by decide +kernel
  have verified87 : catalog87.all checkEntry=true := by decide +kernel
  have verified88 : catalog88.all checkEntry=true := by decide +kernel
  have verified89 : catalog89.all checkEntry=true := by decide +kernel
  have verified90 : catalog90.all checkEntry=true := by decide +kernel
  have verified91 : catalog91.all checkEntry=true := by decide +kernel
  have verified92 : catalog92.all checkEntry=true := by decide +kernel
  have verified93 : catalog93.all checkEntry=true := by decide +kernel
  have verified94 : catalog94.all checkEntry=true := by decide +kernel
  have verified95 : catalog95.all checkEntry=true := by decide +kernel
  have verified96 : catalog96.all checkEntry=true := by decide +kernel
  have verified97 : catalog97.all checkEntry=true := by decide +kernel
  have verified98 : catalog98.all checkEntry=true := by decide +kernel
  have verified99 : catalog99.all checkEntry=true := by decide +kernel
  have verified100 : catalog100.all checkEntry=true := by decide +kernel
  have verified101 : catalog101.all checkEntry=true := by decide +kernel
  have verified102 : catalog102.all checkEntry=true := by decide +kernel
  have verified103 : catalog103.all checkEntry=true := by decide +kernel
  have verified104 : catalog104.all checkEntry=true := by decide +kernel
  have verified105 : catalog105.all checkEntry=true := by decide +kernel
  have verified106 : catalog106.all checkEntry=true := by decide +kernel
  have verified107 : catalog107.all checkEntry=true := by decide +kernel
  have verified108 : catalog108.all checkEntry=true := by decide +kernel
  have verified109 : catalog109.all checkEntry=true := by decide +kernel
  have verified110 : catalog110.all checkEntry=true := by decide +kernel
  have verified111 : catalog111.all checkEntry=true := by decide +kernel
  have verified112 : catalog112.all checkEntry=true := by decide +kernel
  have verified113 : catalog113.all checkEntry=true := by decide +kernel
  have verified114 : catalog114.all checkEntry=true := by decide +kernel
  have verified115 : catalog115.all checkEntry=true := by decide +kernel
  have verified116 : catalog116.all checkEntry=true := by decide +kernel
  have verified117 : catalog117.all checkEntry=true := by decide +kernel
  have verified118 : catalog118.all checkEntry=true := by decide +kernel
  have verified119 : catalog119.all checkEntry=true := by decide +kernel
  have verified120 : catalog120.all checkEntry=true := by decide +kernel
  have verified121 : catalog121.all checkEntry=true := by decide +kernel
  have verified122 : catalog122.all checkEntry=true := by decide +kernel
  have verified123 : catalog123.all checkEntry=true := by decide +kernel
  have verified124 : catalog124.all checkEntry=true := by decide +kernel
  have verified125 : catalog125.all checkEntry=true := by decide +kernel
  have verified126 : catalog126.all checkEntry=true := by decide +kernel
  have verified127 : catalog127.all checkEntry=true := by decide +kernel
  have verified128 : catalog128.all checkEntry=true := by decide +kernel
  have verified129 : catalog129.all checkEntry=true := by decide +kernel
  have verified130 : catalog130.all checkEntry=true := by decide +kernel
  have verified131 : catalog131.all checkEntry=true := by decide +kernel
  have verified132 : catalog132.all checkEntry=true := by decide +kernel
  have verified133 : catalog133.all checkEntry=true := by decide +kernel
  have verified134 : catalog134.all checkEntry=true := by decide +kernel
  have verified135 : catalog135.all checkEntry=true := by decide +kernel
  have verified136 : catalog136.all checkEntry=true := by decide +kernel
  have verified137 : catalog137.all checkEntry=true := by decide +kernel
  have verified138 : catalog138.all checkEntry=true := by decide +kernel
  have verified139 : catalog139.all checkEntry=true := by decide +kernel
  have verified140 : catalog140.all checkEntry=true := by decide +kernel
  have verified141 : catalog141.all checkEntry=true := by decide +kernel
  have verified142 : catalog142.all checkEntry=true := by decide +kernel
  have verified143 : catalog143.all checkEntry=true := by decide +kernel
  have verified144 : catalog144.all checkEntry=true := by decide +kernel
  have verified145 : catalog145.all checkEntry=true := by decide +kernel
  have verified146 : catalog146.all checkEntry=true := by decide +kernel
  have verified147 : catalog147.all checkEntry=true := by decide +kernel
  have verified148 : catalog148.all checkEntry=true := by decide +kernel
  have verified149 : catalog149.all checkEntry=true := by decide +kernel
  have verified150 : catalog150.all checkEntry=true := by decide +kernel
  have verified151 : catalog151.all checkEntry=true := by decide +kernel
  have verified152 : catalog152.all checkEntry=true := by decide +kernel
  have verified153 : catalog153.all checkEntry=true := by decide +kernel
  have verified154 : catalog154.all checkEntry=true := by decide +kernel
  have verified155 : catalog155.all checkEntry=true := by decide +kernel
  have verified156 : catalog156.all checkEntry=true := by decide +kernel
  have verified157 : catalog157.all checkEntry=true := by decide +kernel
  have verified158 : catalog158.all checkEntry=true := by decide +kernel
  have verified159 : catalog159.all checkEntry=true := by decide +kernel
  have verified160 : catalog160.all checkEntry=true := by decide +kernel
  have verified161 : catalog161.all checkEntry=true := by decide +kernel
  have verified162 : catalog162.all checkEntry=true := by decide +kernel
  have verified163 : catalog163.all checkEntry=true := by decide +kernel
  have verified164 : catalog164.all checkEntry=true := by decide +kernel
  have verified165 : catalog165.all checkEntry=true := by decide +kernel
  have verified166 : catalog166.all checkEntry=true := by decide +kernel
  have verified167 : catalog167.all checkEntry=true := by decide +kernel
  have verified168 : catalog168.all checkEntry=true := by decide +kernel
  have verified169 : catalog169.all checkEntry=true := by decide +kernel
  have verified170 : catalog170.all checkEntry=true := by decide +kernel
  have verified171 : catalog171.all checkEntry=true := by decide +kernel
  have verified172 : catalog172.all checkEntry=true := by decide +kernel
  have verified173 : catalog173.all checkEntry=true := by decide +kernel
  have verified174 : catalog174.all checkEntry=true := by decide +kernel
  have verified175 : catalog175.all checkEntry=true := by decide +kernel
  have verified176 : catalog176.all checkEntry=true := by decide +kernel
  have verified177 : catalog177.all checkEntry=true := by decide +kernel
  have verified178 : catalog178.all checkEntry=true := by decide +kernel
  have verified179 : catalog179.all checkEntry=true := by decide +kernel
  have verified180 : catalog180.all checkEntry=true := by decide +kernel
  have verified181 : catalog181.all checkEntry=true := by decide +kernel
  have verified182 : catalog182.all checkEntry=true := by decide +kernel
  have verified183 : catalog183.all checkEntry=true := by decide +kernel
  have verified184 : catalog184.all checkEntry=true := by decide +kernel
  have verified185 : catalog185.all checkEntry=true := by decide +kernel
  have verified186 : catalog186.all checkEntry=true := by decide +kernel
  have verified187 : catalog187.all checkEntry=true := by decide +kernel
  have verified188 : catalog188.all checkEntry=true := by decide +kernel
  have verified189 : catalog189.all checkEntry=true := by decide +kernel
  have verified190 : catalog190.all checkEntry=true := by decide +kernel
  have verified191 : catalog191.all checkEntry=true := by decide +kernel
  have verified192 : catalog192.all checkEntry=true := by decide +kernel
  have verified193 : catalog193.all checkEntry=true := by decide +kernel
  have verified194 : catalog194.all checkEntry=true := by decide +kernel
  have verified195 : catalog195.all checkEntry=true := by decide +kernel
  have verified196 : catalog196.all checkEntry=true := by decide +kernel
  have verified197 : catalog197.all checkEntry=true := by decide +kernel
  have verified198 : catalog198.all checkEntry=true := by decide +kernel
  have verified199 : catalog199.all checkEntry=true := by decide +kernel
  have verified200 : catalog200.all checkEntry=true := by decide +kernel
  have verified201 : catalog201.all checkEntry=true := by decide +kernel
  have verified202 : catalog202.all checkEntry=true := by decide +kernel
  have verified203 : catalog203.all checkEntry=true := by decide +kernel
  have verified204 : catalog204.all checkEntry=true := by decide +kernel
  have verified205 : catalog205.all checkEntry=true := by decide +kernel
  have verified206 : catalog206.all checkEntry=true := by decide +kernel
  have verified207 : catalog207.all checkEntry=true := by decide +kernel
  have verified208 : catalog208.all checkEntry=true := by decide +kernel
  have verified209 : catalog209.all checkEntry=true := by decide +kernel
  have verified210 : catalog210.all checkEntry=true := by decide +kernel
  have verified211 : catalog211.all checkEntry=true := by decide +kernel
  have verified212 : catalog212.all checkEntry=true := by decide +kernel
  have verified213 : catalog213.all checkEntry=true := by decide +kernel
  have verified214 : catalog214.all checkEntry=true := by decide +kernel
  have verified215 : catalog215.all checkEntry=true := by decide +kernel
  have verified216 : catalog216.all checkEntry=true := by decide +kernel
  have verified217 : catalog217.all checkEntry=true := by decide +kernel
  have verified218 : catalog218.all checkEntry=true := by decide +kernel
  have verified219 : catalog219.all checkEntry=true := by decide +kernel
  have verified220 : catalog220.all checkEntry=true := by decide +kernel
  have verified221 : catalog221.all checkEntry=true := by decide +kernel
  have verified222 : catalog222.all checkEntry=true := by decide +kernel
  have verified223 : catalog223.all checkEntry=true := by decide +kernel
  have verified224 : catalog224.all checkEntry=true := by decide +kernel
  have verified225 : catalog225.all checkEntry=true := by decide +kernel
  have verified226 : catalog226.all checkEntry=true := by decide +kernel
  have verified227 : catalog227.all checkEntry=true := by decide +kernel
  have verified228 : catalog228.all checkEntry=true := by decide +kernel
  have verified229 : catalog229.all checkEntry=true := by decide +kernel
  have checked0 : joined0.all checkEntry=true :=
    append_checked catalog1 catalog2 verified1 verified2
  have checked1 : joined1.all checkEntry=true :=
    append_checked catalog0 joined0 verified0 checked0
  have checked2 : joined2.all checkEntry=true :=
    append_checked catalog3 catalog4 verified3 verified4
  have checked3 : joined3.all checkEntry=true :=
    append_checked catalog5 catalog6 verified5 verified6
  have checked4 : joined4.all checkEntry=true :=
    append_checked joined2 joined3 checked2 checked3
  have checked5 : joined5.all checkEntry=true :=
    append_checked joined1 joined4 checked1 checked4
  have checked6 : joined6.all checkEntry=true :=
    append_checked catalog8 catalog9 verified8 verified9
  have checked7 : joined7.all checkEntry=true :=
    append_checked catalog7 joined6 verified7 checked6
  have checked8 : joined8.all checkEntry=true :=
    append_checked catalog10 catalog11 verified10 verified11
  have checked9 : joined9.all checkEntry=true :=
    append_checked catalog12 catalog13 verified12 verified13
  have checked10 : joined10.all checkEntry=true :=
    append_checked joined8 joined9 checked8 checked9
  have checked11 : joined11.all checkEntry=true :=
    append_checked joined7 joined10 checked7 checked10
  have checked12 : joined12.all checkEntry=true :=
    append_checked joined5 joined11 checked5 checked11
  have checked13 : joined13.all checkEntry=true :=
    append_checked catalog15 catalog16 verified15 verified16
  have checked14 : joined14.all checkEntry=true :=
    append_checked catalog14 joined13 verified14 checked13
  have checked15 : joined15.all checkEntry=true :=
    append_checked catalog17 catalog18 verified17 verified18
  have checked16 : joined16.all checkEntry=true :=
    append_checked catalog19 catalog20 verified19 verified20
  have checked17 : joined17.all checkEntry=true :=
    append_checked joined15 joined16 checked15 checked16
  have checked18 : joined18.all checkEntry=true :=
    append_checked joined14 joined17 checked14 checked17
  have checked19 : joined19.all checkEntry=true :=
    append_checked catalog22 catalog23 verified22 verified23
  have checked20 : joined20.all checkEntry=true :=
    append_checked catalog21 joined19 verified21 checked19
  have checked21 : joined21.all checkEntry=true :=
    append_checked catalog24 catalog25 verified24 verified25
  have checked22 : joined22.all checkEntry=true :=
    append_checked catalog26 catalog27 verified26 verified27
  have checked23 : joined23.all checkEntry=true :=
    append_checked joined21 joined22 checked21 checked22
  have checked24 : joined24.all checkEntry=true :=
    append_checked joined20 joined23 checked20 checked23
  have checked25 : joined25.all checkEntry=true :=
    append_checked joined18 joined24 checked18 checked24
  have checked26 : joined26.all checkEntry=true :=
    append_checked joined12 joined25 checked12 checked25
  have checked27 : joined27.all checkEntry=true :=
    append_checked catalog29 catalog30 verified29 verified30
  have checked28 : joined28.all checkEntry=true :=
    append_checked catalog28 joined27 verified28 checked27
  have checked29 : joined29.all checkEntry=true :=
    append_checked catalog31 catalog32 verified31 verified32
  have checked30 : joined30.all checkEntry=true :=
    append_checked catalog33 catalog34 verified33 verified34
  have checked31 : joined31.all checkEntry=true :=
    append_checked joined29 joined30 checked29 checked30
  have checked32 : joined32.all checkEntry=true :=
    append_checked joined28 joined31 checked28 checked31
  have checked33 : joined33.all checkEntry=true :=
    append_checked catalog36 catalog37 verified36 verified37
  have checked34 : joined34.all checkEntry=true :=
    append_checked catalog35 joined33 verified35 checked33
  have checked35 : joined35.all checkEntry=true :=
    append_checked catalog38 catalog39 verified38 verified39
  have checked36 : joined36.all checkEntry=true :=
    append_checked catalog40 catalog41 verified40 verified41
  have checked37 : joined37.all checkEntry=true :=
    append_checked joined35 joined36 checked35 checked36
  have checked38 : joined38.all checkEntry=true :=
    append_checked joined34 joined37 checked34 checked37
  have checked39 : joined39.all checkEntry=true :=
    append_checked joined32 joined38 checked32 checked38
  have checked40 : joined40.all checkEntry=true :=
    append_checked catalog43 catalog44 verified43 verified44
  have checked41 : joined41.all checkEntry=true :=
    append_checked catalog42 joined40 verified42 checked40
  have checked42 : joined42.all checkEntry=true :=
    append_checked catalog45 catalog46 verified45 verified46
  have checked43 : joined43.all checkEntry=true :=
    append_checked catalog47 catalog48 verified47 verified48
  have checked44 : joined44.all checkEntry=true :=
    append_checked joined42 joined43 checked42 checked43
  have checked45 : joined45.all checkEntry=true :=
    append_checked joined41 joined44 checked41 checked44
  have checked46 : joined46.all checkEntry=true :=
    append_checked catalog49 catalog50 verified49 verified50
  have checked47 : joined47.all checkEntry=true :=
    append_checked catalog51 catalog52 verified51 verified52
  have checked48 : joined48.all checkEntry=true :=
    append_checked joined46 joined47 checked46 checked47
  have checked49 : joined49.all checkEntry=true :=
    append_checked catalog53 catalog54 verified53 verified54
  have checked50 : joined50.all checkEntry=true :=
    append_checked catalog55 catalog56 verified55 verified56
  have checked51 : joined51.all checkEntry=true :=
    append_checked joined49 joined50 checked49 checked50
  have checked52 : joined52.all checkEntry=true :=
    append_checked joined48 joined51 checked48 checked51
  have checked53 : joined53.all checkEntry=true :=
    append_checked joined45 joined52 checked45 checked52
  have checked54 : joined54.all checkEntry=true :=
    append_checked joined39 joined53 checked39 checked53
  have checked55 : joined55.all checkEntry=true :=
    append_checked joined26 joined54 checked26 checked54
  have checked56 : joined56.all checkEntry=true :=
    append_checked catalog58 catalog59 verified58 verified59
  have checked57 : joined57.all checkEntry=true :=
    append_checked catalog57 joined56 verified57 checked56
  have checked58 : joined58.all checkEntry=true :=
    append_checked catalog60 catalog61 verified60 verified61
  have checked59 : joined59.all checkEntry=true :=
    append_checked catalog62 catalog63 verified62 verified63
  have checked60 : joined60.all checkEntry=true :=
    append_checked joined58 joined59 checked58 checked59
  have checked61 : joined61.all checkEntry=true :=
    append_checked joined57 joined60 checked57 checked60
  have checked62 : joined62.all checkEntry=true :=
    append_checked catalog65 catalog66 verified65 verified66
  have checked63 : joined63.all checkEntry=true :=
    append_checked catalog64 joined62 verified64 checked62
  have checked64 : joined64.all checkEntry=true :=
    append_checked catalog67 catalog68 verified67 verified68
  have checked65 : joined65.all checkEntry=true :=
    append_checked catalog69 catalog70 verified69 verified70
  have checked66 : joined66.all checkEntry=true :=
    append_checked joined64 joined65 checked64 checked65
  have checked67 : joined67.all checkEntry=true :=
    append_checked joined63 joined66 checked63 checked66
  have checked68 : joined68.all checkEntry=true :=
    append_checked joined61 joined67 checked61 checked67
  have checked69 : joined69.all checkEntry=true :=
    append_checked catalog72 catalog73 verified72 verified73
  have checked70 : joined70.all checkEntry=true :=
    append_checked catalog71 joined69 verified71 checked69
  have checked71 : joined71.all checkEntry=true :=
    append_checked catalog74 catalog75 verified74 verified75
  have checked72 : joined72.all checkEntry=true :=
    append_checked catalog76 catalog77 verified76 verified77
  have checked73 : joined73.all checkEntry=true :=
    append_checked joined71 joined72 checked71 checked72
  have checked74 : joined74.all checkEntry=true :=
    append_checked joined70 joined73 checked70 checked73
  have checked75 : joined75.all checkEntry=true :=
    append_checked catalog78 catalog79 verified78 verified79
  have checked76 : joined76.all checkEntry=true :=
    append_checked catalog80 catalog81 verified80 verified81
  have checked77 : joined77.all checkEntry=true :=
    append_checked joined75 joined76 checked75 checked76
  have checked78 : joined78.all checkEntry=true :=
    append_checked catalog82 catalog83 verified82 verified83
  have checked79 : joined79.all checkEntry=true :=
    append_checked catalog84 catalog85 verified84 verified85
  have checked80 : joined80.all checkEntry=true :=
    append_checked joined78 joined79 checked78 checked79
  have checked81 : joined81.all checkEntry=true :=
    append_checked joined77 joined80 checked77 checked80
  have checked82 : joined82.all checkEntry=true :=
    append_checked joined74 joined81 checked74 checked81
  have checked83 : joined83.all checkEntry=true :=
    append_checked joined68 joined82 checked68 checked82
  have checked84 : joined84.all checkEntry=true :=
    append_checked catalog87 catalog88 verified87 verified88
  have checked85 : joined85.all checkEntry=true :=
    append_checked catalog86 joined84 verified86 checked84
  have checked86 : joined86.all checkEntry=true :=
    append_checked catalog89 catalog90 verified89 verified90
  have checked87 : joined87.all checkEntry=true :=
    append_checked catalog91 catalog92 verified91 verified92
  have checked88 : joined88.all checkEntry=true :=
    append_checked joined86 joined87 checked86 checked87
  have checked89 : joined89.all checkEntry=true :=
    append_checked joined85 joined88 checked85 checked88
  have checked90 : joined90.all checkEntry=true :=
    append_checked catalog94 catalog95 verified94 verified95
  have checked91 : joined91.all checkEntry=true :=
    append_checked catalog93 joined90 verified93 checked90
  have checked92 : joined92.all checkEntry=true :=
    append_checked catalog96 catalog97 verified96 verified97
  have checked93 : joined93.all checkEntry=true :=
    append_checked catalog98 catalog99 verified98 verified99
  have checked94 : joined94.all checkEntry=true :=
    append_checked joined92 joined93 checked92 checked93
  have checked95 : joined95.all checkEntry=true :=
    append_checked joined91 joined94 checked91 checked94
  have checked96 : joined96.all checkEntry=true :=
    append_checked joined89 joined95 checked89 checked95
  have checked97 : joined97.all checkEntry=true :=
    append_checked catalog101 catalog102 verified101 verified102
  have checked98 : joined98.all checkEntry=true :=
    append_checked catalog100 joined97 verified100 checked97
  have checked99 : joined99.all checkEntry=true :=
    append_checked catalog103 catalog104 verified103 verified104
  have checked100 : joined100.all checkEntry=true :=
    append_checked catalog105 catalog106 verified105 verified106
  have checked101 : joined101.all checkEntry=true :=
    append_checked joined99 joined100 checked99 checked100
  have checked102 : joined102.all checkEntry=true :=
    append_checked joined98 joined101 checked98 checked101
  have checked103 : joined103.all checkEntry=true :=
    append_checked catalog107 catalog108 verified107 verified108
  have checked104 : joined104.all checkEntry=true :=
    append_checked catalog109 catalog110 verified109 verified110
  have checked105 : joined105.all checkEntry=true :=
    append_checked joined103 joined104 checked103 checked104
  have checked106 : joined106.all checkEntry=true :=
    append_checked catalog111 catalog112 verified111 verified112
  have checked107 : joined107.all checkEntry=true :=
    append_checked catalog113 catalog114 verified113 verified114
  have checked108 : joined108.all checkEntry=true :=
    append_checked joined106 joined107 checked106 checked107
  have checked109 : joined109.all checkEntry=true :=
    append_checked joined105 joined108 checked105 checked108
  have checked110 : joined110.all checkEntry=true :=
    append_checked joined102 joined109 checked102 checked109
  have checked111 : joined111.all checkEntry=true :=
    append_checked joined96 joined110 checked96 checked110
  have checked112 : joined112.all checkEntry=true :=
    append_checked joined83 joined111 checked83 checked111
  have checked113 : joined113.all checkEntry=true :=
    append_checked joined55 joined112 checked55 checked112
  have checked114 : joined114.all checkEntry=true :=
    append_checked catalog116 catalog117 verified116 verified117
  have checked115 : joined115.all checkEntry=true :=
    append_checked catalog115 joined114 verified115 checked114
  have checked116 : joined116.all checkEntry=true :=
    append_checked catalog118 catalog119 verified118 verified119
  have checked117 : joined117.all checkEntry=true :=
    append_checked catalog120 catalog121 verified120 verified121
  have checked118 : joined118.all checkEntry=true :=
    append_checked joined116 joined117 checked116 checked117
  have checked119 : joined119.all checkEntry=true :=
    append_checked joined115 joined118 checked115 checked118
  have checked120 : joined120.all checkEntry=true :=
    append_checked catalog123 catalog124 verified123 verified124
  have checked121 : joined121.all checkEntry=true :=
    append_checked catalog122 joined120 verified122 checked120
  have checked122 : joined122.all checkEntry=true :=
    append_checked catalog125 catalog126 verified125 verified126
  have checked123 : joined123.all checkEntry=true :=
    append_checked catalog127 catalog128 verified127 verified128
  have checked124 : joined124.all checkEntry=true :=
    append_checked joined122 joined123 checked122 checked123
  have checked125 : joined125.all checkEntry=true :=
    append_checked joined121 joined124 checked121 checked124
  have checked126 : joined126.all checkEntry=true :=
    append_checked joined119 joined125 checked119 checked125
  have checked127 : joined127.all checkEntry=true :=
    append_checked catalog130 catalog131 verified130 verified131
  have checked128 : joined128.all checkEntry=true :=
    append_checked catalog129 joined127 verified129 checked127
  have checked129 : joined129.all checkEntry=true :=
    append_checked catalog132 catalog133 verified132 verified133
  have checked130 : joined130.all checkEntry=true :=
    append_checked catalog134 catalog135 verified134 verified135
  have checked131 : joined131.all checkEntry=true :=
    append_checked joined129 joined130 checked129 checked130
  have checked132 : joined132.all checkEntry=true :=
    append_checked joined128 joined131 checked128 checked131
  have checked133 : joined133.all checkEntry=true :=
    append_checked catalog137 catalog138 verified137 verified138
  have checked134 : joined134.all checkEntry=true :=
    append_checked catalog136 joined133 verified136 checked133
  have checked135 : joined135.all checkEntry=true :=
    append_checked catalog139 catalog140 verified139 verified140
  have checked136 : joined136.all checkEntry=true :=
    append_checked catalog141 catalog142 verified141 verified142
  have checked137 : joined137.all checkEntry=true :=
    append_checked joined135 joined136 checked135 checked136
  have checked138 : joined138.all checkEntry=true :=
    append_checked joined134 joined137 checked134 checked137
  have checked139 : joined139.all checkEntry=true :=
    append_checked joined132 joined138 checked132 checked138
  have checked140 : joined140.all checkEntry=true :=
    append_checked joined126 joined139 checked126 checked139
  have checked141 : joined141.all checkEntry=true :=
    append_checked catalog144 catalog145 verified144 verified145
  have checked142 : joined142.all checkEntry=true :=
    append_checked catalog143 joined141 verified143 checked141
  have checked143 : joined143.all checkEntry=true :=
    append_checked catalog146 catalog147 verified146 verified147
  have checked144 : joined144.all checkEntry=true :=
    append_checked catalog148 catalog149 verified148 verified149
  have checked145 : joined145.all checkEntry=true :=
    append_checked joined143 joined144 checked143 checked144
  have checked146 : joined146.all checkEntry=true :=
    append_checked joined142 joined145 checked142 checked145
  have checked147 : joined147.all checkEntry=true :=
    append_checked catalog151 catalog152 verified151 verified152
  have checked148 : joined148.all checkEntry=true :=
    append_checked catalog150 joined147 verified150 checked147
  have checked149 : joined149.all checkEntry=true :=
    append_checked catalog153 catalog154 verified153 verified154
  have checked150 : joined150.all checkEntry=true :=
    append_checked catalog155 catalog156 verified155 verified156
  have checked151 : joined151.all checkEntry=true :=
    append_checked joined149 joined150 checked149 checked150
  have checked152 : joined152.all checkEntry=true :=
    append_checked joined148 joined151 checked148 checked151
  have checked153 : joined153.all checkEntry=true :=
    append_checked joined146 joined152 checked146 checked152
  have checked154 : joined154.all checkEntry=true :=
    append_checked catalog158 catalog159 verified158 verified159
  have checked155 : joined155.all checkEntry=true :=
    append_checked catalog157 joined154 verified157 checked154
  have checked156 : joined156.all checkEntry=true :=
    append_checked catalog160 catalog161 verified160 verified161
  have checked157 : joined157.all checkEntry=true :=
    append_checked catalog162 catalog163 verified162 verified163
  have checked158 : joined158.all checkEntry=true :=
    append_checked joined156 joined157 checked156 checked157
  have checked159 : joined159.all checkEntry=true :=
    append_checked joined155 joined158 checked155 checked158
  have checked160 : joined160.all checkEntry=true :=
    append_checked catalog164 catalog165 verified164 verified165
  have checked161 : joined161.all checkEntry=true :=
    append_checked catalog166 catalog167 verified166 verified167
  have checked162 : joined162.all checkEntry=true :=
    append_checked joined160 joined161 checked160 checked161
  have checked163 : joined163.all checkEntry=true :=
    append_checked catalog168 catalog169 verified168 verified169
  have checked164 : joined164.all checkEntry=true :=
    append_checked catalog170 catalog171 verified170 verified171
  have checked165 : joined165.all checkEntry=true :=
    append_checked joined163 joined164 checked163 checked164
  have checked166 : joined166.all checkEntry=true :=
    append_checked joined162 joined165 checked162 checked165
  have checked167 : joined167.all checkEntry=true :=
    append_checked joined159 joined166 checked159 checked166
  have checked168 : joined168.all checkEntry=true :=
    append_checked joined153 joined167 checked153 checked167
  have checked169 : joined169.all checkEntry=true :=
    append_checked joined140 joined168 checked140 checked168
  have checked170 : joined170.all checkEntry=true :=
    append_checked catalog173 catalog174 verified173 verified174
  have checked171 : joined171.all checkEntry=true :=
    append_checked catalog172 joined170 verified172 checked170
  have checked172 : joined172.all checkEntry=true :=
    append_checked catalog175 catalog176 verified175 verified176
  have checked173 : joined173.all checkEntry=true :=
    append_checked catalog177 catalog178 verified177 verified178
  have checked174 : joined174.all checkEntry=true :=
    append_checked joined172 joined173 checked172 checked173
  have checked175 : joined175.all checkEntry=true :=
    append_checked joined171 joined174 checked171 checked174
  have checked176 : joined176.all checkEntry=true :=
    append_checked catalog180 catalog181 verified180 verified181
  have checked177 : joined177.all checkEntry=true :=
    append_checked catalog179 joined176 verified179 checked176
  have checked178 : joined178.all checkEntry=true :=
    append_checked catalog182 catalog183 verified182 verified183
  have checked179 : joined179.all checkEntry=true :=
    append_checked catalog184 catalog185 verified184 verified185
  have checked180 : joined180.all checkEntry=true :=
    append_checked joined178 joined179 checked178 checked179
  have checked181 : joined181.all checkEntry=true :=
    append_checked joined177 joined180 checked177 checked180
  have checked182 : joined182.all checkEntry=true :=
    append_checked joined175 joined181 checked175 checked181
  have checked183 : joined183.all checkEntry=true :=
    append_checked catalog187 catalog188 verified187 verified188
  have checked184 : joined184.all checkEntry=true :=
    append_checked catalog186 joined183 verified186 checked183
  have checked185 : joined185.all checkEntry=true :=
    append_checked catalog189 catalog190 verified189 verified190
  have checked186 : joined186.all checkEntry=true :=
    append_checked catalog191 catalog192 verified191 verified192
  have checked187 : joined187.all checkEntry=true :=
    append_checked joined185 joined186 checked185 checked186
  have checked188 : joined188.all checkEntry=true :=
    append_checked joined184 joined187 checked184 checked187
  have checked189 : joined189.all checkEntry=true :=
    append_checked catalog193 catalog194 verified193 verified194
  have checked190 : joined190.all checkEntry=true :=
    append_checked catalog195 catalog196 verified195 verified196
  have checked191 : joined191.all checkEntry=true :=
    append_checked joined189 joined190 checked189 checked190
  have checked192 : joined192.all checkEntry=true :=
    append_checked catalog197 catalog198 verified197 verified198
  have checked193 : joined193.all checkEntry=true :=
    append_checked catalog199 catalog200 verified199 verified200
  have checked194 : joined194.all checkEntry=true :=
    append_checked joined192 joined193 checked192 checked193
  have checked195 : joined195.all checkEntry=true :=
    append_checked joined191 joined194 checked191 checked194
  have checked196 : joined196.all checkEntry=true :=
    append_checked joined188 joined195 checked188 checked195
  have checked197 : joined197.all checkEntry=true :=
    append_checked joined182 joined196 checked182 checked196
  have checked198 : joined198.all checkEntry=true :=
    append_checked catalog202 catalog203 verified202 verified203
  have checked199 : joined199.all checkEntry=true :=
    append_checked catalog201 joined198 verified201 checked198
  have checked200 : joined200.all checkEntry=true :=
    append_checked catalog204 catalog205 verified204 verified205
  have checked201 : joined201.all checkEntry=true :=
    append_checked catalog206 catalog207 verified206 verified207
  have checked202 : joined202.all checkEntry=true :=
    append_checked joined200 joined201 checked200 checked201
  have checked203 : joined203.all checkEntry=true :=
    append_checked joined199 joined202 checked199 checked202
  have checked204 : joined204.all checkEntry=true :=
    append_checked catalog209 catalog210 verified209 verified210
  have checked205 : joined205.all checkEntry=true :=
    append_checked catalog208 joined204 verified208 checked204
  have checked206 : joined206.all checkEntry=true :=
    append_checked catalog211 catalog212 verified211 verified212
  have checked207 : joined207.all checkEntry=true :=
    append_checked catalog213 catalog214 verified213 verified214
  have checked208 : joined208.all checkEntry=true :=
    append_checked joined206 joined207 checked206 checked207
  have checked209 : joined209.all checkEntry=true :=
    append_checked joined205 joined208 checked205 checked208
  have checked210 : joined210.all checkEntry=true :=
    append_checked joined203 joined209 checked203 checked209
  have checked211 : joined211.all checkEntry=true :=
    append_checked catalog216 catalog217 verified216 verified217
  have checked212 : joined212.all checkEntry=true :=
    append_checked catalog215 joined211 verified215 checked211
  have checked213 : joined213.all checkEntry=true :=
    append_checked catalog218 catalog219 verified218 verified219
  have checked214 : joined214.all checkEntry=true :=
    append_checked catalog220 catalog221 verified220 verified221
  have checked215 : joined215.all checkEntry=true :=
    append_checked joined213 joined214 checked213 checked214
  have checked216 : joined216.all checkEntry=true :=
    append_checked joined212 joined215 checked212 checked215
  have checked217 : joined217.all checkEntry=true :=
    append_checked catalog222 catalog223 verified222 verified223
  have checked218 : joined218.all checkEntry=true :=
    append_checked catalog224 catalog225 verified224 verified225
  have checked219 : joined219.all checkEntry=true :=
    append_checked joined217 joined218 checked217 checked218
  have checked220 : joined220.all checkEntry=true :=
    append_checked catalog226 catalog227 verified226 verified227
  have checked221 : joined221.all checkEntry=true :=
    append_checked catalog228 catalog229 verified228 verified229
  have checked222 : joined222.all checkEntry=true :=
    append_checked joined220 joined221 checked220 checked221
  have checked223 : joined223.all checkEntry=true :=
    append_checked joined219 joined222 checked219 checked222
  have checked224 : joined224.all checkEntry=true :=
    append_checked joined216 joined223 checked216 checked223
  have checked225 : joined225.all checkEntry=true :=
    append_checked joined210 joined224 checked210 checked224
  have checked226 : joined226.all checkEntry=true :=
    append_checked joined197 joined225 checked197 checked225
  have checked227 : joined227.all checkEntry=true :=
    append_checked joined169 joined226 checked169 checked226
  have checked228 : joined228.all checkEntry=true :=
    append_checked joined113 joined227 checked113 checked227
  exact ⟨checked228,by decide +kernel⟩
lemma catalog_verified : catalog.all checkEntry=true := catalog_ok.1
lemma catalog_cover : coverCheck catalog=true := catalog_ok.2
end M2AlspachSmall
theorem OMA.solution :
    OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H2_R1.H1 := by
  have ht : M2AlspachSmall.GraphTransport := by
    intro n G H dG dH f C hC
    have hc : AlspachConjecture.IsCycleDecomposition G C := by
      simpa only [M2AlspachSmall.Decomp,AlspachConjecture.IsCycleDecomposition] using hC
    have hh := OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2.iso_decomposition
      f (m:=AlspachConjecture.lengths C) (C:=C) hc rfl
    simpa only [M2AlspachSmall.Decomp,M2AlspachSmall.lengths,
      AlspachConjecture.IsCycleDecomposition,AlspachConjecture.lengths] using hh
  have hm : M2AlspachSmall.MatchingIso := by
    intro n hn I hi
    obtain ⟨f⟩ :=
      OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2.matchings_complements_iso
        (M2AlspachSmall.matching n) I (M2AlspachSmall.matching_perfect hn) hi
    exact ⟨(M2AlspachSmall.isoEq (M2AlspachSmall.host_even hn)).trans f⟩
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H2_R1.H1]
  intro n hn h1 h2 h3 a ha hsum hc hanc hex hsmall
  rcases hex with ⟨hcn,hnorders,h5,h24⟩
  have hnordersSmall : n∈M2AlspachSmall.orders := by
    simp only [M2AlspachSmall.orders,List.mem_cons,List.not_mem_nil,or_false] at hnorders ⊢
    omega
  have hs : a.sum=M2AlspachSmall.budget n := by
    by_cases ho : Odd n
    · rw [if_pos ho] at hsum
      simpa only [M2AlspachSmall.budget,if_pos (Nat.odd_iff.mp ho)] using hsum
    · rw [if_neg ho] at hsum
      have hmod : ¬n%2=1 := fun h => ho (Nat.odd_iff.mpr h)
      simpa only [M2AlspachSmall.budget,if_neg hmod] using hsum
  have hnear := hanc.2.2.2.2.2 (by omega : 1≤a.count 5)
  have hh := M2AlspachSmall.exceptional_realizes
    M2AlspachSmall.catalog_verified M2AlspachSmall.catalog_cover ht hm
    a hn ha hs hcn hanc.1 (hanc.2.2.1 (by omega)) (hanc.2.1 h5)
    hnear hnordersSmall h5 h24
  simpa only [M2AlspachSmall.Realizes,M2AlspachSmall.Decomp,M2AlspachSmall.lengths,
    AlspachConjecture.IsCycleDecomposition,AlspachConjecture.lengths] using hh
