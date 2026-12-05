import OMAStatements.S_oeis_a272459
import Mathlib
namespace Shore
open OMA.S_oeis_a272459

private lemma axis_iff (n : ℕ) (a b c : ℤ) : axisFits n a b c ↔ span a b c ≤ n := by
  unfold axisFits span
  constructor
  · rintro ⟨o,h⟩
    omega
  · intro h
    refine ⟨-(min (min 0 a) (min b c)), ?_⟩
    omega

private lemma vectors_iff (n : ℕ) (v : V) : v ∈ vectors n ↔
    -(n:ℤ)≤v.1 ∧ v.1≤n ∧ -(n:ℤ)≤v.2 ∧ v.2≤n := by
  rcases v with ⟨x,y⟩
  let r := (List.range (2*n+1)).map fun (k : ℕ) => (k:ℤ)-n
  have hr (a : ℤ) : a ∈ r ↔ -(n:ℤ) ≤ a ∧ a ≤ n := by
    constructor
    · intro ha
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
      have h := List.mem_range.mp hk
      omega
    · rintro ⟨lo,hi⟩
      apply List.mem_map.mpr
      refine ⟨(a+n).toNat,List.mem_range.mpr (by omega),?_⟩
      omega
  change (x,y) ∈ r.flatMap (fun a => r.map fun b => (a,b)) ↔ _
  constructor
  · intro h
    obtain ⟨a,ha,ht⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hb,he⟩ := List.mem_map.mp ht
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨((hr _).1 ha).1,((hr _).1 ha).2,(hr _).1 hb⟩
  · rintro ⟨hx,hx',hy⟩
    exact List.mem_flatMap.mpr ⟨x,(hr _).2 ⟨hx,hx'⟩,List.mem_map.mpr ⟨y,(hr _).2 hy,rfl⟩⟩

private lemma enumerates (n : ℕ) (p : Placement) : p ∈ placements n ↔ genuine n p := by
  rcases p with ⟨u,v,t⟩
  simp only [placements,bases,List.mem_flatMap,List.mem_map,List.mem_filter,
    Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq, fits, genuine,
    Placement.mk.injEq,axis_iff]
  constructor
  · intro h
    obtain ⟨⟨u',v'⟩,⟨u'',⟨_,hu''⟩,w,⟨⟨_,hw⟩,he⟩,hs⟩,⟨t',_,hp⟩,hf⟩ := h
    obtain ⟨rfl,rfl⟩ := hs
    obtain ⟨rfl,rfl,rfl⟩ := hp
    exact ⟨hu'',hw,he.1,he.2,hf⟩
  · rintro ⟨hu,hv,hd,hl,hh,ho,hx,hy⟩
    have hx' := (axis_iff n _ _ _).2 hx
    have hy' := (axis_iff n _ _ _).2 hy
    obtain ⟨ox,Hx⟩ := hx'; obtain ⟨oy,Hy⟩ := hy'
    simp only [Prod.fst_add,Prod.snd_add] at Hx Hy
    have bu : u ∈ vectors n := (vectors_iff n u).2 (by omega)
    have bv : v ∈ vectors n := (vectors_iff n v).2 (by omega)
    have bt : t ∈ vectors n := (vectors_iff n t).2 (by omega)
    exact ⟨(u,v),⟨u,⟨bu,hu⟩,v,⟨⟨bv,hv⟩,hd,hl⟩,rfl⟩,⟨t,bt,rfl,rfl,rfl⟩,hh,ho,hx,hy⟩

open Classical in
private lemma count_eq (n : ℕ) : count n = ((records n).map (Quotient.mk congruence)).toFinset.card := by
  classical
  unfold count
  have h : {q : Quotient congruence | ∃ p, genuine n p ∧ Quotient.mk congruence (record p) = q} =
      (↑((records n).map (Quotient.mk congruence)).toFinset : Set _) := by
    ext q
    simp only [Set.mem_ofPred_eq,Finset.mem_coe,List.mem_toFinset,List.mem_map,records,List.mem_eraseDups]
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨record p,⟨p,(enumerates n p).2 hp,rfl⟩,rfl⟩
    · rintro ⟨q',⟨p,hp,rfl⟩,rfl⟩
      exact ⟨p,(enumerates n p).1 hp,rfl⟩
  rw [h,Set.ncard_coe_finset]
end Shore

namespace Shore
open OMA.S_oeis_a272459
private def catalog : List Distances :=
  [⟨1,17,20,20,17,9⟩,
   ⟨1,10,13,13,10,9⟩,
   ⟨1,5,8,8,5,9⟩,
   ⟨1,2,5,5,2,9⟩,
   ⟨4,17,25,25,17,16⟩,
   ⟨4,10,18,18,10,16⟩,
   ⟨4,5,13,13,5,16⟩,
   ⟨4,2,10,10,2,16⟩,
   ⟨2,13,17,17,13,8⟩,
   ⟨2,5,9,9,5,8⟩,
   ⟨2,1,5,5,1,8⟩,
   ⟨2,10,16,16,10,18⟩,
   ⟨2,4,10,10,4,18⟩,
   ⟨2,9,17,17,9,32⟩,
   ⟨2,5,13,13,5,32⟩,
   ⟨8,5,17,17,5,18⟩,
   ⟨8,1,13,13,1,18⟩,
   ⟨8,4,20,20,4,32⟩,
   ⟨18,1,25,25,1,32⟩]



private def dirPairs : List (V × V) :=
  [((0,1),(0,2)),
   ((0,1),(0,3)),
   ((0,1),(0,4)),
   ((0,2),(0,3)),
   ((0,2),(0,4)),
   ((0,3),(0,4)),
   ((1,-2),(2,-4)),
   ((1,-1),(2,-2)),
   ((1,-1),(3,-3)),
   ((1,-1),(4,-4)),
   ((1,0),(2,0)),
   ((1,0),(3,0)),
   ((1,0),(4,0)),
   ((1,1),(2,2)),
   ((1,1),(3,3)),
   ((1,1),(4,4)),
   ((1,2),(2,4)),
   ((2,-2),(3,-3)),
   ((2,-2),(4,-4)),
   ((2,-1),(4,-2)),
   ((2,0),(3,0)),
   ((2,0),(4,0)),
   ((2,1),(4,2)),
   ((2,2),(3,3)),
   ((2,2),(4,4)),
   ((3,-3),(4,-4)),
   ((3,0),(4,0)),
   ((3,3),(4,4))]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
private theorem four_bases : bases 4 = dirPairs := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2400000 in
private theorem four_records : records 4 = catalog := by
  unfold records placements
  rw [four_bases]
  decide
end Shore
namespace Shore
open OMA.S_oeis_a272459

private def moment (f : ℤ → ℤ) (q : Distances) : ℤ := ∑ i : Fin 4, ∑ j : Fin 4, f (q.atPair i j)

private lemma moment_congruent (f : ℤ → ℤ) (a b : Distances) (h : congruence.r a b) :
    moment f a = moment f b := by
  obtain ⟨e,he⟩ := h
  unfold moment
  simp_rw [he]
  calc
    _ = ∑ i : Fin 4, ∑ j : Fin 4, f (b.atPair (e i) j) :=
      Finset.sum_congr rfl fun i _ => Equiv.sum_comp e (fun j => f (b.atPair (e i) j))
    _ = _ := Equiv.sum_comp e (fun i => ∑ j : Fin 4, f (b.atPair i j))

private def moments (q : Distances) : ℤ × ℤ := (moment id q,moment (fun x => x^2) q)

private def classMoments : Quotient congruence → ℤ × ℤ :=
  Quotient.lift moments fun a b h => Prod.ext (moment_congruent id a b h) (moment_congruent (fun x => x^2) a b h)

private theorem actual : count 4 = 19 := by
  classical
  rw [count_eq, four_records,List.toFinset_card_of_nodup, List.length_map]
  · decide
  · apply List.Nodup.of_map classMoments
    rw [List.map_map]
    change (catalog.map moments).Nodup
    decide +revert
end Shore

theorem OMA.solution : type_of% @OMA.S_oeis_a272459.main := by
  have h := Shore.actual
  have h₁ : OMA.S_oeis_a272459.first 4 = 30 := by decide
  have h₂ : OMA.S_oeis_a272459.second 4 = 18 := by decide
  exact ⟨h,h₁,h₂,fun q => by have := q 4 (by decide); omega,
    fun q => by have := q 4 (by decide); omega⟩
