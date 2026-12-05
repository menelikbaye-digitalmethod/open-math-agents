import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R2
import Mathlib

/-! # The order-23 five-cycle branch of the extremal catalogue

A homomorphism to the five-cycle partitions the vertices into five fibres. Each successive
fibre product is at least twenty, forcing sizes 4,5,4,5,5 up to rotation. Four cuts of
cost twenty preserve the entire 4-by-5 blocks. Ten cuts of cost twenty-one show that the
omissions in the remaining block form a matching. Its size selects the graph6 record.
The two hypotheses are restricted to edge-maximal graphs, split at minimum degree eight.
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H2_R1
open Finset

/-- The six archive permutations realize the canonical matchings of sizes one, two, three, four, zero and five. -/
lemma raw_geometry :
  let rows : Fin 6 → ℕ := ![
    0x10202010020f41e41e20f17c3ef87af8797c3c3ff007fe007fe003ff0000,
    0x20004140a02802f02f0179fa1ff43bf439fa1c7d780faf00faf007d78000,
    0x208000a0302304603981cdf8cff19bf199f8cc7dcc0fb980fb9807dcc000,
    0x20810000681601c04381e3f877f0ebf0e9f8747de20fbc40fbc407de2000,
    0x20810100801f03e03e01f1f83ff07bf079f83c7df00fbe00fbe007df0000,
    0x34803ad970f000000000000000107fe0ffa0ff907fc3e1f07c3e07c3e03e1f000]
  let bit (word : ℕ) (i j : Fin 23) :=
    let hi := max i.val j.val
    let pos := hi * (hi-1) / 2 + min i.val j.val
    decide (i≠j) && word.testBit (257-pos)
  let side : Fin 23 → Fin 5 := ![0,0,0,0,1,1,1,1,1,2,2,2,2,3,3,3,3,3,4,4,4,4,4]
  let label : Fin 6 → Fin 23 → Fin 23 := ![
    ![15,16,17,18,2,3,4,5,6,19,20,21,22,1,7,8,9,10,0,11,12,13,14],
    ![15,16,17,18,0,1,2,3,4,19,20,21,22,6,8,9,10,11,7,5,12,13,14],
    ![15,16,17,18,0,1,2,3,4,19,20,21,22,6,7,8,11,12,10,9,5,13,14],
    ![15,16,17,18,0,1,2,3,4,19,20,21,22,6,7,8,9,13,12,11,10,5,14],
    ![15,16,17,18,0,1,2,3,4,19,20,21,22,6,7,8,9,10,5,11,12,13,14],
    ![15,16,17,18,10,11,12,13,14,19,20,21,22,1,2,3,4,5,9,8,7,6,0]]
  let deficit : Fin 6 → ℕ := ![1,2,3,4,0,5]
  ∀ k : Fin 6, (∀ i j : Fin 23, label k i = label k j → i = j) ∧
    (∀ i j : Fin 23, bit (rows k) (label k i) (label k j) = true ↔
      (side i+1=side j ∨ side j+1=side i) ∧
      ¬ ((13 ≤ i.val ∧ i.val < 13+deficit k ∧ j.val=i.val+5) ∨
         (13 ≤ j.val ∧ j.val < 13+deficit k ∧ i.val=j.val+5))) := by
  decide +kernel

set_option synthInstance.maxSize 3000 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
/-- The four class cuts count twenty edges each. Flipping a vertex of the heavy block gives a cut of size twenty-one through all five of its heavy edges. -/
lemma cuts_geometry :
  let side : Fin 23 → Fin 5 := ![0,0,0,0,1,1,1,1,1,2,2,2,2,3,3,3,3,3,4,4,4,4,4]
  let base (i j : Fin 23) := side i+1=side j ∨ side j+1=side i
  let small : Fin 4 → ℕ := ![254463,253967,261647,254448]
  let flipped : Fin 10 → ℕ := ![253455,245263,228879,196111,130575,516592,778736,1303024,2351600,4448752]
  let mono (mask : ℕ) := (univ : Finset (Fin 23 × Fin 23)).filter
    (fun z => z.1 < z.2 ∧ base z.1 z.2 ∧ mask.testBit z.1.val = mask.testBit z.2.val)
  (∀ b, (mono (small b)).card = 20) ∧
  (∀ i j : Fin 23, i < j → base i j → ¬(side i=3 ∧ side j=4) →
    ∃ b : Fin 4, (i,j) ∈ mono (small b)) ∧
  (∀ b, (mono (flipped b)).card = 21) ∧
  (∀ i j : Fin 5, (Fin.ofNat 23 (13+i.val),Fin.ofNat 23 (18+j.val)) ∈
    mono (flipped (Fin.ofNat 10 i.val)) ∧
    (Fin.ofNat 23 (13+i.val),Fin.ofNat 23 (18+j.val)) ∈
    mono (flipped (Fin.ofNat 10 (5+j.val)))) := by
  intro side base small flipped mono
  refine ⟨?_,?_,?_,?_⟩ <;> dsimp only [mono,side,base,small,flipped] <;> decide +kernel

/-- Enumerate the edges of a partial matching. Extend its row and column injections to permutations, using the same enumeration for both. -/
lemma matching_normal_form (M : Fin 5 → Fin 5 → Prop)
    (rowUnique : ∀ i j k, M i j → M i k → j=k)
    (colUnique : ∀ i j k, M i k → M j k → i=j) :
    ∃ (t : Fin 6) (u v : Equiv.Perm (Fin 5)), ∀ i j, M (u i) (v j) ↔ i=j ∧ i.val<t.val := by
  classical
  let S := {z : Fin 5 × Fin 5 // M z.1 z.2}
  let a (z : S) : Fin 5 := z.val.1
  let b (z : S) : Fin 5 := z.val.2
  have ai : Function.Injective a := by
    intro x y h
    apply Subtype.ext
    change x.val.1=y.val.1 at h
    apply Prod.ext h
    exact rowUnique _ _ _ x.property (h.symm ▸ y.property)
  have bi : Function.Injective b := by
    intro x y h
    apply Subtype.ext
    change x.val.2=y.val.2 at h
    apply Prod.ext _ h
    exact colUnique _ _ _ x.property (h.symm ▸ y.property)
  have nle : Fintype.card S ≤ 5 := by simpa using Fintype.card_le_of_injective a ai
  let e := Fintype.equivFin S
  let num (z : S) : Fin 5 := (e z).castLE nle
  have ni : Function.Injective num := fun x y h => e.injective (Fin.ext (congrArg (fun z : Fin 5 => z.val) h))
  obtain ⟨u,hu⟩ := Equiv.Perm.exists_extending_pair num a ni ai
  obtain ⟨v,hv⟩ := Equiv.Perm.exists_extending_pair num b ni bi
  refine ⟨⟨Fintype.card S,by omega⟩,u,v,?_⟩
  intro i j
  constructor
  · intro h
    let z : S := ⟨(u i,v j),h⟩
    have hi : num z = i := u.injective (hu z)
    have hj : num z = j := v.injective (hv z)
    refine ⟨hi.symm.trans hj,?_⟩
    rw [←hi]
    exact (e z).isLt
  · rintro ⟨rfl,h⟩
    let z : S := e.symm ⟨i.val,h⟩
    have iz : num z = i := by
      apply Fin.ext
      change (e (e.symm _)).val=i.val
      rw [e.apply_symm_apply]
    rw [←iz,hu,hv]
    exact z.property

/-- Independent permutations of the two five-vertex classes act on the full vertex set, fixing the first thirteen vertices. -/
lemma lift_parts (u v : Equiv.Perm (Fin 5)) :
    let side : Fin 23 → Fin 5 := ![0,0,0,0,1,1,1,1,1,2,2,2,2,3,3,3,3,3,4,4,4,4,4]
    let row (i : Fin 5) := Fin.ofNat 23 (13+i.val)
    let col (i : Fin 5) := Fin.ofNat 23 (18+i.val)
    ∃ e : Equiv.Perm (Fin 23), (∀ i, side (e i)=side i) ∧
      (∀ i, e (row i) = row (u i)) ∧ (∀ i, e (col i) = col (v i)) := by
  intro side row col
  let V := Fin 13 ⊕ (Fin 5 ⊕ Fin 5)
  let pos : V ≃ Fin 23 := (Equiv.sumCongr (Equiv.refl (Fin 13))
    (finSumFinEquiv : Fin 5 ⊕ Fin 5 ≃ Fin 10)).trans finSumFinEquiv
  let mov : Equiv.Perm V := Equiv.sumCongr (Equiv.refl (Fin 13)) (Equiv.sumCongr u v)
  let e := (pos.symm.trans mov).trans pos
  have p : (∀ a : Fin 5, pos (Sum.inr (Sum.inl a)) = row a) ∧
      (∀ a : Fin 5, pos (Sum.inr (Sum.inr a)) = col a) ∧
      (∀ a, side (row a)=3 ∧ side (col a)=4) := by
    dsimp only [pos,row,col,side]
    decide +kernel
  have comm (x : V) : e (pos x) = pos (mov x) := by simp [e]
  have left (a : Fin 5) : e (row a) = row (u a) := by
    rw [←p.1 a,comm,←p.1 (u a)]
    rfl
  have right (a : Fin 5) : e (col a) = col (v a) := by
    rw [←p.2.1 a,comm,←p.2.1 (v a)]
    rfl
  refine ⟨e,?_,left,right⟩
  intro x
  obtain ⟨a,rfl⟩ := pos.surjective x
  rcases a with f | (r | c)
  · rw [comm]
    rfl
  · rw [p.1,left,(p.2.2 _).1,(p.2.2 _).1]
  · rw [p.2.1,right,(p.2.2 _).2,(p.2.2 _).2]

lemma class_geometry :
  let side : Fin 23 → Fin 5 := ![0,0,0,0,1,1,1,1,1,2,2,2,2,3,3,3,3,3,4,4,4,4,4]
  let row (i : Fin 5) := Fin.ofNat 23 (13+i.val)
  let col (i : Fin 5) := Fin.ofNat 23 (18+i.val)
  let diag (t : Fin 6) (i j : Fin 23) :=
    (13 ≤ i.val ∧ i.val < 13+t.val ∧ j.val=i.val+5) ∨
    (13 ≤ j.val ∧ j.val < 13+t.val ∧ i.val=j.val+5)
  (∀ i j, row i=row j → i=j) ∧ (∀ i j, col i=col j → i=j) ∧
  (∀ i : Fin 23, side i+1 ≠ side i) ∧
  (∀ i, (side i=3 → ∃ a, i=row a) ∧ (side i=4 → ∃ a, i=col a)) ∧
  (∀ i, side (row i)=3 ∧ side (col i)=4) ∧
  (∀ t i j, diag t (row i) (col j) ↔ i=j ∧ i.val<t.val) ∧
  (∀ t i j, diag t i j → (side i=3 ∧ side j=4) ∨ (side i=4 ∧ side j=3)) := by
  dsimp only
  decide +kernel

open scoped Classical

/-- All edges of any tight class cut survive. Two missing edges in a single flipped cut would leave at most nineteen. -/
lemma cut_restrictions (K : SimpleGraph (Fin 23)) (side : Fin 23 → Fin 5)
    (small : Fin 4 → ℕ) (flipped : Fin 10 → ℕ) (row col : Fin 5 → Fin 23)
    (ri : Function.Injective row) (ci : Function.Injective col)
    (sub : ∀ i j, K.Adj i j → side i+1=side j ∨ side j+1=side i)
    (lower : ∀ c : Fin 23 → Bool, 20 ≤ ∑ i,∑ j,
      if i<j ∧ K.Adj i j ∧ c i=c j then (1:ℕ) else 0) :
    let B (mask : ℕ) := (univ : Finset (Fin 23 × Fin 23)).filter (fun z =>
      z.1<z.2 ∧ (side z.1+1=side z.2 ∨ side z.2+1=side z.1) ∧
      mask.testBit z.1.val=mask.testBit z.2.val)
    (∀ b, (B (small b)).card=20) →
    (∀ i j : Fin 23, i<j → (side i+1=side j ∨ side j+1=side i) →
      ¬(side i=3 ∧ side j=4) → ∃ b, (i,j) ∈ B (small b)) →
    (∀ b, (B (flipped b)).card=21) →
    (∀ i j : Fin 5, (row i,col j) ∈ B (flipped (Fin.ofNat 10 i.val)) ∧
      (row i,col j) ∈ B (flipped (Fin.ofNat 10 (5+j.val)))) →
    (∀ i j : Fin 23, i<j → (side i+1=side j ∨ side j+1=side i) →
      ¬(side i=3 ∧ side j=4) → K.Adj i j) ∧
    (∀ i j k, ¬ K.Adj (row i) (col j) → ¬ K.Adj (row i) (col k) → j=k) ∧
    (∀ i j k, ¬ K.Adj (row i) (col k) → ¬ K.Adj (row j) (col k) → i=j) := by
  intro B csmall covered cflip touched
  let E (mask : ℕ) := (univ : Finset (Fin 23 × Fin 23)).filter (fun z =>
    z.1<z.2 ∧ K.Adj z.1 z.2 ∧ mask.testBit z.1.val=mask.testBit z.2.val)
  have incl (m) : E m ⊆ B m := by
    intro z h
    obtain ⟨_,lt,adj,eq⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_univ _,lt,sub _ _ adj,eq⟩
  have many (m) : 20 ≤ (E m).card := by
    simpa only [E,card_filter,Fintype.sum_prod_type] using lower (fun i => m.testBit i.val)
  have cannot (b : Fin 10) (x y : Fin 23 × Fin 23) (ne : x ≠ y)
      (hx : x ∈ B (flipped b)) (hy : y ∈ B (flipped b))
      (nx : ¬K.Adj x.1 x.2) (ny : ¬K.Adj y.1 y.2) : False := by
    have le : E (flipped b) ⊆ ((B (flipped b)).erase x).erase y := by
      intro z hz
      have adj := (mem_filter.mp hz).2.2.1
      exact mem_erase.mpr ⟨fun eq => ny (eq ▸ adj),mem_erase.mpr ⟨fun eq => nx (eq ▸ adj),incl _ hz⟩⟩
    have card := card_le_card le
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hy⟩),card_erase_of_mem hx,cflip] at card
    have low := many (flipped b)
    omega
  refine ⟨?_,?_,?_⟩
  · intro i j lt base light
    obtain ⟨b,hb⟩ := covered i j lt base light
    have eq : E (small b) = B (small b) := eq_of_subset_of_card_le (incl _) (by rw [csmall]; exact many _)
    have mem : (i,j) ∈ E (small b) := eq.symm ▸ hb
    exact (mem_filter.mp mem).2.2.1
  · intro i j k mj mk
    by_contra ne
    exact cannot _ _ _ (fun h => ne (ci (congrArg Prod.snd h)))
      (touched i j).1 (touched i k).1 mj mk
  · intro i j k mi mj
    by_contra ne
    exact cannot _ _ _ (fun h => ne (ri (congrArg Prod.fst h)))
      (touched i k).2 (touched j k).2 mi mj

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
/-- Every subgraph of the canonical blow-up whose cuts cost at least twenty is a matching deletion. -/
lemma blowup_classification (K : SimpleGraph (Fin 23)) :
  let side : Fin 23 → Fin 5 := ![0,0,0,0,1,1,1,1,1,2,2,2,2,3,3,3,3,3,4,4,4,4,4]
  (∀ i j, K.Adj i j → side i+1=side j ∨ side j+1=side i) →
  (∀ c : Fin 23 → Bool, 20 ≤ ∑ i,∑ j, if i<j ∧ K.Adj i j ∧ c i=c j then (1:ℕ) else 0) →
  ∃ (t : Fin 6) (e : Equiv.Perm (Fin 23)), ∀ i j,
    K.Adj (e i) (e j) ↔ (side i+1=side j ∨ side j+1=side i) ∧
      ¬ ((13 ≤ i.val ∧ i.val < 13+t.val ∧ j.val=i.val+5) ∨
         (13 ≤ j.val ∧ j.val < 13+t.val ∧ i.val=j.val+5)) := by
  intro side sub lower
  let row (i : Fin 5) := Fin.ofNat 23 (13+i.val)
  let col (i : Fin 5) := Fin.ofNat 23 (18+i.val)
  let base (i j : Fin 23) := side i+1=side j ∨ side j+1=side i
  let heavy (i j : Fin 23) := (side i=3 ∧ side j=4) ∨ (side i=4 ∧ side j=3)
  let diag (t : Fin 6) (i j : Fin 23) :=
    (13 ≤ i.val ∧ i.val < 13+t.val ∧ j.val=i.val+5) ∨
    (13 ≤ j.val ∧ j.val < 13+t.val ∧ i.val=j.val+5)
  obtain ⟨ri,ci,noloop,project,sides,diagonal,diagonalHeavy⟩ := class_geometry
  let small : Fin 4 → ℕ := ![254463,253967,261647,254448]
  let flipped : Fin 10 → ℕ := ![253455,245263,228879,196111,130575,516592,778736,1303024,2351600,4448752]
  obtain ⟨csmall,covered,cflip,touched⟩ := cuts_geometry
  obtain ⟨light,ru,cu⟩ :=
    cut_restrictions K side small flipped row col ri ci sub lower csmall covered cflip touched
  obtain ⟨t,u,v,missing⟩ := matching_normal_form (fun a b => ¬ K.Adj (row a) (col b)) ru cu
  obtain ⟨e,eside,er,ec⟩ := lift_parts u v
  change ∀ i, side (e i)=side i at eside
  change ∀ i, e (row i)=row (u i) at er
  change ∀ i, e (col i)=col (v i) at ec
  change ∀ i, side (row i)=3 ∧ side (col i)=4 at sides
  have base_symm (i j) : base i j ↔ base j i := or_comm
  have heavy_symm (i j) : heavy i j ↔ heavy j i := by
    exact (or_congr and_comm and_comm).trans or_comm
  have diag_symm (i j) : diag t i j ↔ diag t j i := or_comm
  have base_e (i j) : base (e i) (e j) ↔ base i j := by simp only [base,eside]
  have heavy_e (i j) : heavy (e i) (e j) ↔ heavy i j := by simp only [heavy,eside]
  have outside (i j) (bij : base i j) (h : ¬heavy i j) : K.Adj i j := by
    rcases lt_trichotomy i j with lt|rfl|lt
    · exact light i j lt bij (fun z => h (Or.inl z))
    · exact False.elim (noloop i (bij.elim id id))
    · exact (K.adj_comm i j).mpr (light j i lt ((base_symm _ _).mp bij)
        (fun z => h ((heavy_symm _ _).mpr (Or.inl z))))
  have marked (a b : Fin 5) :
      K.Adj (e (row a)) (e (col b)) ↔ base (row a) (col b) ∧ ¬diag t (row a) (col b) := by
    have cross : base (row a) (col b) := by
      apply Or.inl
      rw [(sides a).1,(sides b).2]
      decide
    rw [er,ec,show diag t (row a) (col b) ↔ a=b ∧ a.val<t.val from diagonal t a b]
    have hm := missing a b
    exact ⟨fun h => ⟨cross,fun z => (hm.mpr z) h⟩,fun h => Classical.byContradiction (fun z => h.2 (hm.mp z))⟩
  refine ⟨t,e,?_⟩
  intro i j
  change K.Adj (e i) (e j) ↔ base i j ∧ ¬ diag t i j
  by_cases h : heavy i j
  · rcases h with ⟨i3,j4⟩|⟨i4,j3⟩
    · obtain ⟨a,rfl⟩ := (project i).1 i3
      obtain ⟨b,rfl⟩ := (project j).2 j4
      exact marked a b
    · obtain ⟨b,rfl⟩ := (project i).2 i4
      obtain ⟨a,rfl⟩ := (project j).1 j3
      rw [K.adj_comm,base_symm (col b) (row a),diag_symm (col b) (row a)]
      exact marked a b
  · constructor
    · intro adj
      exact ⟨(base_e _ _).mp (sub _ _ adj),fun z => h (diagonalHeavy t i j z)⟩
    · rintro ⟨b,_⟩
      exact outside _ _ ((base_e _ _).mpr b) (fun z => h ((heavy_e _ _).mp z))

lemma twice_cost (G : SimpleGraph (Fin 23)) (c : Fin 23 → Bool) :
    (∑ i,∑ j, if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) =
    2 * ∑ i,∑ j, if i<j ∧ G.Adj i j ∧ c i=c j then (1:ℕ) else 0 := by
  let w (i j : Fin 23) := if i<j ∧ G.Adj i j ∧ c i=c j then (1:ℕ) else 0
  have split (i j) : (if G.Adj i j ∧ c i=c j then (1:ℕ) else 0)=w i j+w j i := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [w,h,not_lt_of_gt h]
    · simp [w]
    · simp [w,h,not_lt_of_gt h,G.adj_comm j i,eq_comm (a:=c j) (b:=c i)]
  change _ = 2 * ∑ i,∑ j, w i j
  simp_rw [split,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j => w j i)]
  omega

lemma transported_lower (G : SimpleGraph (Fin 23)) (e : Equiv.Perm (Fin 23))
    (lower : ∀ c : Fin 23 → Bool, 20 ≤ ∑ i,∑ j,
      if i<j ∧ G.Adj i j ∧ c i=c j then (1:ℕ) else 0) :
    ∀ c : Fin 23 → Bool, 20 ≤ ∑ i,∑ j,
      if i<j ∧ (G.comap e).Adj i j ∧ c i=c j then (1:ℕ) else 0 := by
  intro c
  let f := c ∘ e.symm
  let w (i j : Fin 23) := if G.Adj i j ∧ f i=f j then (1:ℕ) else 0
  have moved (i j) : (if (G.comap e).Adj i j ∧ c i=c j then (1:ℕ) else 0)=w (e i) (e j) := by
    simp only [w,f,SimpleGraph.comap_adj,Function.comp_apply,Equiv.symm_apply_apply]
  have doubleEq : (∑ i,∑ j, if (G.comap e).Adj i j ∧ c i=c j then (1:ℕ) else 0) = ∑ i,∑ j,w i j := by
    simp_rw [moved]
    calc
      _ = ∑ i,∑ j,w (e i) j := sum_congr rfl fun i _ => Equiv.sum_comp e (w (e i))
      _ = _ := Equiv.sum_comp e (fun i => ∑ j,w i j)
  dsimp only [w] at doubleEq
  have equal := (twice_cost (G.comap e) c).symm.trans (doubleEq.trans (twice_cost G f))
  exact (lower f).trans (Nat.le_of_eq (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) equal.symm))

/-- A class colouring isolates each consecutive pair of fibres. Its monochromatic edges lie in the two ordered rectangles between those fibres. -/
lemma fibre_products (G : SimpleGraph (Fin 23)) (h : Fin 23 → Fin 5)
    (hom : ∀ i j, G.Adj i j → h i+1=h j ∨ h j+1=h i)
    (lower : ∀ c : Fin 23 → Bool, 20 ≤ ∑ i,∑ j,
      if i<j ∧ G.Adj i j ∧ c i=c j then (1:ℕ) else 0) :
    let fibre (k : Fin 5) := (univ : Finset (Fin 23)).filter (fun i => h i=k)
    (∑ k, (fibre k).card)=23 ∧ ∀ k, 20 ≤ (fibre k).card * (fibre (k+1)).card := by
  intro fibre
  have total := sum_card_fiberwise_eq_card_filter (univ : Finset (Fin 23)) (univ : Finset (Fin 5)) h
  refine ⟨by simpa [fibre] using total,?_⟩
  let masks : Fin 5 → ℕ := ![11,9,13,5,10]
  have separated : ∀ k a b : Fin 5, (a+1=b ∨ b+1=a) →
      (masks k).testBit a.val=(masks k).testBit b.val →
      (a=k ∧ b=k+1) ∨ (a=k+1 ∧ b=k) := by
    dsimp only [masks]
    decide +kernel
  intro k
  let c (i : Fin 23) := (masks k).testBit (h i).val
  let pairs := (univ : Finset (Fin 23 × Fin 23)).filter (fun z => G.Adj z.1 z.2 ∧ c z.1=c z.2)
  have sub : pairs ⊆ (fibre k ×ˢ fibre (k+1)) ∪ (fibre (k+1) ×ˢ fibre k) := by
    intro z hz
    obtain ⟨_,adj,mono⟩ := mem_filter.mp hz
    rcases separated k _ _ (hom _ _ adj) mono with ⟨a,b⟩ | ⟨a,b⟩
    · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,a⟩,mem_filter.mpr ⟨mem_univ _,b⟩⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,a⟩,mem_filter.mpr ⟨mem_univ _,b⟩⟩)
  have bound := (card_le_card sub).trans (card_union_le _ _)
  simp only [card_product,mul_comm (fibre (k+1)).card (fibre k).card] at bound
  have ct : pairs.card=2*∑ i,∑ j, if i<j ∧ G.Adj i j ∧ c i=c j then (1:ℕ) else 0 := by
    simpa only [pairs,card_filter,Fintype.sum_prod_type] using twice_cost G c
  have low := lower c
  omega

private lemma first_four (a b c d e : ℕ) (total : a+b+c+d+e=23)
    (ab : 20≤a*b) (cd : 20≤c*d) (ea : 20≤e*a) : 4≤a := by
  by_contra! small
  have a3 : a≤3 := by omega
  have apos : 1≤a := by
    by_contra! zero
    have : a=0 := by omega
    simp [this] at ab
  have b7 : 7≤b := by
    by_contra! low
    have := Nat.mul_le_mul a3 (show b≤6 by omega)
    omega
  have e7 : 7≤e := by
    by_contra! low
    have := Nat.mul_le_mul (show e≤6 by omega) a3
    omega
  have s8 : c+d≤8 := by omega
  have square := Nat.mul_le_mul s8 s8
  zify at cd square
  nlinarith [sq_nonneg ((c:ℤ)-(d:ℤ))]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
set_option synthInstance.maxSize 2400 in
/-- At most twenty-three vertices can support the five product bounds only in this cyclic size pattern. -/
lemma balanced_vector (s : Fin 5 → ℕ) (total : (∑ k, s k)=23)
    (localBound : ∀ k, 20 ≤ s k * s (k+1)) :
    ∃ r : Fin 5, ∀ k, s (k+r) = (![4,5,4,5,5] : Fin 5 → ℕ) k := by
  have eqsum : s 0+s 1+s 2+s 3+s 4=23 := by
    simpa [Fin.sum_univ_succ,add_assoc] using total
  have e01 : 20 ≤ s 0*s 1 := localBound 0
  have e12 : 20 ≤ s 1*s 2 := localBound 1
  have e23 : 20 ≤ s 2*s 3 := localBound 2
  have e34 : 20 ≤ s 3*s 4 := localBound 3
  have e40 : 20 ≤ s 4*s 0 := localBound 4
  have m0 := first_four _ _ _ _ _ eqsum e01 e23 e40
  have m1 := first_four _ _ _ _ _ (show s 1+s 2+s 3+s 4+s 0=23 by omega) e12 e34 e01
  have m2 := first_four _ _ _ _ _ (show s 2+s 3+s 4+s 0+s 1=23 by omega) e23 e40 e12
  have m3 := first_four _ _ _ _ _ (show s 3+s 4+s 0+s 1+s 2=23 by omega) e34 e01 e23
  have m4 := first_four _ _ _ _ _ (show s 4+s 0+s 1+s 2+s 3=23 by omega) e40 e12 e34
  have bounds : ∀ k, 4 ≤ s k ∧ s k ≤ 7 := by
    intro k
    fin_cases k <;> dsimp <;> omega
  let z (k : Fin 5) : Fin 4 := ⟨s k-4,by have := bounds k; omega⟩
  have zv (k) : (z k).val+4=s k := by dsimp [z]; have := bounds k; omega
  have cert : ∀ a b c d e : Fin 4,
      let v : Fin 5 → ℕ := ![a.val+4,b.val+4,c.val+4,d.val+4,e.val+4]
      v 0+v 1+v 2+v 3+v 4=23 → (∀ i, 20≤v i*v (i+1)) →
      ∃ r : Fin 5, ∀ i, v (i+r)=(![4,5,4,5,5] : Fin 5 → ℕ) i := by
    decide +kernel
  let v : Fin 5 → ℕ := ![(z 0).val+4,(z 1).val+4,(z 2).val+4,(z 3).val+4,(z 4).val+4]
  have vs : v=s := by
    funext k
    fin_cases k <;> exact zv _
  have last : v 0+v 1+v 2+v 3+v 4=23 → (∀ i,20≤v i*v (i+1)) →
      ∃ r : Fin 5, ∀ i, v (i+r)=(![4,5,4,5,5] : Fin 5 → ℕ) i :=
    cert (z 0) (z 1) (z 2) (z 3) (z 4)
  rw [vs] at last
  exact last eqsum localBound

set_option maxRecDepth 4000 in
lemma archive_subgraph (G : SimpleGraph (Fin 23)) :
  let rows : Fin 6 → ℕ := ![
    0x10202010020f41e41e20f17c3ef87af8797c3c3ff007fe007fe003ff0000,
    0x20004140a02802f02f0179fa1ff43bf439fa1c7d780faf00faf007d78000,
    0x208000a0302304603981cdf8cff19bf199f8cc7dcc0fb980fb9807dcc000,
    0x20810000681601c04381e3f877f0ebf0e9f8747de20fbc40fbc407de2000,
    0x20810100801f03e03e01f1f83ff07bf079f83c7df00fbe00fbe007df0000,
    0x34803ad970f000000000000000107fe0ffa0ff907fc3e1f07c3e07c3e03e1f000]
  let bit (word : ℕ) (i j : Fin 23) :=
    let hi := max i.val j.val
    let pos := hi * (hi-1) / 2 + min i.val j.val
    decide (i≠j) && word.testBit (257-pos)
  let side : Fin 23 → Fin 5 := ![0,0,0,0,1,1,1,1,1,2,2,2,2,3,3,3,3,3,4,4,4,4,4]
  (∀ i j, G.Adj i j → side i+1=side j ∨ side j+1=side i) →
  (∀ c : Fin 23 → Bool, 20 ≤ ∑ i,∑ j,
    if i<j ∧ G.Adj i j ∧ c i=c j then (1:ℕ) else 0) →
  ∃ (k : Fin 6) (f : Equiv.Perm (Fin 23)), ∀ i j,
    G.Adj (f i) (f j) ↔ bit (rows k) i j=true := by
  intro rows bit side sub lower
  let label : Fin 6 → Fin 23 → Fin 23 := ![
    ![15,16,17,18,2,3,4,5,6,19,20,21,22,1,7,8,9,10,0,11,12,13,14],
    ![15,16,17,18,0,1,2,3,4,19,20,21,22,6,8,9,10,11,7,5,12,13,14],
    ![15,16,17,18,0,1,2,3,4,19,20,21,22,6,7,8,11,12,10,9,5,13,14],
    ![15,16,17,18,0,1,2,3,4,19,20,21,22,6,7,8,9,13,12,11,10,5,14],
    ![15,16,17,18,0,1,2,3,4,19,20,21,22,6,7,8,9,10,5,11,12,13,14],
    ![15,16,17,18,10,11,12,13,14,19,20,21,22,1,2,3,4,5,9,8,7,6,0]]
  let deficit : Fin 6 → ℕ := ![1,2,3,4,0,5]
  obtain ⟨t,e,form⟩ := blowup_classification G sub lower
  have allSizes : ∀ t : Fin 6, ∃ k : Fin 6, deficit k=t.val := by
    dsimp only [deficit]
    decide +kernel
  obtain ⟨k,hk⟩ := allSizes t
  obtain ⟨inj,decode⟩ := raw_geometry k
  let f := Equiv.ofBijective (label k) ((Finite.injective_iff_bijective).mp (show Function.Injective (label k) from fun _ _ h => inj _ _ h))
  let pattern (d : ℕ) (i j : Fin 23) := (side i+1=side j ∨ side j+1=side i) ∧
    ¬ ((13 ≤ i.val ∧ i.val < 13+d ∧ j.val=i.val+5) ∨
       (13 ≤ j.val ∧ j.val < 13+d ∧ i.val=j.val+5))
  have agree (i j : Fin 23) : G.Adj (e i) (e j) ↔ bit (rows k) (f i) (f j)=true := by
    have z : bit (rows k) (f i) (f j) = true ↔ pattern (deficit k) i j := decode i j
    rw [hk] at z
    exact (form i j).trans z.symm
  refine ⟨k,f.symm.trans e,?_⟩
  intro i j
  simpa only [Equiv.trans_apply,Equiv.apply_symm_apply] using agree (f.symm i) (f.symm j)

lemma align_fibres (p q : Fin 23 → Fin 5)
    (size : ∀ k, ((univ : Finset (Fin 23)).filter (fun i => p i=k)).card =
      ((univ : Finset (Fin 23)).filter (fun i => q i=k)).card) :
    ∃ e : Equiv.Perm (Fin 23), ∀ i, q (e i) = p i := by
  classical
  let ren (k : Fin 5) : {i // p i=k} ≃ {i // q i=k} := Fintype.equivOfCardEq
    (by simpa only [Fintype.card_subtype] using size k)
  let e := ((Equiv.sigmaFiberEquiv p).symm.trans (Equiv.sigmaCongrRight ren)).trans (Equiv.sigmaFiberEquiv q)
  exact ⟨e,fun i => (ren (p i) ⟨i,rfl⟩).property⟩

set_option maxRecDepth 4000 in
/-- Completeness of the six archive records for every order-twenty-three graph admitting a homomorphism to the five-cycle. -/
lemma five_cycle_complete (G : SimpleGraph (Fin 23)) (h : Fin 23 → Fin 5)
    (hom : ∀ i j, G.Adj i j → h i+1=h j ∨ h j+1=h i)
    (lower : ∀ c : Fin 23 → Bool, 20 ≤ ∑ i,∑ j,
      if i<j ∧ G.Adj i j ∧ c i=c j then (1:ℕ) else 0) :
  let rows : Fin 6 → ℕ := ![
    0x10202010020f41e41e20f17c3ef87af8797c3c3ff007fe007fe003ff0000,
    0x20004140a02802f02f0179fa1ff43bf439fa1c7d780faf00faf007d78000,
    0x208000a0302304603981cdf8cff19bf199f8cc7dcc0fb980fb9807dcc000,
    0x20810000681601c04381e3f877f0ebf0e9f8747de20fbc40fbc407de2000,
    0x20810100801f03e03e01f1f83ff07bf079f83c7df00fbe00fbe007df0000,
    0x34803ad970f000000000000000107fe0ffa0ff907fc3e1f07c3e07c3e03e1f000]
  let bit (word : ℕ) (i j : Fin 23) :=
    let hi := max i.val j.val
    let pos := hi * (hi-1) / 2 + min i.val j.val
    decide (i≠j) && word.testBit (257-pos)
  ∃ (k : Fin 6) (f : Equiv.Perm (Fin 23)), ∀ i j,
    G.Adj (f i) (f j) ↔ bit (rows k) i j=true := by
  intro rows bit
  let side : Fin 23 → Fin 5 := ![0,0,0,0,1,1,1,1,1,2,2,2,2,3,3,3,3,3,4,4,4,4,4]
  let s (k : Fin 5) := ((univ : Finset (Fin 23)).filter (fun i => h i=k)).card
  obtain ⟨sum,products⟩ := fibre_products G h hom lower
  obtain ⟨r,rotate⟩ := balanced_vector s sum products
  let q (i : Fin 23) := h i-r
  have reference : ∀ k : Fin 5, ((univ : Finset (Fin 23)).filter (fun i => side i=k)).card =
      (![4,5,4,5,5] : Fin 5 → ℕ) k := by
    dsimp only [side]
    decide +kernel
  have size (k : Fin 5) : ((univ : Finset (Fin 23)).filter (fun i => side i=k)).card =
      ((univ : Finset (Fin 23)).filter (fun i => q i=k)).card := by
    rw [reference,←rotate]
    simp only [q,s,sub_eq_iff_eq_add]
  obtain ⟨e,he⟩ := align_fibres side q size
  have rotated (i : Fin 23) : h (e i)=side i+r := sub_eq_iff_eq_add.mp (he i)
  have sub (i j : Fin 23) (a : (G.comap e).Adj i j) :
      side i+1=side j ∨ side j+1=side i := by
    obtain left|right := hom (e i) (e j) a
    · left
      rw [rotated,rotated,add_right_comm] at left
      exact add_right_cancel left
    · right
      rw [rotated,rotated,add_right_comm] at right
      exact add_right_cancel right
  obtain ⟨k,f,ok⟩ := archive_subgraph (G.comap e) sub (transported_lower G e lower)
  exact ⟨k,f.trans e,ok⟩

/-- An edge-maximal triangle-free graph with a vertex of degree at most seven
admits a two-colouring with at most nineteen monochromatic edges. -/
def H1 : Prop := ∀ T : SimpleGraph (Fin 23),
  Maximal (fun B : SimpleGraph (Fin 23) => B.CliqueFree 3) T →
  (∃ v, T.degree v ≤ 7) →
  ∃ c : Fin 23 → Bool, (∑ i,∑ j, if i<j ∧ T.Adj i j ∧ c i=c j then (1:ℕ) else 0) ≤ 19

/-- Among edge-maximal triangle-free graphs of minimum degree at least eight,
those surviving every cut of cost below twenty map to the five-cycle. -/
def H2 : Prop := ∀ T : SimpleGraph (Fin 23),
  Maximal (fun B : SimpleGraph (Fin 23) => B.CliqueFree 3) T →
  (∀ v, 8 ≤ T.degree v) →
  (∀ c : Fin 23 → Bool, 20 ≤ ∑ i,∑ j, if i<j ∧ T.Adj i j ∧ c i=c j then (1:ℕ) else 0) →
  ∃ h : Fin 23 → Fin 5, ∀ i j, T.Adj i j → h i+1=h j ∨ h j+1=h i

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R2.H2 := by
  intro lowDegree highDegree
  unfold OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R2.H2
  intro rows bit G tri cost least
  have lower (c) : 20 ≤ cost c := least.2 (Set.mem_range_self c)
  obtain ⟨T,sub,maximal⟩ := Finite.exists_le_maximal (p:=fun B : SimpleGraph (Fin 23) => B.CliqueFree 3) tri
  have bigger (c : Fin 23 → Bool) :
      20 ≤ ∑ i,∑ j, if i<j ∧ T.Adj i j ∧ c i=c j then (1:ℕ) else 0 := by
    apply (lower c).trans
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    by_cases a : i<j ∧ G.Adj i j ∧ c i=c j
    · rw [if_pos a,if_pos ⟨a.1,sub a.2.1,a.2.2⟩]
    · rw [if_neg a]
      exact Nat.zero_le _
  by_cases low : ∃ v, T.degree v ≤ 7
  · obtain ⟨c,hc⟩ := lowDegree T maximal low
    exact False.elim ((by decide : ¬(20:ℕ) ≤ 19) ((bigger c).trans hc))
  · obtain ⟨h,hom⟩ := highDegree T maximal
      (fun v => by have := not_exists.mp low v; omega) bigger
    exact five_cycle_complete G h (fun i j a => hom i j (sub a)) lower

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R2_H2_R1
