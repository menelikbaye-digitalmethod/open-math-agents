import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
import Mathlib

/-! Reduce e(3,8;27) ≥ 85 to independent-set searches on the nonneighbors
of a minimum-degree vertex. Its neighbors cannot be adjacent. Their contacts
with the remaining vertices form small independent sets with a total edge budget.
An independent set of the remaining vertices can be extended by all the
neighbors whose contact sets it misses.

The neighborhood and edge accounting lemmas below are adapted from
@sturdy4days in the reduction RamseyNumbers.ramsey_number_three_nine.R2. -/

open Finset SimpleGraph
open scoped Classical

namespace Erdos151Sparse27

theorem removed {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ht : G.CliqueFree 3) (v : Fin n) :
    let N := G.neighborFinset v
    let B := Gᶜ.neighborFinset v
    let D := G.induce (B : Set (Fin n))
    D.edgeFinset.card+(∑ i ∈ N, G.degree i) ≤ G.edgeFinset.card := by
  let N := G.neighborFinset v
  let B := Gᶜ.neighborFinset v
  let D := G.induce (B : Set (Fin n))
  let U : Finset (Fin n) := univ
  let W (X Y : Finset (Fin n)) := ∑ i ∈ X, ∑ j ∈ Y, (if G.Adj i j then 1 else 0 : ℕ)
  have flip (X Y) : W X Y = W Y X := by
    unfold W
    rw [Finset.sum_comm]
    simp only [G.adj_comm]
  have partition (X Y) : W X Y + W Xᶜ Y = W U Y := Finset.sum_add_sum_compl X _
  have total (X) : W X U=∑ i ∈ X, G.degree i := by
    simp [W,U,SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
  have vanish : W N N=0 := by
    apply Finset.sum_eq_zero
    intro a ha
    apply Finset.sum_eq_zero
    intro b hb
    have un : ¬G.Adj a b := fun adj => G.isIndepSet_neighborSet_of_triangleFree ht v
      ((G.mem_neighborFinset _ _).mp ha) ((G.mem_neighborFinset _ _).mp hb) adj.ne adj
    simp [un]
  have inside : B ⊆ Nᶜ := fun i hi => Finset.mem_compl.mpr fun h =>
    ((Gᶜ.mem_neighborFinset _ _).mp hi).2 ((G.mem_neighborFinset _ _).mp h)
  have inc (X Y Z : Finset (Fin n)) (sub : X ⊆ Y) : W X Z ≤ W Y Z :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
  have le : W B B ≤ W Nᶜ Nᶜ :=
    (inc B Nᶜ B inside).trans ((flip Nᶜ B) ▸ inc B Nᶜ Nᶜ inside)
  have db : W B B = 2*D.edgeFinset.card := by
    calc
      W B B = ∑ i : B, ∑ j ∈ B, (if G.Adj i.val j then 1 else 0 : ℕ) :=
        (Finset.sum_coe_sort B _).symm
      _ = ∑ i : B, ∑ j : B, (if D.Adj i j then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro i _
        exact (Finset.sum_coe_sort B (fun j => if G.Adj i.val j then 1 else 0)).symm
      _ = ∑ i : B, D.degree i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
        exact Finset.sum_boole (R:=ℕ) (D.Adj i) univ
      _ = _ := D.sum_degrees_eq_twice_card_edges
  have p1 := partition N U
  have p2 := partition N N
  have p3 := partition N Nᶜ
  have f1 := flip Nᶜ U
  have f2 := flip N U
  have f3 := flip Nᶜ N
  have a := total N
  have b := total U
  have all : (∑ i ∈ U,G.degree i) = 2*G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  change D.edgeFinset.card+(∑ i ∈ N,G.degree i)≤G.edgeFinset.card
  omega

lemma lift_card {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (hi : Gᶜ.CliqueFree 8) (S : Finset (Gᶜ.neighborFinset v))
    (cl : ((G.induce ((Gᶜ.neighborFinset v : Finset V) : Set V))ᶜ).IsClique S) :
    S.card ≤ 6 := by
  classical
  let B := Gᶜ.neighborFinset v
  let f : B ↪ V := Function.Embedding.subtype _
  have free : Gᶜ.IsClique (S.map f) := by
    intro x hx y hy hxy
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    exact ⟨hxy,(cl ha hb (fun h => hxy (congrArg f h))).2⟩
  have hv : v ∉ S.map f := by
    intro hm
    obtain ⟨b,_,eq⟩ := mem_map.mp hm
    exact ((Gᶜ.mem_neighborFinset _ _).mp b.2).ne eq.symm
  have ext : Gᶜ.IsClique (insert v (S.map f)) := free.insert (by
    intro b hb _
    obtain ⟨i,_,rfl⟩ := mem_map.mp hb
    exact (Gᶜ.mem_neighborFinset _ _).mp i.2)
  have lim : (insert v (S.map f)).card < 8 := lt_of_not_ge (fun h =>
    hi.mono h _ ⟨by simpa only [Finset.coe_insert] using ext,rfl⟩)
  rw [card_insert_of_notMem hv,card_map] at lim
  omega

theorem neighborhood_data {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8) :
    let N := G.neighborFinset v
    let B := Gᶜ.neighborFinset v
    let D := G.induce (B : Set V)
    let A (i : N) := (univ : Finset B).filter fun x => G.Adj i.val x.val
    D.CliqueFree 3 ∧ Dᶜ.CliqueFree 7 ∧
      (∀ i, Dᶜ.IsClique (A i)) ∧
      (∀ (J : Finset N) (S : Finset B), Dᶜ.IsClique S → (∀ a ∈ J, Disjoint (A a) S) → J.card+S.card≤7) ∧
      N.card + (∑ a, (A a).card) ≤ ∑ a ∈ N, G.degree a := by
  classical
  let N := G.neighborFinset v
  let B := Gᶜ.neighborFinset v
  let D := G.induce (B : Set V)
  let A (i : N) := (univ : Finset B).filter fun x => G.Adj i.val x.val
  let f : B ↪ V := Function.Embedding.subtype _
  let g : N ↪ V := Function.Embedding.subtype _
  let em : D ↪g G := SimpleGraph.Embedding.comap f G
  have nd (a : N) := (G.mem_neighborFinset v a.val).mp a.2
  have bd (a : B) := (Gᶜ.mem_neighborFinset v a.val).mp a.2
  have split (a : N) (b : B) : a.val≠b.val := fun eq => (bd b).2 (eq ▸ nd a)
  have nr (a b : N) : ¬G.Adj a.val b.val := by
    intro h
    exact G.isIndepSet_neighborSet_of_triangleFree ht v (nd a) (nd b) h.ne h
  change D.CliqueFree 3 ∧ Dᶜ.CliqueFree 7 ∧ (∀ i, Dᶜ.IsClique (A i)) ∧ _ ∧ _
  refine ⟨CliqueFree.comap em.isContained ht,?_,?_,?_,?_⟩
  · intro S hS
    have h := lift_card G v hi S hS.isClique
    have eq := hS.card_eq
    omega
  · intro i a ha b hb hne
    refine ⟨hne,?_⟩
    intro h
    exact G.isIndepSet_neighborSet_of_triangleFree ht i.val (mem_filter.mp ha).2 (mem_filter.mp hb).2
      (Subtype.val_injective.ne hne) h
  · intro J S cl dis
    let X := J.map g
    let Y := S.map f
    have apart : Disjoint X Y := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨a,_,rfl⟩ := mem_map.mp hx
      obtain ⟨b,_,eq⟩ := mem_map.mp hy
      exact split a b eq.symm
    have sx : Gᶜ.IsClique X := by
      intro u hu w hw hne
      obtain ⟨a,_,rfl⟩ := mem_map.mp hu
      obtain ⟨b,_,rfl⟩ := mem_map.mp hw
      exact ⟨hne,nr a b⟩
    have sy : Gᶜ.IsClique Y := by
      intro u hu w hw hne
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hu
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hw
      exact ⟨hne,(cl ha hb (fun h => hne (congrArg f h))).2⟩
    have cross (u : V) (hu : u∈X) (w : V) (hw : w∈Y) : Gᶜ.Adj u w := by
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hu
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hw
      exact ⟨split a b,fun h => Finset.disjoint_left.mp (dis a ha) (mem_filter.mpr ⟨mem_univ _,h⟩) hb⟩
    have full : Gᶜ.IsClique (X ∪ Y) := by
      intro u hu w hw hne
      rcases hu with hu|hu <;> rcases hw with hw|hw
      · exact sx hu hw hne
      · exact cross _ hu _ hw
      · exact (cross _ hw _ hu).symm
      · exact sy hu hw hne
    have lim : (X ∪ Y).card < 8 := lt_of_not_ge (fun h =>
      hi.mono h _ ⟨by simpa only [Finset.coe_union] using full,rfl⟩)
    rw [card_union_of_disjoint apart,card_map,card_map] at lim
    omega
  · have each (a : N) : 1 + (A a).card ≤ G.degree a.val := by
      let Y := (A a).map f
      have nv : v ∉ Y := by
        rintro mem
        obtain ⟨b,_,eq⟩ := mem_map.mp mem
        exact (bd b).1 eq.symm
      have sub : insert v Y ⊆ G.neighborFinset a.val := by
        intro w hw
        rcases mem_insert.mp hw with rfl|mem
        · exact (G.mem_neighborFinset _ _).mpr (nd a).symm
        · obtain ⟨b,hb,rfl⟩ := mem_map.mp mem
          exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp hb).2
      have le := card_le_card sub
      rw [card_insert_of_notMem nv,card_map,G.card_neighborFinset_eq_degree] at le
      omega
    have total := Finset.sum_le_sum (s := (univ : Finset N)) (fun a _ => each a)
    change N.card + (∑ a : N,(A a).card) ≤ ∑ a ∈ N,G.degree a
    rw [← Finset.sum_coe_sort N (fun i => G.degree i)]
    simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.mul_one,
      Fintype.card_coe,Nat.cast_id] using total



theorem row_card {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ht : G.CliqueFree 3) (v : Fin n) :
    let N := G.neighborFinset v
    let B := Gᶜ.neighborFinset v
    let A (i : N) := (univ : Finset B).filter (fun x => G.Adj i.val x.val)
    ∀ i : N, (A i).card+1=G.degree i.val := by
  intro N B A i
  let f : B ↪ Fin n := ⟨Subtype.val,Subtype.val_injective⟩
  have root := (G.mem_neighborFinset ..).mp i.property
  have eq : (A i).map f=(G.neighborFinset i.val).erase v := by
    ext y
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_map.mp h
      exact mem_erase.mpr ⟨((Gᶜ.mem_neighborFinset ..).mp x.property).ne.symm,
        (G.mem_neighborFinset ..).mpr (mem_filter.mp hx).2⟩
    · intro h
      obtain ⟨ne,ha⟩ := mem_erase.mp h
      have adj := (G.mem_neighborFinset ..).mp ha
      have notAdj : ¬G.Adj v y := fun hit =>
        G.isIndepSet_neighborSet_of_triangleFree ht v root hit adj.ne adj
      exact mem_map.mpr ⟨⟨y,(Gᶜ.mem_neighborFinset ..).mpr ⟨ne.symm,notAdj⟩⟩,
        mem_filter.mpr ⟨mem_univ _,adj⟩,rfl⟩
  rw [←card_map (f:=f) (s:=A i),eq,card_erase_add_one ((G.mem_neighborFinset ..).mpr root.symm)]
  rfl

end Erdos151Sparse27

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1

/-- A minimum degree at most four leaves at least 22 vertices. For larger bases the separately proved bound R(3,7) ≤ 23 excludes the given hypotheses. -/
def H1 : Prop :=
  ∀ (I V : Type) [Fintype I] [Fintype V] [DecidableEq V],
    Fintype.card I ≤ 4 → Fintype.card V + Fintype.card I = 26 →
    ∀ (D : SimpleGraph V) [DecidableRel D.Adj], D.CliqueFree 3 → Dᶜ.CliqueFree 7 →
    ∀ A : I → Finset V,
      (∀ i, Dᶜ.IsClique (A i) ∧ Fintype.card I ≤ (A i).card + 1 ∧ (A i).card ≤ 6) →
      D.edgeFinset.card + Fintype.card I + (∑ i, (A i).card) ≤ 84 →
      ∃ S : Finset V, Dᶜ.IsClique S ∧
        8 ≤ S.card + ((univ : Finset I).filter (fun i => Disjoint (A i) S)).card

/-- Five neighbors leave a 21-vertex base. Each of the five contact sets has size four to six. -/
def H2 : Prop :=
  ∀ (I V : Type) [Fintype I] [Fintype V] [DecidableEq V],
    Fintype.card I = 5 → Fintype.card V + Fintype.card I = 26 →
    ∀ (D : SimpleGraph V) [DecidableRel D.Adj], D.CliqueFree 3 → Dᶜ.CliqueFree 7 →
    ∀ A : I → Finset V,
      (∀ i, Dᶜ.IsClique (A i) ∧ Fintype.card I ≤ (A i).card + 1 ∧ (A i).card ≤ 6) →
      D.edgeFinset.card + Fintype.card I + (∑ i, (A i).card) ≤ 84 →
      ∃ S : Finset V, Dᶜ.IsClique S ∧
        8 ≤ S.card + ((univ : Finset I).filter (fun i => Disjoint (A i) S)).card

/-- Six neighbors leave a 20-vertex base. Each of the six contact sets has size five or six. -/
def H3 : Prop :=
  ∀ (I V : Type) [Fintype I] [Fintype V] [DecidableEq V],
    Fintype.card I = 6 → Fintype.card V + Fintype.card I = 26 →
    ∀ (D : SimpleGraph V) [DecidableRel D.Adj], D.CliqueFree 3 → Dᶜ.CliqueFree 7 →
    ∀ A : I → Finset V,
      (∀ i, Dᶜ.IsClique (A i) ∧ Fintype.card I ≤ (A i).card + 1 ∧ (A i).card ≤ 6) →
      D.edgeFinset.card + Fintype.card I + (∑ i, (A i).card) ≤ 84 →
      ∃ S : Finset V, Dᶜ.IsClique S ∧
        8 ≤ S.card + ((univ : Finset I).filter (fun i => Disjoint (A i) S)).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  classical
  intro h4 h5 h6 G ht hdegree
  by_contra! hn
  have ind : Gᶜ.CliqueFree 8 := fun s hs => hn s ((G.isNClique_compl).mp hs)
  have sumlow : (∑ x, G.degree x) < 170 := by
    simpa only [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter] using hdegree
  have edges : G.edgeFinset.card ≤ 84 := by
    have hh := G.sum_degrees_eq_twice_card_edges
    omega
  obtain ⟨v, _, small⟩ := univ.exists_min_image (fun x : Fin 27 => G.degree x) univ_nonempty
  have minD (w : Fin 27) : G.degree v ≤ G.degree w := small w (mem_univ _)
  have d6 : G.degree v ≤ 6 := by
    by_contra! large
    have := sum_le_sum (s := (univ : Finset (Fin 27))) (f := fun _ => 7)
      (g := fun w => G.degree w) (fun w _ => (Nat.succ_le_of_lt large).trans (minD w))
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    omega
  have cap (w : Fin 27) : G.degree w ≤ 7 := by
    by_contra! bad
    apply ind.mono bad (G.neighborFinset w)
    refine ⟨?_, rfl⟩
    rw [G.coe_neighborFinset, G.isClique_compl]
    exact G.isIndepSet_neighborSet_of_triangleFree ht w
  let N := G.neighborFinset v
  let B := Gᶜ.neighborFinset v
  let D := G.induce (B : Set (Fin 27))
  let A (i : N) := (univ : Finset B).filter (fun x => G.Adj i.val x.val)
  have cN : Fintype.card N = G.degree v := Fintype.card_coe _
  have csum : Fintype.card B + Fintype.card N = 26 := by
    rw [cN, Fintype.card_coe]
    change Gᶜ.degree v + G.degree v = 26
    rw [G.degree_compl, Fintype.card_fin]
    have := cap v
    omega
  obtain ⟨td, idp, indepRows, covers, rowSum⟩ := Erdos151Sparse27.neighborhood_data G v ht ind
  have rowbounds (i : N) : Dᶜ.IsClique (A i) ∧ Fintype.card N ≤ (A i).card+1 ∧ (A i).card ≤ 6 := by
    have equality : (A i).card + 1 = G.degree i.val := Erdos151Sparse27.row_card G ht v i
    exact ⟨indepRows i, cN.trans_le ((minD _).trans_eq equality.symm), by have := cap i.val; omega⟩
  have budget : D.edgeFinset.card + Fintype.card N + (∑ i, (A i).card) ≤ 84 := by
    have h := Erdos151Sparse27.removed G ht v
    change D.edgeFinset.card + (∑ w ∈ N, G.degree w) ≤ G.edgeFinset.card at h
    change N.card + (∑ i, (A i).card) ≤ ∑ w ∈ N, G.degree w at rowSum
    rw [Fintype.card_coe]
    omega
  have wit : ∃ S : Finset B, Dᶜ.IsClique S ∧
      8 ≤ S.card + ((univ : Finset N).filter (fun i => Disjoint (A i) S)).card := by
    by_cases hN : Fintype.card N ≤ 4
    · exact h4 N B hN csum D td idp A rowbounds budget
    by_cases hN' : Fintype.card N = 5
    · exact h5 N B hN' csum D td idp A rowbounds budget
    exact h6 N B (by omega) csum D td idp A rowbounds budget
  obtain ⟨S, hs, hbig⟩ := wit
  have lim := covers ((univ : Finset N).filter (fun i => Disjoint (A i) S)) S hs
    (fun i hi => (mem_filter.mp hi).2)
  have impossible : 8 ≤ 7 := hbig.trans (by simpa only [Nat.add_comm] using lim)
  omega

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
