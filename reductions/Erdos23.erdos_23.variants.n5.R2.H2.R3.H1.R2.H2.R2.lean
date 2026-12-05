import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R2
import Mathlib

/-! For a maximal triangle-free graph on 22 vertices, any remaining obstruction
has 43 to 99 edges, maximum degree at most eleven, and at least three distinct
neighborhood classes in the neighborhood of each vertex.

Averaging two extensions of a dense nine-vertex complement handles degree
twelve. A neighborhood cut and Mantel handle larger degrees. The sparse
averaging argument is adapted from the order-25 upstream reduction. -/

/- A degree-two neighborhood class forces a homomorphism to a five-cycle. -/
namespace Erdos23LowDegree

open Finset SimpleGraph
open scoped Classical BigOperators

private theorem triangle {V : Type*} {G : SimpleGraph V} (tri : G.CliqueFree 3)
    {a b c : V} (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) : False :=
  tri _ (is3Clique_triple_iff.mpr ⟨ab, ac, bc⟩)

theorem common_neighbor {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (maximal : Maximal (fun G : SimpleGraph V => G.CliqueFree 3) G)
    {u v : V} (ne : u ≠ v) (nonedge : ¬ G.Adj u v) :
    ∃ w, G.Adj u w ∧ G.Adj v w := by
  classical
  obtain ⟨S, uNotS, vNotS, hu, hv⟩ :=
    SimpleGraph.exists_of_maximal_cliqueFree_not_adj (n := 2) maximal ne nonedge
  have rest : S.Nonempty := by
    by_contra h
    have empty : S = ∅ := not_nonempty_iff_eq_empty.mp h
    have card := hu.card_eq
    simp [empty] at card
  obtain ⟨w, hw⟩ := rest
  have uw : u ≠ w := fun eq => uNotS (eq ▸ hw)
  have vw : v ≠ w := fun eq => vNotS (eq ▸ hw)
  exact ⟨w, hu.isClique (by simp) (by simp [hw]) uw,
    hv.isClique (by simp) (by simp [hw]) vw⟩

private theorem twin_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V}
    (same : G.neighborFinset u = G.neighborFinset v) (w : V) :
    G.Adj u w ↔ G.Adj v w := by
  simpa only [G.mem_neighborFinset] using
    (show w ∈ G.neighborFinset u ↔ w ∈ G.neighborFinset v by rw [same])

private def cycleEdges : Finset (Fin 5 × Fin 5) := {(0,1),(1,2),(2,3),(3,4),(0,4)}

/-- If two distinct neighborhood classes cover the neighbors of one vertex,
maximal triangle-freeness forces all edges to respect a five-cycle partition. -/
theorem maps_to_cycle {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (maximal : Maximal (fun G : SimpleGraph V => G.CliqueFree 3) G)
    {x y z : V} (xy : G.Adj x y) (xz : G.Adj x z)
    (different : G.neighborFinset y ≠ G.neighborFinset z)
    (neighbors : ∀ v, G.Adj x v →
      G.neighborFinset v = G.neighborFinset y ∨ G.neighborFinset v = G.neighborFinset z) :
    ∃ f : V → Fin 5, ∀ u v, G.Adj u v →
      (f u,f v) ∈ cycleEdges ∨ (f v,f u) ∈ cycleEdges := by
  classical
  let A (u : V) := G.neighborFinset u = G.neighborFinset y
  let B (u : V) := G.neighborFinset u = G.neighborFinset z
  let L (u : V) := G.Adj y u
  let R (u : V) := G.Adj z u
  let f (u : V) : Fin 5 :=
    if A u then 1 else if B u then 4 else if L u then (if R u then 0 else 2) else 3
  have yz : ¬ G.Adj y z := fun h => triangle maximal.1 xy xz h
  have separate (u : V) (a : A u) (b : B u) : False := different (a.symm.trans b)
  have Aabsent (u : V) (h : A u) : ¬ L u ∧ ¬ R u := by
    exact ⟨fun e => G.irrefl ((twin_adj h y).mp e.symm),
      fun e => yz ((twin_adj h z).mp e.symm)⟩
  have Babsent (u : V) (h : B u) : ¬ L u ∧ ¬ R u := by
    exact ⟨fun e => yz ((twin_adj h y).mp e.symm).symm,
      fun e => G.irrefl ((twin_adj h z).mp e.symm)⟩
  have cover (u : V) (notA : ¬ A u) (notB : ¬ B u) : L u ∨ R u := by
    by_cases eq : u=x
    · subst u
      exact Or.inl xy.symm
    · have no : ¬ G.Adj x u := fun h => (neighbors u h).elim notA notB
      obtain ⟨w,xw,uw⟩ := common_neighbor maximal (Ne.symm eq) no
      rcases neighbors w xw with before | after
      · exact Or.inl ((twin_adj before u).mp uw.symm)
      · exact Or.inr ((twin_adj after u).mp uw.symm)
  have leftEdges (u v : V) (A_u : A u) (edge : G.Adj u v) :
      (f u,f v) ∈ cycleEdges ∨ (f v,f u) ∈ cycleEdges := by
    have L_v : L v := (twin_adj A_u v).mp edge
    have notA : ¬ A v := fun h => (Aabsent v h).1 L_v
    have notB : ¬ B v := fun h => (Babsent v h).1 L_v
    by_cases right : R v <;> simp [f,A_u,notA,notB,L_v,right,cycleEdges]
  have rightEdges (u v : V) (B_u : B u) (edge : G.Adj u v) :
      (f u,f v) ∈ cycleEdges ∨ (f v,f u) ∈ cycleEdges := by
    have notA_u : ¬ A u := fun h => separate u h B_u
    have R_v : R v := (twin_adj B_u v).mp edge
    have notA : ¬ A v := fun h => (Aabsent v h).2 R_v
    have notB : ¬ B v := fun h => (Babsent v h).2 R_v
    by_cases left : L v <;> simp [f,B_u,notA_u,notA,notB,R_v,left,cycleEdges]
  refine ⟨f, ?_⟩
  intro u v edge
  by_cases au : A u
  · exact leftEdges u v au edge
  by_cases bu : B u
  · exact rightEdges u v bu edge
  by_cases av : A v
  · exact (leftEdges v u av edge.symm).symm
  by_cases bv : B v
  · exact (rightEdges v u bv edge.symm).symm
  rcases cover u au bu with lu | ru
  · have nl : ¬ L v := fun lv => triangle maximal.1 lu lv edge
    have rv := (cover v av bv).resolve_left nl
    have nr : ¬ R u := fun r => triangle maximal.1 r rv edge
    simp [f,au,bu,av,bv,lu,nl,nr,cycleEdges]
  · have nr : ¬ R v := fun rv => triangle maximal.1 ru rv edge
    have lv := (cover v av bv).resolve_right nr
    have nl : ¬ L u := fun lu => triangle maximal.1 lu lv edge
    simp [f,au,bu,av,bv,nr,lv,nl,cycleEdges]


private theorem neighbor_weight {u v a b : ℕ} (small : u≤a) (prod : 17≤u*v)
    (cutoff : a*(b-1)<17) : b≤v := by
  by_contra h
  have bound : u*v≤a*(b-1) := Nat.mul_le_mul small (by omega)
  omega

private theorem impossible_two_small {a b c d e : ℕ}
    (aPos : 0<a) (cPos : 0<c) (a4 : a≤4) (c4 : c≤4)
    (b5 : 5≤b) (d5 : 5≤d) (e5 : 5≤e)
    (total : a+b+c+d+e≤22) (ab : 17≤a*b) (bc : 17≤b*c)
    (cd : 17≤c*d) (ea : 17≤e*a) : False := by
  have cb : 17≤c*b := by simpa only [Nat.mul_comm] using bc
  have ae : 17≤a*e := by simpa only [Nat.mul_comm] using ea
  have small3 : a≤3 ∨ c≤3 := by omega
  have small2 : a≤2 ∨ c≤2 := by
    rcases small3 with ha | hc
    · have b6 := neighbor_weight ha ab (by decide : 3*(6-1)<17)
      have e6 := neighbor_weight ha ae (by decide : 3*(6-1)<17)
      omega
    · have b6 := neighbor_weight hc cb (by decide : 3*(6-1)<17)
      have d6 := neighbor_weight hc cd (by decide : 3*(6-1)<17)
      omega
  rcases small2 with ha | hc
  · have b9 := neighbor_weight ha ab (by decide : 2*(9-1)<17)
    have e9 := neighbor_weight ha ae (by decide : 2*(9-1)<17)
    omega
  · have b9 := neighbor_weight hc cb (by decide : 2*(9-1)<17)
    have d9 := neighbor_weight hc cd (by decide : 2*(9-1)<17)
    omega

private theorem impossible_cycle {a b c d e : ℕ} (small : a≤4)
    (total : a+b+c+d+e≤22) (ab : 17≤a*b) (bc : 17≤b*c)
    (cd : 17≤c*d) (de : 17≤d*e) (ea : 17≤e*a) : False := by
  have aPos : 0<a := Nat.pos_of_ne_zero (by intro h; simp [h] at ab)
  have cPos : 0<c := Nat.pos_of_ne_zero (by intro h; simp [h] at cd)
  have dPos : 0<d := Nat.pos_of_ne_zero (by intro h; simp [h] at de)
  have ae : 17≤a*e := by simpa only [Nat.mul_comm] using ea
  have b5 := neighbor_weight small ab (by decide : 4*(5-1)<17)
  have e5 := neighbor_weight small ae (by decide : 4*(5-1)<17)
  by_cases cb : 5≤c <;> by_cases db : 5≤d
  · by_cases a3 : a≤3
    · have b6 := neighbor_weight a3 ab (by decide : 3*(6-1)<17)
      have e6 := neighbor_weight a3 ae (by decide : 3*(6-1)<17)
      omega
    · omega
  · exact impossible_two_small aPos dPos small (by omega) e5 cb b5 (by omega) ae
      (by simpa only [Nat.mul_comm] using de)
      (by simpa only [Nat.mul_comm] using cd)
      (by simpa only [Nat.mul_comm] using ab)
  · exact impossible_two_small aPos cPos small (by omega) b5 db e5 total ab bc cd ea
  · have lower : c*d≤4*4 := Nat.mul_le_mul (by omega) (by omega)
    omega

private theorem cheap_cycle_edge (w : Fin 5 → ℕ) (mass : ∑ i,w i=22) :
    ∃ e∈cycleEdges, w e.1*w e.2≤16 := by
  classical
  by_contra! all
  have h01 := all (0,1) (by decide)
  have h12 := all (1,2) (by decide)
  have h23 := all (2,3) (by decide)
  have h34 := all (3,4) (by decide)
  have h04 := all (0,4) (by decide)
  change 16 < w 0*w 1 at h01
  change 16 < w 1*w 2 at h12
  change 16 < w 2*w 3 at h23
  change 16 < w 3*w 4 at h34
  change 16 < w 0*w 4 at h04
  have h40 : 17≤w 4*w 0 := by rw [Nat.mul_comm]; omega
  have sum : w 0+w 1+w 2+w 3+w 4=22 := by
    simpa [Fin.sum_univ_succ, Nat.add_assoc] using mass
  have low : ∃ i,w i≤4 := by
    by_contra! none
    have lower : (∑ i : Fin 5, (5:ℕ)) ≤ ∑ i,w i :=
      Finset.sum_le_sum fun i _ => none i
    simp [mass] at lower
  obtain ⟨i,hi⟩ := low
  fin_cases i
  · exact impossible_cycle (a:=w 0) (b:=w 1) (c:=w 2) (d:=w 3) (e:=w 4) hi (by omega) h01 h12 h23 h34 h40
  · exact impossible_cycle (a:=w 1) (b:=w 2) (c:=w 3) (d:=w 4) (e:=w 0) hi (by omega) h12 h23 h34 h40 h01
  · exact impossible_cycle (a:=w 2) (b:=w 3) (c:=w 4) (d:=w 0) (e:=w 1) hi (by omega) h23 h34 h40 h01 h12
  · exact impossible_cycle (a:=w 3) (b:=w 4) (c:=w 0) (d:=w 1) (e:=w 2) hi (by omega) h34 h40 h01 h12 h23
  · exact impossible_cycle (a:=w 4) (b:=w 0) (c:=w 1) (d:=w 2) (e:=w 3) hi (by omega) h40 h01 h12 h23 h34

private theorem unique_lost_edge :
    ∀ p : Fin 5 × Fin 5, p∈cycleEdges → ∃ m : Fin 32, ∀ e∈cycleEdges,
      (m.val.testBit e.1.val = m.val.testBit e.2.val) ↔ e=p := by
  decide +kernel

private lemma fiber_cut {V : Type*} [DecidableEq V] (W : Finset V) (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → Fin 5) (E : Finset (Fin 5 × Fin 5))
    (hom : ∀ i ∈ W, ∀ j ∈ W, G.Adj i j → (f i,f j)∈E ∨ (f j,f i)∈E)
    (m : ℕ) :
    let w (a : Fin 5) := (W.filter (fun i => f i=a)).card
    (∑ i∈W,∑ j∈W,if G.Adj i j ∧ m.testBit (f i).val=m.testBit (f j).val then (1:ℕ) else 0)
      ≤ 2*(∑ e ∈ E, if m.testBit e.1.val=m.testBit e.2.val then w e.1*w e.2 else 0) := by
  classical
  intro w
  let rect (e : Fin 5 × Fin 5) (i j : V) := if f i=e.1 ∧ f j=e.2 then (1:ℕ) else 0
  let M := E.filter (fun e => m.testBit e.1.val=m.testBit e.2.val)
  have side (e) : (∑ i∈W, ∑ j∈W,rect e i j)=w e.1*w e.2 := by
    have row (i) : (∑ j∈W,rect e i j)=if f i=e.1 then w e.2 else 0 := by
      by_cases h : f i=e.1 <;> simp only [rect,h,true_and,false_and,if_true,if_false,sum_const_zero,w,card_filter]
    simp_rw [row]
    rw [←sum_filter]
    simp [w]
  have point (i) (hi : i∈W) (j) (hj : j∈W) :
      (if G.Adj i j ∧ m.testBit (f i).val=m.testBit (f j).val then 1 else 0) ≤
        ∑ e∈M,(rect e i j+rect e j i) := by
    split
    · rename_i h
      rcases hom i hi j hj h.1 with hE|hE
      · have he : (f i,f j)∈M := mem_filter.mpr ⟨hE,h.2⟩
        apply le_trans _ (single_le_sum (f:=fun e => rect e i j+rect e j i) (fun _ _ => Nat.zero_le _) he)
        simp [rect]
      · have he : (f j,f i)∈M := mem_filter.mpr ⟨hE,h.2.symm⟩
        apply le_trans _ (single_le_sum (f:=fun e => rect e i j+rect e j i) (fun _ _ => Nat.zero_le _) he)
        simp [rect]
    · exact Nat.zero_le _
  calc
    _ ≤ ∑ i∈W, ∑ j∈W, ∑ e∈M,(rect e i j+rect e j i) :=
      sum_le_sum fun i hi => sum_le_sum fun j hj => point i hi j hj
    _ = ∑ e∈M, ∑ i∈W, ∑ j∈W,(rect e i j+rect e j i) := by
      calc
        _ = ∑ i∈W, ∑ e∈M, ∑ j∈W,(rect e i j+rect e j i) := sum_congr rfl fun _ _ => sum_comm
        _ = _ := sum_comm
    _ = ∑ e∈M, 2*(w e.1*w e.2) := by
      apply sum_congr rfl; intro e _
      simp only [sum_add_distrib]
      rw [sum_comm (f:=fun i j => rect e j i),side]; omega
    _ = _ := by rw [←mul_sum]; simp only [M,sum_filter]

private lemma fiber_mass {V : Type*} (W : Finset V) (f : V → Fin 5) :
    (∑ a,(W.filter (fun i => f i=a)).card)=W.card :=
  (card_eq_sum_card_fiberwise (t:=univ) (f:=f) (fun _ _ => mem_univ _)).symm


set_option maxHeartbeats 1000000 in
/-- A 22-vertex graph with a five-cycle quotient admits a cut losing at most sixteen
undirected edges, recorded as 32 in the ordered-pair loss. -/
theorem cycle_cut (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (f : Fin 22 → Fin 5)
    (hom : ∀ i j, G.Adj i j → (f i,f j) ∈ cycleEdges ∨ (f j,f i) ∈ cycleEdges) :
    ∃ c : Fin 22 → Bool, (∑ i,∑ j,if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) ≤ 32 := by
  classical
  let w (a : Fin 5) := (univ.filter (fun i => f i=a)).card
  have mass : ∑ i,w i=22 := by
    simpa only [w, Finset.card_univ, Fintype.card_fin] using fiber_mass univ f
  obtain ⟨e, he, small⟩ := cheap_cycle_edge w mass
  obtain ⟨m, colors⟩ := unique_lost_edge e he
  refine ⟨fun i => m.val.testBit (f i).val, ?_⟩
  have charged := fiber_cut univ G f cycleEdges (fun i _ j _ => hom i j) m.val
  have loss : (∑ p∈cycleEdges, if m.val.testBit p.1.val=m.val.testBit p.2.val then w p.1*w p.2 else 0)
      = w e.1*w e.2 := by
    rw [← sum_filter]
    have filterEq : cycleEdges.filter (fun p => m.val.testBit p.1.val=m.val.testBit p.2.val) = {e} := by
      ext p
      simp only [mem_filter,mem_singleton]
      constructor
      · exact fun h => (colors p h.1).mp h.2
      · intro eq
        subst p
        exact ⟨he,(colors e he).mpr rfl⟩
    rw [filterEq,sum_singleton]
  change _ ≤ 2*(∑ p∈cycleEdges, if m.val.testBit p.1.val=m.val.testBit p.2.val then w p.1*w p.2 else 0) at charged
  rw [loss] at charged
  exact charged.trans (by omega)


private theorem one_neighbor_class (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (maximal : Maximal (fun G : SimpleGraph (Fin 22) => G.CliqueFree 3) G)
    {x y : Fin 22} (xy : G.Adj x y)
    (only : ∀ v, G.Adj x v → G.neighborFinset v=G.neighborFinset y) :
    ∃ c : Fin 22 → Bool, (∑ i,∑ j,if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) = 0 := by
  classical
  let A (i : Fin 22) := G.neighborFinset i=G.neighborFinset y
  let c (i : Fin 22) := decide (A i)
  have joins (i : Fin 22) (outside : ¬ A i) : G.Adj y i := by
    by_cases eq : i=x
    · simpa [eq] using xy.symm
    · have nonedge : ¬ G.Adj x i := fun ed => outside (only i ed)
      obtain ⟨v,xv,iv⟩ := common_neighbor maximal (Ne.symm eq) nonedge
      exact (twin_adj (only v xv) i).mp iv.symm
  have different (i j : Fin 22) (edge : G.Adj i j) : c i≠c j := by
    by_cases ai : A i <;> by_cases aj : A j
    · have yj := (twin_adj ai j).mp edge
      have yy := (twin_adj aj y).mp yj.symm
      exact False.elim (G.irrefl yy)
    · simp [c,ai,aj]
    · simp [c,ai,aj]
    · exact False.elim (triangle maximal.1 (joins i ai) (joins j aj) edge)
  refine ⟨c,?_⟩
  have vanish (i j : Fin 22) :
      (if G.Adj i j ∧ c i=c j then (1:ℕ) else 0)=0 :=
    if_neg (fun h => different i j h.1 h.2)
  simp_rw [vanish]
  simp

set_option maxHeartbeats 1000000 in
/-- If one vertex sees at most two distinct open neighborhoods among its neighbors,
a maximal triangle-free graph on 22 vertices has a cut of ordered loss at most 32. -/
theorem low_neighbor_class_cut (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (maximal : Maximal (fun G : SimpleGraph (Fin 22) => G.CliqueFree 3) G)
    (x : Fin 22)
    (few : ((G.neighborFinset x).image fun i => G.neighborFinset i).card ≤ 2) :
    ∃ c : Fin 22 → Bool, (∑ i,∑ j,if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) ≤ 32 := by
  classical
  let S := (G.neighborFinset x).image fun v => G.neighborFinset v
  have nonempty : S.Nonempty := by
    obtain ⟨y, ne⟩ := exists_ne x
    by_cases edge : G.Adj x y
    · exact ⟨G.neighborFinset y, mem_image_of_mem _ ((G.mem_neighborFinset x _).mpr edge)⟩
    · obtain ⟨w, xw, _⟩ := common_neighbor maximal (Ne.symm ne) edge
      exact ⟨G.neighborFinset w, mem_image_of_mem _ ((G.mem_neighborFinset x _).mpr xw)⟩
  have positive := Finset.card_pos.mpr nonempty
  change S.card ≤ 2 at few
  by_cases one : S.card=1
  · obtain ⟨A, fibers⟩ := Finset.card_eq_one.mp one
    obtain ⟨y, yIn, hy⟩ := mem_image.mp (show A∈S by rw [fibers]; simp)
    have only (v : Fin 22) (xv : G.Adj x v) : G.neighborFinset v=G.neighborFinset y := by
      have hx : G.neighborFinset v∈S :=
        mem_image_of_mem _ ((G.mem_neighborFinset x _).mpr xv)
      rw [fibers, mem_singleton] at hx
      exact hx.trans hy.symm
    obtain ⟨c, zero⟩ := one_neighbor_class G maximal ((G.mem_neighborFinset x _).mp yIn) only
    exact ⟨c,zero.trans_le (by decide)⟩
  · have two : S.card=2 := by omega
    obtain ⟨A,B,diff,fibers⟩ := Finset.card_eq_two.mp two
    obtain ⟨y, yIn, hy⟩ := mem_image.mp (show A∈S by rw [fibers]; simp)
    obtain ⟨z, zIn, hz⟩ := mem_image.mp (show B∈S by rw [fibers]; simp)
    have distinct : G.neighborFinset y≠G.neighborFinset z := by simpa [hy,hz] using diff
    have only (v : Fin 22) (xv : G.Adj x v) :
        G.neighborFinset v=G.neighborFinset y ∨ G.neighborFinset v=G.neighborFinset z := by
      have hx : G.neighborFinset v∈S :=
        mem_image_of_mem _ ((G.mem_neighborFinset x _).mpr xv)
      simpa [fibers,hy,hz] using hx
    obtain ⟨f, hom⟩ := maps_to_cycle maximal ((G.mem_neighborFinset x _).mp yIn)
      ((G.mem_neighborFinset x _).mp zIn) distinct only
    exact cycle_cut G f hom


end Erdos23LowDegree

namespace Erdos23DegreeCut

open Finset SimpleGraph
open scoped BigOperators Classical

theorem neighborhood_loss
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (tri : G.CliqueFree 3) (v : V) :
    let W := (insert v (G.neighborFinset v))ᶜ
    let c (i : V) := decide (G.Adj v i)
    (∑ i,∑ j,if G.Adj i j ∧ c i=c j then (1:ℕ) else 0)
      = 2*(G.induce (W : Set V)).edgeFinset.card := by
  classical
  intro W c
  have hw (i : V) : i ∈ W ↔ i ≠ v ∧ ¬G.Adj v i := by
    simp [W]
  have loss {i j : V} :
      (G.Adj i j ∧ c i=c j) ↔ (i ∈ W ∧ j ∈ W) ∧ G.Adj i j := by
    constructor
    · rintro ⟨ij,same⟩
      have equiv : G.Adj v i ↔ G.Adj v j := by
        by_cases vi : G.Adj v i <;> by_cases vj : G.Adj v j <;> simp_all [c]
      have ni : ¬G.Adj v i := fun vi =>
        tri _ (is3Clique_triple_iff.mpr ⟨vi,equiv.mp vi,ij⟩)
      have nj : ¬G.Adj v j := fun vj => ni (equiv.mpr vj)
      have iv : i ≠ v := fun eq => nj (eq ▸ ij)
      have jv : j ≠ v := fun eq => ni (eq ▸ ij.symm)
      exact ⟨⟨(hw i).mpr ⟨iv,ni⟩,(hw j).mpr ⟨jv,nj⟩⟩,ij⟩
    · rintro ⟨⟨hi,hj⟩,ij⟩
      refine ⟨ij,?_⟩
      simp [c,(hw i).mp hi |>.2,(hw j).mp hj |>.2]
  have restricted (i j : V) :
      (if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) =
        if i∈W then (if j∈W then (if G.Adj i j then 1 else 0) else 0) else 0 := by
    by_cases hi : i∈W <;> by_cases hj : j∈W <;> simp [loss,hi,hj]
  simp_rw [restricted]
  have restrictRow (i : V) :
      (∑ j, if i∈W then (if j∈W then (if G.Adj i j then (1:ℕ) else 0) else 0) else 0) =
        if i∈W then ∑ j∈W, if G.Adj i j then 1 else 0 else 0 := by
    by_cases hi : i ∈ W <;> simp [hi]
  simp_rw [restrictRow]
  rw [←Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter,univ_inter]
  let H := G.induce (W : Set V)
  have inner (i : ↥(W : Set V)) :
      (∑ j∈W,if G.Adj i.val j then (1:ℕ) else 0) = H.degree i := by
    rw [Finset.sum_subtype W (fun _ => Iff.rfl)]
    change (∑ j,if H.Adj i j then (1:ℕ) else 0) = H.degree i
    rw [←Finset.sum_filter,←neighborFinset_eq_filter,Finset.sum_const,
      nsmul_eq_mul,mul_one,card_neighborFinset_eq_degree]
    simp
  rw [Finset.sum_subtype W (fun _ => Iff.rfl)]
  simp_rw [inner]
  exact H.sum_degrees_eq_twice_card_edges

/-- The neighbourhood cut works whenever a vertex has at least thirteen neighbours. -/
theorem high_degree (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (v : Fin 22) (large : 13 ≤ G.degree v) :
    ∃ c : Fin 22 → Bool,(∑ i,∑ j,if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) ≤ 34 := by
  classical
  let W := (insert v (G.neighborFinset v))ᶜ
  let H := G.induce (W : Set (Fin 22))
  have cardW : W.card ≤ 8 := by
    rw [show W=(insert v (G.neighborFinset v))ᶜ from rfl,
      Finset.card_compl,Fintype.card_fin,
      Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),card_neighborFinset_eq_degree]
    omega
  have clean : H.CliqueFree 3 := tri.comap (Embedding.induce (W : Set (Fin 22))).isContained
  have edge_bound := CliqueFree.card_edgeFinset_le (r := 2) clean
  have hc : Fintype.card ↥(W : Set (Fin 22)) = W.card := by simp
  rw [hc] at edge_bound
  have mantel_calc : ∀ n : ℕ, n ≤ 8 →
      (n ^ 2 - (n % 2) ^ 2) * (2 - 1) / (2 * 2) + (n % 2).choose 2 ≤ 16 := by
    intro n hn
    interval_cases n <;> decide
  have edge_bound' := edge_bound.trans (mantel_calc _ cardW)
  refine ⟨fun i => decide (G.Adj v i),?_⟩
  have h := neighborhood_loss G tri v
  change (∑ i,∑ j,if G.Adj i j ∧ decide (G.Adj v i)=decide (G.Adj v j) then (1:ℕ) else 0)
    = 2 * H.edgeFinset.card at h
  rw [h]
  omega


end Erdos23DegreeCut

/- A dense triangle-free graph on nine vertices is bipartite. -/

namespace Erdos23DenseNine
open Finset SimpleGraph
open scoped BigOperators Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R2

private def adj9 (k : Fin 16) (i j : Fin 9) : Bool :=
  (0x2a064074148661078540e00004a01d3410c43414c86c0b80003303c0f4310c3c0f0701c00001303c0f03d0c3c0f0781e00001103c0f03d0e3c0f03c1e00003b01c0741104410f8701c00001b01c0701d04410f8781e00001901c0701d06418f83e1e00000901c0701c07418f83e1f00000f1f881204816018060170000071f881204812058060178000031f88120481204816017c0000f03c0f03c0f7c1f07c1f00000701c0701c0701df87e1f8000fe405014050140501404fe00001004010040100401005fe : ℕ).testBit (100*k.val+10*i.val+j.val)

private lemma cover_nine :
  ∀ G : SimpleGraph (Fin 9),G.CliqueFree 3 →
    ∃ k : Fin 16,∃ f : Equiv.Perm (Fin 9),∀ i j,G.Adj i j → adj9 k (f i) (f j)=true := by
  let g1 (k : Fin 1) (i j : ℕ) := (0x0 : ℕ).testBit (100*k.val+10*i+j)
  let g2 (k : Fin 1) (i j : ℕ) := (0x402 : ℕ).testBit (100*k.val+10*i+j)
  let g3 (k : Fin 1) (i j : ℕ) := (0x100406 : ℕ).testBit (100*k.val+10*i+j)
  let g4 (k : Fin 2) (i j : ℕ) := (0x180902406000000000000000004010040e : ℕ).testBit (100*k.val+10*i+j)
  let g5 (k : Fin 3) (i j : ℕ) := (0x3018090601400000000000000e044110440e000000000000001004010041e : ℕ).testBit (100*k.val+10*i+j)
  let g6 (k : Fin 4) (i j : ℕ) := (0xc0e044110c02c000000000001c0701c380e038000000000007821084210841e000000000000401004010043e : ℕ).testBit (100*k.val+10*i+j)
  let g7 (k : Fin 6) (i j : ℕ) := (0x901c07118380e0700000000007078210846018058000000000307821084211805c000000000701c0701c781e078000000003e10441104411043e000000000100401004010047e : ℕ).testBit (100*k.val+10*i+j)
  let g8 (k : Fin 10) (i j : ℕ) := (0xa8072502321468340580000006c0701c8421078380e0000000640701c86218781e0e0000000240701c07218781e0f00000001c3e10441104c0300b80000000c3e1044110441300bc0000003c0f03c0f3c0f03c0f00000001c0701c0701cf83e0f8000001f88120481204812047e00000004010040100401004fe : ℕ).testBit (100*k.val+10*i+j)
  let g9 (k : Fin 16) (i j : ℕ) := (0x2a064074148661078540e00004a01d3410c43414c86c0b80003303c0f4310c3c0f0701c00001303c0f03d0c3c0f0781e00001103c0f03d0e3c0f03c1e00003b01c0741104410f8701c00001b01c0701d04410f8781e00001901c0701d06418f83e1e00000901c0701c07418f83e1f00000f1f881204816018060170000071f881204812058060178000031f88120481204816017c0000f03c0f03c0f7c1f07c1f00000701c0701c0701df87e1f8000fe405014050140501404fe00001004010040100401005fe : ℕ).testBit (100*k.val+10*i+j)
  have h1 : ∀ G : SimpleGraph (Fin 1),G.CliqueFree 3 →
    ∃ k : Fin 1,∃ f : Equiv.Perm (Fin 1),∀ i j,G.Adj i j → g1 k (f i).val (f j).val=true := by
    intro G _
    exact ⟨0,Equiv.refl _,fun i j h => False.elim (h.ne (Subsingleton.elim i j))⟩
  have h2 := grow_catalog g1 g2 h1 extensions_1
  have h3 := grow_catalog g2 g3 h2 extensions_2
  have h4 := grow_catalog g3 g4 h3 extensions_3
  have h5 := grow_catalog g4 g5 h4 extensions_4
  have h6 := grow_catalog g5 g6 h5 extensions_5
  have h7 := grow_catalog g6 g7 h6 extensions_6
  have h8 := grow_catalog g7 g8 h7 extensions_7
  have h9 := grow_catalog g8 g9 h8 extensions_8
  simpa only [g9,adj9] using h9


private def partitions : Fin 16 → ℕ := ![0,0,7,15,0,0,0,0,0,0,0,0,0,0,0,0]

private def color (k : Fin 16) (i : Fin 9) : Bool := (partitions k).testBit i.val

private lemma dense_templates (k : Fin 16) :
    36 ≤ (∑ i : Fin 9,∑ j : Fin 9,if adj9 k i j then (1:ℕ) else 0) →
    ∀ i j, adj9 k i j=true → color k i≠color k j := by
  revert k
  decide +kernel

theorem dense_nine {V : Type*} [Fintype V] (vertices : Fintype.card V = 9)
    (G : SimpleGraph V) [DecidableRel G.Adj] (tri : G.CliqueFree 3)
    (dense : 18 ≤ G.edgeFinset.card) :
    ∃ c : V → Bool, ∀ i j,G.Adj i j → c i ≠ c j := by
  classical
  let e := Fintype.equivFinOfCardEq vertices
  let I := G.comap e.symm
  have clean : I.CliqueFree 3 := by
    intro S hS
    obtain ⟨i,j,k,ij,ik,jk,_⟩ := is3Clique_iff.mp hS
    exact tri _ (is3Clique_triple_iff.mpr
      ⟨show G.Adj (e.symm i) (e.symm j) from ij,
        show G.Adj (e.symm i) (e.symm k) from ik,
        show G.Adj (e.symm j) (e.symm k) from jk⟩)
  obtain ⟨k,p,map⟩ := cover_nine I clean
  let f := e.trans p
  have hom (i j : V) (edge : G.Adj i j) : adj9 k (f i) (f j) = true :=
    map (e i) (e j) (by simpa [I] using edge)
  have subtotal (i : V) : (∑ j, if G.Adj i j then (1:ℕ) else 0) = G.degree i := by
    rw [←sum_filter,←neighborFinset_eq_filter]
    simp
  have below : 2 * G.edgeFinset.card ≤
      ∑ i : Fin 9, ∑ j : Fin 9, if adj9 k i j then (1:ℕ) else 0 := by
    rw [←G.sum_degrees_eq_twice_card_edges]
    simp_rw [←subtotal]
    calc
      _ ≤ ∑ i : V,∑ j : V,if adj9 k (f i) (f j) then (1:ℕ) else 0 := by
        apply sum_le_sum
        intro i _
        apply sum_le_sum
        intro j _
        by_cases adj : G.Adj i j <;> simp [hom,adj]
      _ = _ := by
        have rows (i : V) := Fintype.sum_equiv f
          (fun j => if adj9 k (f i) (f j) then (1:ℕ) else 0)
          (fun j => if adj9 k (f i) j then (1:ℕ) else 0) (fun _ => rfl)
        simp_rw [rows]
        exact Fintype.sum_equiv f _ _ (fun _ => rfl)
  exact ⟨color k ∘ f, fun i j e => dense_templates k (by omega) _ _ (hom i j e)⟩


end Erdos23DenseNine

namespace Erdos23IndependentExtension

open Finset SimpleGraph
open scoped BigOperators Classical

private theorem row_split {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (f : V → ℕ) :
    (∑ x, f x) = (∑ x∈S, f x) + ∑ x∈Sᶜ,f x :=
  (sum_add_sum_compl S f).symm

/-- Color the independent set one vertex at a time, starting from a proper
coloring of the complement. The ordered loss is twice the chosen charges. -/
theorem independent_extension {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : Finset V)
    (indep : ∀ i∈N, ∀ j∈N, ¬G.Adj i j) (base : V → Bool)
    (proper : ∀ i∉N, ∀ j∉N, G.Adj i j → base i ≠ base j) :
    let charge (i : V) (b : Bool) := ∑ j∈Nᶜ,if G.Adj i j ∧ b=base j then (1:ℕ) else 0
    ∃ c : V → Bool, (∑ i,∑ j,if G.Adj i j ∧ c i=c j then (1:ℕ) else 0)
      = 2*(∑ i∈N, min (charge i false) (charge i true)) := by
  classical
  intro charge
  let selected (i : V) := if charge i false ≤ charge i true then false else true
  let c (i : V) := if i∈N then selected i else base i
  let terms (i j : V) := if G.Adj i j ∧ c i=c j then (1:ℕ) else 0
  have chargeMin (i : V) : charge i (selected i) = min (charge i false) (charge i true) := by
    unfold selected
    split
    · rw [min_eq_left (by assumption)]
    · rw [min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge (by assumption)))]
  have noNN {i j : V} (hi : i∈N) (hj : j∈N) : terms i j = 0 :=
    if_neg fun e => indep i hi j hj e.1
  have noCC {i j : V} (hi : i∈Nᶜ) (hj : j∈Nᶜ) : terms i j = 0 := by
    have ni := mem_compl.mp hi
    have nj := mem_compl.mp hj
    exact if_neg fun e => proper i ni j nj e.1 (by simpa [c,ni,nj] using e.2)
  have cross (i : V) (hi : i∈N) : (∑ j∈Nᶜ,terms i j) = min (charge i false) (charge i true) := by
    rw [←chargeMin]
    unfold charge
    apply sum_congr rfl
    intro j hj
    simp only [terms,c,if_pos hi,if_neg (mem_compl.mp hj)]
  have symmetry (i j : V) : terms i j = terms j i := by
    unfold terms
    apply if_congr
    · exact ⟨fun e => ⟨e.1.symm,e.2.symm⟩,fun e => ⟨e.1.symm,e.2.symm⟩⟩
    · rfl
    · rfl
  refine ⟨c,?_⟩
  change (∑ i,∑ j,terms i j) = _
  rw [row_split N]
  simp_rw [row_split N (terms _),sum_add_distrib]
  have nn : (∑ i∈N,∑ j∈N,terms i j)=0 := by
    calc
      _ = ∑ i∈N,∑ j∈N,0 := sum_congr rfl fun _ hi => sum_congr rfl fun _ hj => noNN hi hj
      _ = 0 := by simp
  have cc : (∑ i∈Nᶜ,∑ j∈Nᶜ,terms i j)=0 := by
    calc
      _ = ∑ i∈Nᶜ,∑ j∈Nᶜ,0 := sum_congr rfl fun _ hi => sum_congr rfl fun _ hj => noCC hi hj
      _ = 0 := by simp
  rw [nn,cc]
  rw [zero_add,add_zero]
  conv_lhs =>
    arg 2
    rw [sum_comm]
    enter [2,i,2,j]
    rw [symmetry]
  have charges := sum_congr rfl cross
  rw [charges]
  omega

end Erdos23IndependentExtension

/- The neighbourhood cut extension bounds degree twelve at order twenty-two. -/
namespace Erdos23DegreeTwelve

open Finset SimpleGraph
open scoped BigOperators Classical
open Erdos23DegreeCut Erdos23DenseNine Erdos23LowDegree Erdos23IndependentExtension

/-- Count ordered adjacencies by their row degrees. -/
private theorem ordered_count {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ i,∑ j,if G.Adj i j then (1:ℕ) else 0) = 2 * G.edgeFinset.card := by
  have row (i : V) : (∑ j,if G.Adj i j then (1:ℕ) else 0)=G.degree i := by
    rw [←sum_filter,←neighborFinset_eq_filter]
    simp
  simp_rw [row]
  exact G.sum_degrees_eq_twice_card_edges

private theorem few_cross_nonedges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → Bool)
    (proper : ∀ i j,G.Adj i j → f i≠f j) (cardV : Fintype.card V=9)
    (dense : 18≤G.edgeFinset.card) :
    let A := univ.filter (fun i => f i=false)
    let B := Aᶜ
    (((A ×ˢ B).filter fun p => ¬G.Adj p.1 p.2).card) ≤ 2 := by
  classical
  intro A B
  have cardAB : A.card+B.card=9 := by
    change A.card+(Aᶜ).card=9
    rw [Finset.card_compl,cardV]
    have incl := card_le_univ A
    omega
  have product : A.card * B.card ≤ 20 := by
    generalize ha : A.card = a at *
    generalize hb : B.card = b at *
    have h : a≤9 := by omega
    interval_cases a <;> omega
  let edges := (A ×ˢ B).filter fun p => G.Adj p.1 p.2
  have edgeRows : edges.card = (∑ i∈A,∑ j∈B,if G.Adj i j then (1:ℕ) else 0) := by
    rw [show edges.card=(∑ p∈A ×ˢ B,if G.Adj p.1 p.2 then (1:ℕ) else 0) by
      simp only [edges,Finset.card_filter],Finset.sum_product]
  have diagA (i j : V) (hi : i∈A) (hj : j∈A) : ¬ G.Adj i j := by
    have ci : f i=false := (mem_filter.mp hi).2
    have cj : f j=false := (mem_filter.mp hj).2
    intro e
    exact proper _ _ e (ci.trans cj.symm)
  have diagB (i j : V) (hi : i∈B) (hj : j∈B) : ¬ G.Adj i j := by
    have ci : f i=true := by simpa [A,B] using hi
    have cj : f j=true := by simpa [A,B] using hj
    intro e
    exact proper _ _ e (ci.trans cj.symm)
  let d (i j : V) := if G.Adj i j then (1:ℕ) else 0
  have hss (i j : V) : d i j = d j i := by simp [d,adj_comm]
  have total : (∑ i,∑ j,d i j) = 2 * edges.card := by
    rw [←sum_add_sum_compl A]
    simp_rw [←sum_add_sum_compl A (d _),sum_add_distrib]
    change (∑ i∈A,∑ j∈A,d i j) + (∑ i∈A,∑ j∈B,d i j) +
      ((∑ i∈B,∑ j∈A,d i j) + ∑ i∈B,∑ j∈B,d i j) = _
    have aa : (∑ i∈A,∑ j∈A,d i j)=0 := by
      calc
        _ = ∑ i∈A,∑ j∈A,0 := sum_congr rfl fun i hi => sum_congr rfl fun j hj =>
          if_neg (diagA _ _ hi hj)
        _ = 0 := by simp
    have bb : (∑ i∈B,∑ j∈B,d i j)=0 := by
      calc
        _ = ∑ i∈B,∑ j∈B,0 := sum_congr rfl fun i hi => sum_congr rfl fun j hj =>
          if_neg (diagB _ _ hi hj)
        _ = 0 := by simp
    have flip : (∑ i∈B,∑ j∈A,d i j) = ∑ i∈A,∑ j∈B,d i j := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => hss j i
    rw [aa,bb,flip]
    change _ + (∑ i∈A,∑ j∈B,d i j) +
      ((∑ i∈A,∑ j∈B,d i j) + _) = _
    rw [show (∑ i∈A,∑ j∈B,d i j)=edges.card from edgeRows.symm]
    omega
  have eq := (ordered_count G).symm.trans total
  have partition := card_filter_add_card_filter_not
    (s:=A ×ˢ B) (p:=fun p => G.Adj p.1 p.2)
  change edges.card+_ = _ at partition
  rw [card_product] at partition
  omega

private theorem simple_min_bound (x y : ℕ) (small : x*y≤2) :
    min x (y+1) + min (x+1) y ≤ (if x=0 ∨ y=0 then 1 else 3) := by
  by_cases h : x=0 ∨ y=0
  · rcases h with hx | hy
    · subst x
      simp
    · subst y
      simp
  · push Not at h
    have smallSide : x≤1 ∨ y≤1 := by
      by_contra! nope
      have bad : 2*2 ≤ x*y := Nat.mul_le_mul (by omega) (by omega)
      omega
    have key : min x (y+1) + min (x+1) y ≤ 3 := by
      rcases smallSide with hx | hy
      · have h₁ := min_le_left x (y+1)
        have h₂ := min_le_left (x+1) y
        omega
      · have h₁ := min_le_right x (y+1)
        have h₂ := min_le_right (x+1) y
        omega
    simpa [h.1,h.2] using key

set_option maxHeartbeats 1000000 in
theorem degree_twelve (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (maximal : Maximal (fun H : SimpleGraph (Fin 22) => H.CliqueFree 3) G)
    (v : Fin 22) (deg : G.degree v=12) :
    ∃ c : Fin 22 → Bool, (∑ i,∑ j,if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) ≤ 34 := by
  classical
  let N := G.neighborFinset v
  let W := (insert v N)ᶜ
  let H := G.induce (W : Set (Fin 22))
  let U := ↥(W : Set (Fin 22))
  have notN : v∉N := G.notMem_neighborFinset_self v
  have cardN : N.card=12 := by simpa [N,card_neighborFinset_eq_degree] using deg
  have cardW : W.card=9 := by
    rw [show W=(insert v N)ᶜ from rfl,Finset.card_compl,Fintype.card_fin,
      Finset.card_insert_of_notMem notN,cardN]
  have cardU : Fintype.card U=9 := by simpa [U] using cardW
  by_cases sparse : H.edgeFinset.card≤17
  · refine ⟨fun i => decide (G.Adj v i),?_⟩
    have eq := neighborhood_loss G maximal.1 v
    change (∑ i,∑ j,if G.Adj i j ∧ decide (G.Adj v i)=decide (G.Adj v j) then (1:ℕ) else 0)
      = 2*H.edgeFinset.card at eq
    rw [eq]
    omega
  have clean : H.CliqueFree 3 := maximal.1.comap (Embedding.induce _).isContained
  obtain ⟨f,proper⟩ := dense_nine cardU H clean (by omega)
  let A : Finset U := univ.filter (fun i => f i=false)
  let B : Finset U := Aᶜ
  let missing := (A ×ˢ B).filter (fun p => ¬H.Adj p.1 p.2)
  have few : missing.card≤2 := few_cross_nonedges H f proper cardU (by omega)
  let left (u : Fin 22) := A.filter (fun i => G.Adj u i.val)
  let right (u : Fin 22) := B.filter (fun i => G.Adj u i.val)
  have xySmall (u : Fin 22) : (left u).card * (right u).card ≤ 2 := by
    rw [←card_product]
    refine (card_le_card ?_).trans few
    intro p hp
    obtain ⟨hl,hr⟩ := mem_product.mp hp
    obtain ⟨ha,ua⟩ := mem_filter.mp hl
    obtain ⟨hb,ub⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,fun ab =>
      maximal.1 _ (is3Clique_triple_iff.mpr ⟨ua,ub,show G.Adj p.1.val p.2.val from ab⟩)⟩
  let bad := (missing.image Prod.fst) ∪ (missing.image Prod.snd)
  have badCard : bad.card≤4 :=
    (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans (by omega))
  have findGood : ∃ i : U, i∉bad := by
    by_contra! all
    have universal : (univ : Finset U) ⊆ bad := fun i _ => all i
    have cmp := card_le_card universal
    rw [card_univ,cardU] at cmp
    omega
  obtain ⟨i,notBad⟩ := findGood
  have iv : i.val ≠ v := by
    have hi : i.val∈W := i.property
    exact fun h => (mem_compl.mp hi) (mem_insert.mpr (Or.inl h))
  have noiv : ¬ G.Adj v i.val := by
    intro h
    have hv : i.val∈insert v N := mem_insert_of_mem ((G.mem_neighborFinset v _).mpr h)
    exact (mem_compl.mp i.property) hv
  obtain ⟨u,vu,iu⟩ := common_neighbor maximal (Ne.symm iv) noiv
  have uN : u∈N := (G.mem_neighborFinset v _).mpr vu
  have oneSide : (left u).card=0 ∨ (right u).card=0 := by
    by_cases hi : i∈A
    · right
      apply card_eq_zero.mpr
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨j,hj⟩
      have il : i∈left u := mem_filter.mpr ⟨hi,iu.symm⟩
      have hh : (i,j)∈missing := by
        refine mem_filter.mpr ⟨mem_product.mpr ⟨hi,(mem_filter.mp hj).1⟩,?_⟩
        intro ij
        exact maximal.1 _ (is3Clique_triple_iff.mpr
          ⟨iu.symm,(mem_filter.mp hj).2,show G.Adj i.val j.val from ij⟩)
      exact notBad (mem_union_left _ (mem_image_of_mem _ hh))
    · left
      apply card_eq_zero.mpr
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨j,hj⟩
      have hiB : i∈B := mem_compl.mpr hi
      have hh : (j,i)∈missing := by
        refine mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hj).1,hiB⟩,?_⟩
        intro ji
        exact maximal.1 _ (is3Clique_triple_iff.mpr
          ⟨(mem_filter.mp hj).2,iu.symm,show G.Adj j.val i.val from ji⟩)
      exact notBad (mem_union_right _ (mem_image_of_mem _ hh))
  have indep (i : Fin 22) (hi : i∈N) (j : Fin 22) (hj : j∈N) : ¬G.Adj i j :=
    fun ij => maximal.1 _ (is3Clique_triple_iff.mpr
      ⟨(G.mem_neighborFinset v _).mp hi,(G.mem_neighborFinset v _).mp hj,ij⟩)
  let base (b : Bool) (j : Fin 22) : Bool := if h : j∈W then f ⟨j,h⟩ else b
  have complement (i : Fin 22) (hi : i∉N) : i=v ∨ i∈W := by
    by_cases e : i=v
    · exact Or.inl e
    · exact Or.inr (by simp [W,e,hi])
  have baseProper (b : Bool) (i : Fin 22) (hi : i∉N)
      (j : Fin 22) (hj : j∉N) (ij : G.Adj i j) : base b i≠base b j := by
    rcases complement i hi with eq | iW
    · exact False.elim (hj ((G.mem_neighborFinset v _).mpr (eq ▸ ij)))
    rcases complement j hj with eq | jW
    · exact False.elim (hi ((G.mem_neighborFinset v _).mpr (eq ▸ ij.symm)))
    simpa only [base,dif_pos iW,dif_pos jW] using proper ⟨i,iW⟩ ⟨j,jW⟩ ij
  have outsideN : Nᶜ = insert v W := by
    ext i
    simp only [mem_compl,mem_insert]
    exact ⟨complement i,fun h => h.elim (fun e => e.symm ▸ notN)
      (fun w => fun inn => (mem_compl.mp w) (mem_insert_of_mem inn))⟩
  have ivW : v∉W := by simp [W]
  let charge (baseV : Bool) (i : Fin 22) (b : Bool) :=
    ∑ j∈Nᶜ,if G.Adj i j ∧ b=base baseV j then (1:ℕ) else 0
  have form (baseV b : Bool) (i : Fin 22) (hi : i∈N) :
      charge baseV i b = (if b=false then (left i).card else (right i).card) +
        (if b=baseV then 1 else 0) := by
    have iv : G.Adj i v := ((G.mem_neighborFinset v _).mp hi).symm
    unfold charge
    rw [outsideN,sum_insert ivW]
    have center : base baseV v=baseV := dif_neg ivW
    rw [center]
    simp only [iv,true_and]
    rw [Finset.sum_subtype W (fun _ => Iff.rfl)]
    have sub : ∀ j : U, (if G.Adj i j.val ∧ b=base baseV j.val then (1:ℕ) else 0)
        = (if G.Adj i j.val ∧ b=f j then (1:ℕ) else 0) := fun j => by
      have hj : j.val∈W := j.property
      simp [base,hj]
    simp_rw [sub]
    cases b
    · rw [←card_filter]
      have eq : (univ.filter fun j : U => G.Adj i j.val ∧ false=f j)=left i := by
        ext j
        cases h : f j <;> simp [left,A,h]
      have count := congrArg Finset.card eq
      simp only [if_true]
      exact (congrArg (fun n => (if false=baseV then 1 else 0)+n) count).trans (Nat.add_comm _ _)
    · rw [←card_filter]
      have eq : (univ.filter fun j : U => G.Adj i j.val ∧ true=f j)=right i := by
        ext j
        cases h : f j <;> simp [right,B,A,h]
      have count := congrArg Finset.card eq
      simp only [Bool.true_eq_false,if_false]
      exact (congrArg (fun n => (if true=baseV then 1 else 0)+n) count).trans (Nat.add_comm _ _)
  obtain ⟨c₀,cut₀⟩ := independent_extension G N indep (base false) (baseProper false)
  obtain ⟨c₁,cut₁⟩ := independent_extension G N indep (base true) (baseProper true)
  let a (i : Fin 22) := min (charge false i false) (charge false i true)
  let b (i : Fin 22) := min (charge true i false) (charge true i true)
  change _ = 2*(∑ i∈N,a i) at cut₀
  change _ = 2*(∑ i∈N,b i) at cut₁
  have local_bound (i : Fin 22) (hi : i∈N) :
      a i+b i ≤ if (left i).card=0 ∨ (right i).card=0 then 1 else 3 := by
    have h := simple_min_bound _ _ (xySmall i)
    simpa only [a,b,form _ _ i hi,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,
      Nat.add_zero,Nat.zero_add,Nat.add_comm] using h
  have otherSum : (∑ i∈N.erase u, (a i+b i)) ≤ 33 := by
    calc
      _ ≤ ∑ _i∈N.erase u,3 := sum_le_sum fun i hi => (local_bound i (mem_of_mem_erase hi)).trans (by split <;> decide)
      _ = 33 := by simp [card_erase_of_mem uN,cardN]
  have bound : (∑ i∈N,a i) + (∑ i∈N,b i) ≤ 34 := by
    rw [←sum_add_distrib,←sum_erase_add _ _ uN]
    have small := local_bound u uN
    simp only [if_pos oneSide] at small
    omega
  by_cases low : (∑ i∈N,a i)≤17
  · exact ⟨c₀,by omega⟩
  · exact ⟨c₁,by omega⟩

end Erdos23DegreeTwelve

/- Averaging neighbourhood cuts handles dense order-22 triangle-free graphs. -/
namespace Erdos23DenseAverage

open Finset SimpleGraph
open scoped BigOperators Classical

private theorem degree_sum_int (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] :
    (∑ i, (G.degree i : ℤ)) = 2 * (G.edgeFinset.card : ℤ) := by
  simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_ofNat] using
    congrArg (fun x : ℕ => (x : ℤ)) G.sum_degrees_eq_twice_card_edges

private theorem cut_as_nonadjacent (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (v : Fin 22) :
    (∑ i,∑ j,if G.Adj i j ∧ decide (G.Adj v i)=decide (G.Adj v j) then (1:ℕ) else 0) =
    ∑ i,∑ j,if G.Adj i j ∧ (¬G.Adj v i ∧ ¬G.Adj v j) then (1:ℕ) else 0 := by
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases edge : G.Adj i j
  · by_cases vi : G.Adj v i <;> by_cases vj : G.Adj v j <;> simp [edge,vi,vj]
    exact False.elim (tri _ (is3Clique_triple_iff.mpr ⟨vi,vj,edge⟩))
  · simp [edge]

private theorem neither_count (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) {i j : Fin 22} (ij : G.Adj i j) :
    (∑ v,if ¬G.Adj v i ∧ ¬G.Adj v j then (1:ℤ) else 0) =
      22 - (G.degree i : ℤ) - (G.degree j : ℤ) := by
  classical
  let N := G.neighborFinset i
  let M := G.neighborFinset j
  have disjoint : Disjoint N M := disjoint_left.mpr (fun v vn vm =>
    tri _ (is3Clique_triple_iff.mpr
      ⟨ij,(G.mem_neighborFinset i v).mp vn,(G.mem_neighborFinset j v).mp vm⟩))
  have comp : (univ.filter fun v => ¬G.Adj v i ∧ ¬G.Adj v j) = (N∪M)ᶜ := by
    ext v
    simp only [mem_filter,mem_univ,true_and,mem_compl,mem_union,not_or,N,M,G.mem_neighborFinset]
    exact ⟨fun h => ⟨fun e => h.1 e.symm,fun e => h.2 e.symm⟩,
      fun h => ⟨fun e => h.1 e.symm,fun e => h.2 e.symm⟩⟩
  rw [←sum_filter,comp,sum_const,nsmul_eq_mul,mul_one]
  have parts : (N∪M)ᶜ.card + G.degree i + G.degree j=22 := by
    have cap := card_le_univ (N∪M)
    rw [card_compl,card_union_of_disjoint disjoint,Fintype.card_fin] at *
    simp only [N,M,card_neighborFinset_eq_degree] at *
    omega
  omega

set_option maxHeartbeats 1000000 in
private theorem average (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) :
    (∑ v : Fin 22,∑ i : Fin 22,∑ j : Fin 22,
      if G.Adj i j ∧ (¬G.Adj v i ∧ ¬G.Adj v j) then (1:ℤ) else 0) =
      44 * (G.edgeFinset.card : ℤ) - 2 * ∑ v : Fin 22,(G.degree v : ℤ)^2 := by
  classical
  let d (i : Fin 22) : ℤ := G.degree i
  let adj (i j : Fin 22) : ℤ := if G.Adj i j then 1 else 0
  have row (i : Fin 22) : (∑ j,adj i j)=d i := by
    unfold adj
    rw [←sum_filter,←G.neighborFinset_eq_filter,sum_const,nsmul_eq_mul,mul_one]
    simp [d,card_neighborFinset_eq_degree]
  have dsum : (∑ i,d i)=2*(G.edgeFinset.card : ℤ) := degree_sum_int G
  let val (v i j : Fin 22) := if G.Adj i j ∧ (¬G.Adj v i ∧ ¬G.Adj v j) then (1:ℤ) else 0
  change (∑ v,∑ i,∑ j,val v i j) = 44*(G.edgeFinset.card:ℤ) - 2 * ∑ v,d v^2
  have pair (i j : Fin 22) : (∑ v,val v i j) = adj i j * (22-d i-d j) := by
    by_cases edge : G.Adj i j
    · simpa only [val,adj,if_pos edge,edge,true_and,one_mul,d] using neither_count G tri edge
    · simp [val,adj,edge]
  have swap (i : Fin 22) : (∑ v,∑ j,val v i j)=∑ j,∑ v,val v i j := sum_comm
  rw [sum_comm]
  simp_rw [swap,pair,mul_sub,sum_sub_distrib]
  have total : (∑ i,∑ j,adj i j * 22) = 44*(G.edgeFinset.card:ℤ) := by
    simp_rw [←sum_mul,row]
    rw [dsum]
    ring
  have square : (∑ i,∑ j,adj i j*d i)=∑ i,d i^2 := by
    simp_rw [←sum_mul,row,pow_two]
  have swapped : (∑ i,∑ j,adj i j*d j)=∑ i,d i^2 := by
    rw [sum_comm,←square]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [show adj j i=adj i j by simp [adj,adj_comm]]
  rw [total,square,swapped]
  ring

set_option maxHeartbeats 1000000 in
theorem dense_cut (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (dense : 100 ≤ G.edgeFinset.card) :
    ∃ c : Fin 22 → Bool,(∑ i,∑ j,if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) ≤ 34 := by
  classical
  by_contra! all
  let d (i : Fin 22) : ℤ := G.degree i
  let m : ℤ := G.edgeFinset.card
  have low (v : Fin 22) :
      (36:ℤ) ≤ ∑ i,∑ j,if G.Adj i j ∧ (¬G.Adj v i ∧ ¬G.Adj v j) then (1:ℤ) else 0 := by
    let c (i : Fin 22) := decide (G.Adj v i)
    have big := all c
    have evens := Erdos23DegreeCut.neighborhood_loss G tri v
    dsimp only at evens
    change 34 < ∑ i,∑ j,if G.Adj i j ∧ decide (G.Adj v i)=decide (G.Adj v j) then (1:ℕ) else 0 at big
    have minLoss : 36 ≤ ∑ i,∑ j,if G.Adj i j ∧ decide (G.Adj v i)=decide (G.Adj v j) then (1:ℕ) else 0 := by omega
    rw [cut_as_nonadjacent G tri v] at minLoss
    simpa only [Nat.cast_sum,Nat.cast_ite,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] using (Int.ofNat_le.mpr minLoss)
  have bigSum := sum_le_sum (s:=(univ : Finset (Fin 22))) (fun v _ => low v)
  rw [average G tri] at bigSum
  norm_num at bigSum
  change 792 ≤ 44*m-2*∑ v,d v^2 at bigSum
  have dsum : (∑ i,d i)=2*m := degree_sum_int G
  have cauchy := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 22)) (fun _ => (1:ℤ)) d
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at cauchy
  rw [dsum] at cauchy
  norm_num at cauchy
  have mdense : 100 ≤ m := Int.ofNat_le.mpr dense
  nlinarith [mul_nonneg (show 0 ≤ m - 100 by omega) (show 0 ≤ m - 21 by omega)]

end Erdos23DenseAverage

/- Extending the two neighbourhoods of a well-chosen edge gives a sparse cut.
The generic averaging and degree arguments are adapted from the upstream
order-25 Erdős 23 reduction. -/
namespace Erdos23SparseAverage
open Finset SimpleGraph
open scoped Classical BigOperators
section
variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma sum_nbhd_deg (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v, ∑ u ∈ G.neighborFinset v, G.degree u = ∑ u, G.degree u ^ 2 := by
  simp_rw [neighborFinset_eq_filter (G := G), Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, sq]
  congr 1
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  congr 1
  ext w
  simp [adj_comm]


lemma mem_eside (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (T : Finset V) (x : V) :
    x ∈ (T ∪ G.neighborFinset u) \ G.neighborFinset v
      ↔ ((x ∈ T ∨ x ∈ G.neighborFinset u) ∧ x ∉ G.neighborFinset v) := by
  simp only [Finset.mem_sdiff, Finset.mem_union]

lemma toggle_count (P : Finset V → Prop) [DecidablePred P] (x : V)
    (hP : ∀ T, P (symmDiff T {x}) ↔ ¬ P T) :
    2 * ((univ : Finset (Finset V)).filter P).card = 2 ^ Fintype.card V := by
  have hAB : ((univ : Finset (Finset V)).filter P).card
      = ((univ : Finset (Finset V)).filter (fun T => ¬ P T)).card := by
    apply Finset.card_nbij' (fun S => symmDiff S {x}) (fun S => symmDiff S {x})
    · intro S hS
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS ⊢
      rw [hP]
      exact not_not.mpr hS
    · intro S hS
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS ⊢
      rw [hP]
      exact hS
    · intro S _
      simp [symmDiff_symmDiff_cancel_right]
    · intro S _
      simp [symmDiff_symmDiff_cancel_right]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Finset V))) P
  rw [Finset.card_univ, Fintype.card_finset] at hsum
  omega

lemma nbhd_disj (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3) {u v : V}
    (huv : G.Adj u v) (x : V) (hxu : x ∈ G.neighborFinset u) : x ∉ G.neighborFinset v := by
  intro hxv
  rw [mem_neighborFinset] at hxu hxv
  exact hG {u, v, x} (is3Clique_triple_iff.2 ⟨huv, hxu, hxv⟩)

open scoped Classical in
lemma edge_count (P : Finset V → Sym2 V → Prop)
    (hP : ∀ S u v, P S s(u, v) ↔ (u ∈ S ↔ v ∈ S))
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v x y : V) (hxy : x ≠ y)
    (hx : x ∉ G.neighborFinset u) (hx' : x ∉ G.neighborFinset v) :
    2 * ((univ : Finset (Finset V)).filter
      (fun T => P ((T ∪ G.neighborFinset u) \ G.neighborFinset v) s(x, y))).card
      = 2 ^ Fintype.card V := by
  apply toggle_count _ x
  intro T
  have hyx : y ≠ x := hxy.symm
  simp only [hP, mem_eside, Finset.mem_symmDiff, Finset.mem_singleton, hyx, hx, hx',
    not_false_eq_true, and_true, or_false, true_and, false_and, and_false, false_or,
    not_true_eq_false]
  tauto

open scoped Classical in
lemma exists_edge_cut (P : Finset V → Sym2 V → Prop)
    (hP : ∀ S u v, P S s(u, v) ↔ (u ∈ S ↔ v ∈ S))
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.CliqueFree 3) {u v : V}
    (huv : G.Adj u v) :
    ∃ S : Finset V, 2 * (G.edgeFinset.filter (P S)).card + G.degree u + G.degree v
      ≤ G.edgeFinset.card + 1 := by
  set N := G.neighborFinset u ∪ G.neighborFinset v with hN
  set E0 := G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ N) with hE0
  set ER := G.edgeFinset.filter (fun e => ¬ ∀ x ∈ e, x ∈ N) with hER
  have hsplit : E0.card + ER.card = G.edgeFinset.card :=
    Finset.card_filter_add_card_filter_not _
  have hu : u ∈ N := by
    rw [hN, Finset.mem_union, mem_neighborFinset, mem_neighborFinset]
    exact Or.inr huv.symm
  have hv : v ∈ N := by
    rw [hN, Finset.mem_union, mem_neighborFinset, mem_neighborFinset]
    exact Or.inl huv
  have hNu : ∀ z, G.Adj u z → z ∈ N := by
    intro z hz
    rw [hN, Finset.mem_union, mem_neighborFinset]
    exact Or.inl hz
  have hNv : ∀ z, G.Adj v z → z ∈ N := by
    intro z hz
    rw [hN, Finset.mem_union, mem_neighborFinset, mem_neighborFinset]
    exact Or.inr hz
  have hinc : G.incidenceFinset u ∪ G.incidenceFinset v ⊆ E0 := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      rw [Finset.mem_union, mem_incidenceFinset, mem_incidenceFinset,
        mk'_mem_incidenceSet_iff, mk'_mem_incidenceSet_iff] at he
      rw [hE0, Finset.mem_filter, mem_edgeFinset, mem_edgeSet]
      rcases he with ⟨hxy, hux | huy⟩ | ⟨hxy, hvx | hvy⟩
      · subst hux
        refine ⟨hxy, fun z hz => ?_⟩
        rw [Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · exact hu
        · exact hNu _ hxy
      · subst huy
        refine ⟨hxy, fun z hz => ?_⟩
        rw [Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · exact hNu _ hxy.symm
        · exact hu
      · subst hvx
        refine ⟨hxy, fun z hz => ?_⟩
        rw [Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · exact hv
        · exact hNv _ hxy
      · subst hvy
        refine ⟨hxy, fun z hz => ?_⟩
        rw [Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · exact hNv _ hxy.symm
        · exact hv
  have hinter : G.incidenceFinset u ∩ G.incidenceFinset v = {s(u, v)} := by
    ext e
    rw [Finset.mem_inter, mem_incidenceFinset, mem_incidenceFinset, Finset.mem_singleton]
    have hset := G.incidenceSet_inter_incidenceSet_of_adj huv
    constructor
    · intro h
      have h' : e ∈ G.incidenceSet u ∩ G.incidenceSet v := h
      rw [hset] at h'
      exact h'
    · intro h
      have h' : e ∈ ({s(u, v)} : Set (Sym2 V)) := h
      rw [← hset] at h'
      exact h'
  have hcard : (G.incidenceFinset u ∪ G.incidenceFinset v).card + 1
      = G.degree u + G.degree v := by
    have := Finset.card_union_add_card_inter (G.incidenceFinset u) (G.incidenceFinset v)
    rw [hinter, Finset.card_singleton, card_incidenceFinset_eq_degree,
      card_incidenceFinset_eq_degree] at this
    exact this
  have hzero : ∀ e ∈ G.edgeFinset, (∀ x ∈ e, x ∈ N) →
      ∀ T : Finset V, ¬ P ((T ∪ G.neighborFinset u) \ G.neighborFinset v) e := by
    intro e he hall T hs
    induction e using Sym2.ind with
    | h x y =>
      rw [mem_edgeFinset, mem_edgeSet] at he
      rw [hP, mem_eside, mem_eside] at hs
      have hx := hall x (Sym2.mem_mk_left x y)
      have hy := hall y (Sym2.mem_mk_right x y)
      rw [hN, Finset.mem_union] at hx hy
      rcases hx with hxu | hxv
      · have hxv := nbhd_disj G hG huv x hxu
        rcases hy with hyu | hyv
        · rw [mem_neighborFinset] at hxu hyu
          exact hG {u, x, y} (is3Clique_triple_iff.2 ⟨hxu, hyu, he⟩)
        · have : ¬ ((y ∈ T ∨ y ∈ G.neighborFinset u) ∧ y ∉ G.neighborFinset v) :=
            fun h => h.2 hyv
          exact this (hs.1 ⟨Or.inr hxu, hxv⟩)
      · rcases hy with hyu | hyv
        · have hyv := nbhd_disj G hG huv y hyu
          have : ¬ ((x ∈ T ∨ x ∈ G.neighborFinset u) ∧ x ∉ G.neighborFinset v) :=
            fun h => h.2 hxv
          exact this (hs.2 ⟨Or.inr hyu, hyv⟩)
        · rw [mem_neighborFinset] at hxv hyv
          exact hG {v, x, y} (is3Clique_triple_iff.2 ⟨hxv, hyv, he⟩)
  have hcount : ∀ e ∈ G.edgeFinset,
      2 * ((univ : Finset (Finset V)).filter
        (fun T => P ((T ∪ G.neighborFinset u) \ G.neighborFinset v) e)).card
        = if (∀ x ∈ e, x ∈ N) then 0 else 2 ^ Fintype.card V := by
    intro e he
    split_ifs with hall
    · rw [Finset.filter_false_of_mem (fun T _ => hzero e he hall T)]
      simp
    · push Not at hall
      obtain ⟨x, hxe, hxN⟩ := hall
      have hspec := Sym2.other_spec hxe
      rw [← hspec] at he ⊢
      have hne : x ≠ Sym2.Mem.other hxe := by
        rw [mem_edgeFinset, mem_edgeSet] at he
        exact he.ne
      rw [hN, Finset.mem_union, not_or] at hxN
      exact edge_count P hP G u v x _ hne hxN.1 hxN.2
  have key : ∑ T : Finset V, 2 * (G.edgeFinset.filter
      (P ((T ∪ G.neighborFinset u) \ G.neighborFinset v))).card
      = ∑ T : Finset V, ER.card := by
    calc ∑ T : Finset V, 2 * (G.edgeFinset.filter
          (P ((T ∪ G.neighborFinset u) \ G.neighborFinset v))).card
        = ∑ T : Finset V, ∑ e ∈ G.edgeFinset,
            2 * (if P ((T ∪ G.neighborFinset u) \ G.neighborFinset v) e then 1 else 0) := by
          refine Finset.sum_congr rfl (fun T _ => ?_)
          rw [Finset.card_filter, Finset.mul_sum]
      _ = ∑ e ∈ G.edgeFinset, ∑ T : Finset V,
            2 * (if P ((T ∪ G.neighborFinset u) \ G.neighborFinset v) e then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ e ∈ G.edgeFinset, (if (∀ x ∈ e, x ∈ N) then 0 else 2 ^ Fintype.card V) := by
          refine Finset.sum_congr rfl (fun e he => ?_)
          rw [← Finset.mul_sum, ← Finset.card_filter]
          exact hcount e he
      _ = ∑ T : Finset V, ER.card := by
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.sum_const,
            Finset.card_univ, Fintype.card_finset, smul_eq_mul, smul_eq_mul, mul_comm]
  obtain ⟨T, -, hT⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty key.le
  refine ⟨(T ∪ G.neighborFinset u) \ G.neighborFinset v, ?_⟩
  have := Finset.card_le_card hinc
  omega


end

lemma exists_good_edge (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (hm : 1 ≤ G.edgeFinset.card) :
    ∃ u v, G.Adj u v ∧ 4 * G.edgeFinset.card ≤ 22 * (G.degree u + G.degree v) := by
  obtain ⟨u, -, hu⟩ := Finset.exists_max_image univ
    (fun u => ∑ w ∈ G.neighborFinset u, G.degree w) univ_nonempty
  have hS : ∑ v, ∑ w ∈ G.neighborFinset v, G.degree w
      ≤ 22 * ∑ w ∈ G.neighborFinset u, G.degree w := by
    calc ∑ v, ∑ w ∈ G.neighborFinset v, G.degree w
        ≤ ∑ v : Fin 22, ∑ w ∈ G.neighborFinset u, G.degree w :=
          Finset.sum_le_sum (fun v _ => hu v (mem_univ v))
      _ = 22 * ∑ w ∈ G.neighborFinset u, G.degree w := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [sum_nbhd_deg] at hS
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 22)))
    (f := fun v => G.degree v)
  rw [sum_degrees_eq_twice_card_edges] at hcs
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_id] at hcs
  generalize hD : ∑ u, G.degree u ^ 2 = D at hS hcs
  generalize hM : G.edgeFinset.card = M at hm hcs ⊢
  by_cases hne : (G.neighborFinset u).Nonempty
  · obtain ⟨v, hv, hvmax⟩ :=
      Finset.exists_max_image (G.neighborFinset u) (fun w => G.degree w) hne
    have hSle : ∑ w ∈ G.neighborFinset u, G.degree w ≤ G.degree u * G.degree v := by
      calc ∑ w ∈ G.neighborFinset u, G.degree w
          ≤ ∑ w ∈ G.neighborFinset u, G.degree v := Finset.sum_le_sum (fun w hw => hvmax w hw)
        _ = G.degree u * G.degree v := by
            rw [Finset.sum_const, card_neighborFinset_eq_degree, smul_eq_mul]
    refine ⟨u, v, (mem_neighborFinset _ _ _).1 hv, ?_⟩
    generalize hSu : ∑ w ∈ G.neighborFinset u, G.degree w = Su at hS hSle
    generalize G.degree u = a at hSle ⊢
    generalize G.degree v = b at hSle ⊢
    have key : (4 * M) * (4 * M) ≤ (22 * (a + b)) * (22 * (a + b)) := by
      have h1 : (2 * (M : ℤ)) ^ 2 ≤ 22 * (D : ℤ) := by exact_mod_cast hcs
      have h2 : (D : ℤ) ≤ 22 * (Su : ℤ) := by exact_mod_cast hS
      have h3 : (Su : ℤ) ≤ (a : ℤ) * b := by exact_mod_cast hSle
      have : (4 * (M : ℤ)) * (4 * M) ≤ (22 * ((a : ℤ) + b)) * (22 * ((a : ℤ) + b)) := by
        nlinarith [sq_nonneg ((a : ℤ) - b)]
      exact_mod_cast this
    exact Nat.mul_self_le_mul_self_iff.1 key
  · exfalso
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at hS
    have hD0 : D = 0 := by omega
    rw [hD0] at hcs
    simp at hcs
    omega


set_option maxHeartbeats 1000000 in
theorem sparse_cut (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (small : G.edgeFinset.card ≤ 42) :
    ∃ c : Fin 22 → Bool,(∑ i,∑ j,if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) ≤ 34 := by
  classical
  by_cases e : G.edgeFinset.card=0
  · have noedge (i j : Fin 22) : ¬G.Adj i j := by
      intro ij
      have one := card_pos.mpr (show G.edgeFinset.Nonempty from
        ⟨s(i,j),mem_edgeFinset.mpr ij⟩)
      omega
    exact ⟨fun _ => false, by simp [noedge]⟩
  obtain ⟨u,v,uv,good⟩ := exists_good_edge G (by omega)
  let P (S : Finset (Fin 22)) (e : Sym2 (Fin 22)) :=
    ∀ x∈e, ∀ y∈e, (x∈S ↔ y∈S)
  have same (S : Finset (Fin 22)) (i j : Fin 22) : P S s(i,j) ↔ (i∈S ↔ j∈S) := by
    constructor
    · exact fun h => h i (Sym2.mem_mk_left i j) j (Sym2.mem_mk_right i j)
    · intro h x hx y hy
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hy with rfl | rfl
      · rfl
      · exact h
      · exact h.symm
      · rfl
  obtain ⟨S,hs⟩ := exists_edge_cut P same G tri uv
  let _ : DecidablePred (P S) := fun _ => Classical.propDecidable _
  have chargeBound : 2*(G.edgeFinset.filter (P S)).card + G.degree u + G.degree v
      ≤ G.edgeFinset.card + 1 := hs
  have amount : (G.edgeFinset.filter (P S)).card ≤ 17 := by omega
  let c (i : Fin 22) := decide (i∈S)
  let H : SimpleGraph (Fin 22) := {
    Adj := fun i j => G.Adj i j ∧ c i=c j
    symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
    loopless := ⟨fun _ h => G.irrefl h.1⟩ }
  let ldec : DecidableRel H.Adj := fun i j =>
    inferInstanceAs (Decidable (G.Adj i j ∧ c i=c j))
  let _ : DecidableRel H.Adj := ldec
  have edges : H.edgeFinset = G.edgeFinset.filter (P S) := by
    ext p
    induction p using Sym2.ind with
    | h i j =>
      simp only [mem_edgeFinset,mem_edgeSet,mem_filter,same]
      change (G.Adj i j ∧ c i=c j) ↔ (G.Adj i j ∧ (i∈S ↔ j∈S))
      by_cases hi : i∈S <;> by_cases hj : j∈S <;> simp [c,hi,hj]
  have row (i : Fin 22) : (∑ j,if H.Adj i j then (1:ℕ) else 0)=H.degree i := by
    rw [←sum_filter,←H.neighborFinset_eq_filter]
    simp
  refine ⟨c, ?_⟩
  have whole : (∑ i,∑ j,if H.Adj i j then (1:ℕ) else 0) = 2*H.edgeFinset.card := by
    simp_rw [row]
    exact H.sum_degrees_eq_twice_card_edges
  rw [edges] at whole
  change (∑ i,∑ j,if H.Adj i j then (1:ℕ) else 0) ≤ _
  omega

end Erdos23SparseAverage

namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R2_H2_R2
open Finset SimpleGraph
open scoped Classical BigOperators

/-- The remaining cut bound when the maximum degree is at most ten. -/
def H1 : Prop := ∀ G : SimpleGraph (Fin 22),
  Maximal (fun K : SimpleGraph (Fin 22) => K.CliqueFree 3) G →
  let loss (K : SimpleGraph (Fin 22)) (c : Fin 22 → Bool) :=
    ∑ i,∑ j,if K.Adj i j ∧ c i=c j then (1:ℕ) else 0
  let best (K : SimpleGraph (Fin 22)) := (univ.image (loss K)).min' (univ_nonempty.image _)
  (∀ K : SimpleGraph (Fin 22), K.CliqueFree 3 → best K ≤ best G) →
  11 ≤ (univ.image (fun i => G.neighborFinset i)).card →
  (∀ v, 3 ≤ ((G.neighborFinset v).image fun i => G.neighborFinset i).card) →
  43 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
  (∀ v, G.degree v ≤ 10) →
  ∃ c : Fin 22 → Bool, (∑ i,∑ j,if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) ≤ 34

/-- The remaining cut bound when the maximum degree is eleven. -/
def H2 : Prop := ∀ G : SimpleGraph (Fin 22),
  Maximal (fun K : SimpleGraph (Fin 22) => K.CliqueFree 3) G →
  let loss (K : SimpleGraph (Fin 22)) (c : Fin 22 → Bool) :=
    ∑ i,∑ j,if K.Adj i j ∧ c i=c j then (1:ℕ) else 0
  let best (K : SimpleGraph (Fin 22)) := (univ.image (loss K)).min' (univ_nonempty.image _)
  (∀ K : SimpleGraph (Fin 22), K.CliqueFree 3 → best K ≤ best G) →
  11 ≤ (univ.image (fun i => G.neighborFinset i)).card →
  (∀ v, 3 ≤ ((G.neighborFinset v).image fun i => G.neighborFinset i).card) →
  43 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
  (∀ v, G.degree v ≤ 11) → (∃ v, G.degree v = 11) →
  ∃ c : Fin 22 → Bool, (∑ i,∑ j,if G.Adj i j ∧ c i=c j then (1:ℕ) else 0) ≤ 34

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R2.H2 := by
  intro h₁ h₂ G maximal loss best extremal classes
  by_cases sparse : G.edgeFinset.card ≤ 42
  · exact Erdos23SparseAverage.sparse_cut G maximal.1 sparse
  by_cases dense : 100 ≤ G.edgeFinset.card
  · exact Erdos23DenseAverage.dense_cut G maximal.1 dense
  by_cases high : ∃ v, 12 ≤ G.degree v
  · obtain ⟨v, large⟩ := high
    by_cases larger : 13 ≤ G.degree v
    · exact Erdos23DegreeCut.high_degree G maximal.1 v larger
    · exact Erdos23DegreeTwelve.degree_twelve G maximal v (by omega)
  by_cases low : ∃ v, ((G.neighborFinset v).image fun i => G.neighborFinset i).card ≤ 2
  · obtain ⟨v, few⟩ := low
    obtain ⟨c, hc⟩ := Erdos23LowDegree.low_neighbor_class_cut G maximal v few
    exact ⟨c, hc.trans (by decide)⟩
  have minimum (v : Fin 22) : 3 ≤ ((G.neighborFinset v).image fun i => G.neighborFinset i).card := by
    by_contra! few
    exact low ⟨v, by omega⟩
  have maximum (v : Fin 22) : G.degree v ≤ 11 := by
    by_contra! large
    exact high ⟨v, by omega⟩
  by_cases eleven : ∃ v, G.degree v = 11
  · exact h₂ G maximal extremal classes minimum (by omega) (by omega) maximum eleven
  · refine h₁ G maximal extremal classes minimum (by omega) (by omega) fun v => ?_
    have upper := maximum v
    have unequal : G.degree v ≠ 11 := fun eq => eleven ⟨v,eq⟩
    omega

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R2_H2_R2
