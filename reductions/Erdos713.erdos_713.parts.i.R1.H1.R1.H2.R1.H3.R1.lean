import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
For the high-girth branch of Erdos 713(i), classify the minimal branching
core. With minimum degree two and no four- or six-cycle, a vertex of degree
d forces at least 3d+2 vertices. At order eleven the graph is uniquely the
incidence graph of the balanced complete bipartite graph on five vertices.
The explicit eleven-vertex witness has twelve edges and an eight-cycle.

The remaining asymptotic questions concern individual even cycles, the
three-path theta graph, and branching cores of order at least twelve.
For the theta graph, the exponent is fixed at 5/4 in light of the order
bounds in Verstraete and Williford, Graphs without theta subgraphs,
J. Combin. Theory Ser. B 134 (2019), 76–87, doi:10.1016/j.jctb.2018.05.003.
The positive leading coefficient is still a hypothesis.
-/

section

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1

namespace E713GirthEight

/-- In a bipartite graph of minimum degree two and girth at least eight,
each of the d neighbours of a vertex starts a disjoint three-edge arm.
One arm can be extended by a fourth edge to an additional vertex. -/
theorem local_side_bounds {r : ℕ} (J : SimpleGraph (Fin r))
    (c : J.Coloring (Fin 2)) (minDeg : ∀ v, 2 ≤ J.degree v)
    (noFour : ¬ completeBipartiteGraph (Fin 2) (Fin 2) ⊑ J)
    (noSix : ¬ cycleGraph 6 ⊑ J) (v : Fin r) :
    3 * J.degree v + 2 ≤ r ∧
    2 * J.degree v ≤ ((Finset.univ : Finset (Fin r)).filter (fun x => c x ≠ c v)).card ∧
    J.degree v + 2 ≤ ((Finset.univ : Finset (Fin r)).filter (fun x => c x = c v)).card := by
  classical
  let N := (J.neighborFinset v : Type)
  let u (i : N) : Fin r := i.val
  have eu (i : N) : J.Adj v (u i) := (J.mem_neighborFinset v i.val).mp i.property
  have iu : Function.Injective u := Subtype.val_injective
  choose w ew wv using fun i : N => exists_other_neighbor J minDeg (u i) v
  choose z ez zu using fun i : N => exists_other_neighbor J minDeg (w i) (u i)
  have wu (i : N) : c (w i) = c v :=
    fin2_eq_of_ne_ne (c.valid (ew i)).symm (c.valid (eu i))
  have oddU (i : N) : c (u i) ≠ c v := (c.valid (eu i)).symm
  have oddZ (i : N) : c (z i) ≠ c v := by
    rw [← wu i]
    exact (c.valid (ez i)).symm
  have diff {x y : Fin r} (hx : c x = c v) (hy : c y ≠ c v) : x ≠ y := by
    rintro rfl
    exact hy hx
  have iw : Function.Injective w := by
    intro i j eq
    by_contra ne
    exact no_c4_pair J noFour (wv i).symm (iu.ne ne) (eu i) (eu j) (ew i).symm (eq ▸ (ew j).symm)
  have zuAll (i j : N) : z i ≠ u j := by
    rcases eq_or_ne i j with rfl | ne
    · exact zu i
    · intro h
      exact no_c4_pair J noFour (wv i).symm (iu.ne ne) (eu i) (eu j) (ew i).symm (h ▸ ez i)
  have six {i j : N} (ne : i ≠ j) : ¬ J.Adj (z i) (w j) := by
    intro h
    apply no_c6_hex J noSix (eu i) (ew i) (ez i) h (ew j).symm (eu j).symm
    have s1 : v ∉ ({u i, w i, z i, w j, u j} : Finset (Fin r)) := by
      simp [diff rfl (oddU i), (wv i).symm, diff rfl (oddZ i), (wv j).symm, diff rfl (oddU j)]
    have s2 : u i ∉ ({w i, z i, w j, u j} : Finset (Fin r)) := by
      simp [(diff (wu i) (oddU i)).symm, (zuAll i i).symm,
        (diff (wu j) (oddU i)).symm, iu.ne ne]
    have s3 : w i ∉ ({z i, w j, u j} : Finset (Fin r)) := by
      simp [diff (wu i) (oddZ i), iw.ne ne, diff (wu i) (oddU j)]
    have s4 : z i ∉ ({w j, u j} : Finset (Fin r)) := by
      simp [(diff (wu j) (oddZ i)).symm, zuAll i j]
    rw [card_insert_of_notMem s1, card_insert_of_notMem s2, card_insert_of_notMem s3,
      card_insert_of_notMem s4, card_pair (diff (wu j) (oddU j))]
  have iz : Function.Injective z := by
    intro i j eq
    by_contra ne
    exact six ne (eq ▸ (ez j).symm)
  obtain ⟨a,ha,_⟩ := exists_other_neighbor J minDeg v v
  let i : N := ⟨a,(J.mem_neighborFinset v a).mpr ha⟩
  obtain ⟨t,et,tw⟩ := exists_other_neighbor J minDeg (z i) (w i)
  have tv : t ≠ v := fun h => no_c4_pair J noFour (wv i).symm (zu i).symm
    (eu i) (h ▸ et.symm) (ew i).symm (ez i)
  have twAll (j : N) : t ≠ w j := by
    rcases eq_or_ne i j with rfl | ne
    · exact tw
    · exact fun h => six ne (h ▸ et)
  have evenT : c t = c v := fin2_eq_of_ne_ne (c.valid et).symm (oddZ i).symm
  let even : Fin 2 ⊕ N → Fin r := Sum.elim (fun k => if k = 0 then v else t) w
  let odd : N ⊕ N → Fin r := Sum.elim u z
  have ie : Function.Injective even := by
    rintro (k | j) (l | h) eq
    · fin_cases k <;> fin_cases l <;> first | rfl | exact (tv eq).elim | exact (tv eq.symm).elim
    · fin_cases k <;> simp [even] at eq
      · exact ((wv h) eq.symm).elim
      · exact ((twAll h) eq).elim
    · fin_cases l <;> simp [even] at eq
      · exact ((wv j) eq).elim
      · exact ((twAll j) eq.symm).elim
    · exact congrArg Sum.inr (iw eq)
  have io : Function.Injective odd := by
    rintro (j | j) (h | h) eq
    · exact congrArg Sum.inl (iu eq)
    · exact (zuAll h j eq.symm).elim
    · exact (zuAll j h eq).elim
    · exact congrArg Sum.inr (iz eq)
  have ev (p) : c (even p) = c v := by
    rcases p with k | j
    · fin_cases k <;> simp [even,evenT]
    · exact wu j
  have od (p) : c (odd p) ≠ c v := by
    rcases p with j | j
    · exact oddU j
    · exact oddZ j
  let allVerts : (Fin 2 ⊕ N) ⊕ (N ⊕ N) → Fin r := Sum.elim even odd
  have ia : Function.Injective allVerts := by
    rintro (p | p) (q | q) eq
    · exact congrArg Sum.inl (ie eq)
    · exact (diff (ev p) (od q) eq).elim
    · exact (diff (ev q) (od p) eq.symm).elim
    · exact congrArg Sum.inr (io eq)
  have hc := Fintype.card_le_of_injective allVerts ia
  simp only [Fintype.card_sum, Fintype.card_fin, N, Fintype.card_coe, card_neighborFinset_eq_degree] at hc
  let oddSide := (Finset.univ : Finset (Fin r)).filter (fun x => c x ≠ c v)
  let evenSide := (Finset.univ : Finset (Fin r)).filter (fun x => c x = c v)
  let fo (p : N ⊕ N) : oddSide := ⟨odd p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, od p⟩⟩
  let fe (p : Fin 2 ⊕ N) : evenSide := ⟨even p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ev p⟩⟩
  have bo := Fintype.card_le_of_injective fo (fun p q e => io (congrArg Subtype.val e))
  have be := Fintype.card_le_of_injective fe (fun p q e => ie (congrArg Subtype.val e))
  simp only [Fintype.card_sum, Fintype.card_fin, N, Fintype.card_coe, card_neighborFinset_eq_degree,
    oddSide, evenSide] at bo be
  omega

/-- The order of the graph controls every vertex degree. -/
theorem three_degree_add_two_le {r : ℕ} (J : SimpleGraph (Fin r))
    (bip : J.IsBipartite) (minDeg : ∀ v, 2 ≤ J.degree v)
    (noFour : ¬ completeBipartiteGraph (Fin 2) (Fin 2) ⊑ J)
    (noSix : ¬ cycleGraph 6 ⊑ J) (v : Fin r) : 3 * J.degree v + 2 ≤ r := by
  obtain ⟨c⟩ := bip
  exact (local_side_bounds J c minDeg noFour noSix v).1

/-- Any branching core of girth at least eight has at least eleven vertices
and at least twelve edges. -/
theorem branching_size {r : ℕ} (J : SimpleGraph (Fin r))
    (bip : J.IsBipartite) (minDeg : ∀ v, 2 ≤ J.degree v)
    (noFour : ¬ completeBipartiteGraph (Fin 2) (Fin 2) ⊑ J)
    (noSix : ¬ cycleGraph 6 ⊑ J) (branch : ∃ v, 3 ≤ J.degree v) :
    11 ≤ r ∧ 12 ≤ J.edgeFinset.card := by
  obtain ⟨v,hv⟩ := branch
  have hsize := three_degree_add_two_le J bip minDeg noFour noSix v
  have degSum := J.sum_degrees_eq_twice_card_edges
  have strict : ∑ _ : Fin r, 2 < ∑ i : Fin r, J.degree i :=
    Finset.sum_lt_sum (fun i _ => minDeg i) ⟨v, Finset.mem_univ _, hv⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at strict
  omega

end E713GirthEight

end

section

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1

namespace E713Incidence

/-- Choosing two neighbours for each vertex of one class produces distinct edges of
a triangle-free graph on the other class. -/
theorem select_pairs {r : ℕ} (J : SimpleGraph (Fin r))
    (C4 : ¬ completeBipartiteGraph (Fin 2) (Fin 2) ⊑ J)
    (C6 : ¬ cycleGraph 6 ⊑ J)
    (A B : Finset (Fin r)) (apart : Disjoint A B) (l u : B → A)
    (hu : ∀ b, l b ≠ u b) (hl : ∀ b, J.Adj (l b) b) (hr : ∀ b, J.Adj (u b) b) :
    ∃ Y : SimpleGraph A, Y.CliqueFree 3 ∧
      ∃ f : B ≃ Y.edgeSet, ∀ b, (f b).val = s(l b, u b) := by
  classical
  let pair (b : B) := s(l b, u b)
  have selected {x y : A} {b : B} (h : s(x,y) = pair b) :
      J.Adj x b ∧ J.Adj y b := by
    obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := Sym2.eq_iff.mp h
    · exact ⟨hl _,hr _⟩
    · exact ⟨hr _,hl _⟩
  have inj : Function.Injective pair := by
    intro b d eq
    by_contra h
    obtain ⟨e₁,e₂⟩ := selected (b := d) eq
    exact no_c4_pair J C4 (fun h => hu b (Subtype.ext h)) (fun h' => h (Subtype.ext h'))
      (hl b) e₁ (hr b) e₂
  let Y : SimpleGraph A := {
    Adj := fun x y => ∃ b : B, s(x,y) = pair b
    symm := ⟨fun x y ⟨b,h⟩ => ⟨b,Sym2.eq_swap.trans h⟩⟩
    loopless := ⟨fun x ⟨b,h⟩ => by
      rcases Sym2.eq_iff.mp h with h|h
      · exact hu b (h.1.symm.trans h.2)
      · exact hu b (h.2.symm.trans h.1)⟩ }
  have split (x : A) (b : B) : (x : Fin r) ≠ b := fun eq =>
    (Finset.disjoint_left.mp apart x.property) (eq ▸ b.property)
  have free : Y.CliqueFree 3 := by
    intro s hs
    obtain ⟨x,y,z,hxy,hxz,hyz,_⟩ := is3Clique_iff.mp hs
    have xy := hxy.ne
    have xz := hxz.ne
    have yz := hyz.ne
    obtain ⟨a,ha⟩ := hxy
    obtain ⟨b,hb⟩ := hyz
    obtain ⟨c,hc⟩ := hxz
    have ab : a ≠ b := by
      rintro rfl
      rcases Sym2.eq_iff.mp (ha.trans hb.symm) with h|h
      · exact xy h.1
      · exact xz h.1
    have ac : a ≠ c := by
      rintro rfl
      rcases Sym2.eq_iff.mp (ha.trans hc.symm) with h|h
      · exact yz h.2
      · exact xz h.1
    have bc : b ≠ c := by
      rintro rfl
      rcases Sym2.eq_iff.mp (hb.trans hc.symm) with h|h
      · exact xy h.1.symm
      · exact yz h.1
    obtain ⟨xa,ya⟩ := selected ha
    obtain ⟨yb,zb⟩ := selected hb
    obtain ⟨xc,zc⟩ := selected hc
    apply no_c6_hex J C6 xa ya.symm yb zb.symm zc xc.symm
    have sameA {v w : A} (h : v ≠ w) : v.val ≠ w.val := fun e => h (Subtype.ext e)
    have sameB {v w : B} (h : v ≠ w) : v.val ≠ w.val := fun e => h (Subtype.ext e)
    simp [split, Ne.symm (split y a), Ne.symm (split z a), Ne.symm (split z b),
      sameA xy, sameA xz, sameA yz, sameB ab, sameB ac, sameB bc]
  let f (b : B) : Y.edgeSet := ⟨pair b,show Y.Adj (l b) (u b) from ⟨b,rfl⟩⟩
  have onto : Function.Surjective f := by
    rintro ⟨e,he⟩
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨b,hb⟩ := he
      exact ⟨b,Subtype.ext hb.symm⟩
  exact ⟨Y, free, Equiv.ofBijective f ⟨fun _ _ eq => inj (congrArg Subtype.val eq), onto⟩,
    fun _ => rfl⟩

theorem color_class_bound {r : ℕ} (J : SimpleGraph (Fin r))
    (C4 : ¬ completeBipartiteGraph (Fin 2) (Fin 2) ⊑ J) (C6 : ¬ cycleGraph 6 ⊑ J)
    (A B : Finset (Fin r)) (apart : Disjoint A B)
    (nbr : ∀ b : B, ∃ x y : A, x ≠ y ∧ J.Adj x b ∧ J.Adj y b) :
    4 * B.card ≤ A.card ^ 2 := by
  classical
  choose l u hne hl hr using nbr
  obtain ⟨Y,cf,f,_⟩ := select_pairs J C4 C6 A B apart l u hne hl hr
  have card : B.card = Y.edgeFinset.card := by
    simpa only [Fintype.card_coe, SimpleGraph.edgeFinset_card] using Fintype.card_congr f
  have h := cf.card_edgeFinset_le (r := 2)
  have hmod : A.card % 2 = 0 ∨ A.card % 2 = 1 := by omega
  rw [card]
  rcases hmod with h0 | h0 <;> simp [Fintype.card_coe, h0] at h <;> omega

end E713Incidence

end

section

open SimpleGraph
open scoped Classical

namespace E713IncidenceEquality

/-- In the extremal incidence system on eleven vertices, the five points can be
labeled by `Fin 5` and each of the six blocks is exactly one edge of the
balanced bipartite graph on those points.  Its incidence graph is the theta
graph with three paths of length four. -/
theorem unique_five_six {A B : Type*} [Fintype A] [Fintype B]
    (R : A → B → Prop) (G : SimpleGraph A) [DecidableRel G.Adj]
    (noTri : G.CliqueFree 3) (ca : Fintype.card A = 5) (cb : Fintype.card B = 6)
    (blocks : B ≃ G.edgeSet) (ends : ∀ a b, R a b ↔ a ∈ (blocks b).val) :
    ∃ (points : A ≃ Fin 5) (lines : B ≃ (turanGraph 5 2).edgeSet),
      ∀ a b, R a b ↔ points a ∈ (lines b).val := by
  classical
  have cardG : G.edgeFinset.card = 6 := by
    rw [G.edgeFinset_card, ← Fintype.card_congr blocks, cb]
  have free : (⊤ : SimpleGraph (Fin 3)).Free G := by
    apply (cliqueFree_iff_top_free (G := G)).mp
    simpa using noTri
  have count : G.edgeFinset.card = extremalNumber (Fintype.card A) (⊤ : SimpleGraph (Fin 3)) := by
    rw [cardG, ca, extremalNumber_top, Fintype.card_fin, card_edgeFinset_turanGraph]
    decide
  obtain ⟨iso⟩ := (card_edgeFinset_eq_extremalNumber_top_iff_nonempty_iso_turanGraph.mp ⟨free,count⟩)
  rw [ca, Fintype.card_fin] at iso
  refine ⟨iso.toEquiv, blocks.trans iso.mapEdgeSet, ?_⟩
  intro a b
  rw [ends]
  change a ∈ (blocks b).val ↔ iso a ∈ Sym2.map iso (blocks b).val
  rw [Sym2.mem_map]
  exact ⟨fun h => ⟨a,h,rfl⟩,fun ⟨x,h,eq⟩ => iso.injective eq ▸ h⟩

/-- At equality every block has exactly two incident points, so its chosen pair
records its entire neighborhood. -/
theorem chosen_pair_exhausts {V : Type*} [Fintype V] [DecidableEq V]
    (J : SimpleGraph V) [DecidableRel J.Adj] (A B : Finset V)
    (bip : J.IsBipartiteWith (A : Set V) (B : Set V))
    (minD : ∀ v, 2 ≤ J.degree v) (edges : J.edgeFinset.card = 12) (size : B.card = 6)
    (left right : B → A) (distinct : ∀ b, left b ≠ right b)
    (hl : ∀ b, J.Adj (left b).val b.val) (hr : ∀ b, J.Adj (right b).val b.val) :
    ∀ (b : B), ∀ a : A, J.Adj a.val b.val ↔ a = left b ∨ a = right b := by
  classical
  have sumD := isBipartiteWith_sum_degrees_eq_card_edges' (s := A) (t := B) bip
  have sumEq : (∑ _ ∈ B, (2 : ℕ)) = ∑ v ∈ B, J.degree v := by
    rw [sumD, edges]
    simp [size]
  have allTwo := (Finset.sum_eq_sum_iff_of_le (fun v (_ : v ∈ B) => minD v)).mp sumEq
  intro b a
  have neq : (left b).val ≠ (right b).val := fun h => distinct b (Subtype.ext h)
  have eq : {(left b).val, (right b).val} = J.neighborFinset b.val := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset ((J.mem_neighborFinset _ _).mpr (hl b).symm)
        (Finset.singleton_subset_iff.mpr ((J.mem_neighborFinset _ _).mpr (hr b).symm))
    · rw [card_neighborFinset_eq_degree, ← allTwo _ b.prop, Finset.card_pair neq]
  rw [← adj_comm, ← J.mem_neighborFinset, ← eq]
  simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]

/-- All eleven-vertex bipartite cores of girth at least eight have the same
incidence graph, with the points and edges of the five-vertex Turán graph
as the two parts. -/
theorem eleven_labels (J : SimpleGraph (Fin 11)) (bip : J.IsBipartite)
    (minD : ∀ v, 2 ≤ J.degree v)
    (C4 : ¬ completeBipartiteGraph (Fin 2) (Fin 2) ⊑ J) (C6 : ¬ cycleGraph 6 ⊑ J) :
    ∃ A B : Finset (Fin 11), J.IsBipartiteWith (A : Set (Fin 11)) (B : Set (Fin 11)) ∧
      A ∪ B = Finset.univ ∧ ∃ (points : A ≃ Fin 5) (lines : B ≃ (turanGraph 5 2).edgeSet),
        ∀ (a : A) (b : B), J.Adj a b ↔ points a ∈ (lines b).val := by
  classical
  obtain ⟨c⟩ := bip
  let S (i : Fin 2) := Finset.univ.filter (fun v => c v = i)
  have sides : ∃ i j : Fin 2, i ≠ j ∧ (S i).card ≤ (S j).card := by
    rcases le_total (S 0).card (S 1).card with h|h
    · exact ⟨0,1,by decide,h⟩
    · exact ⟨1,0,by decide,h⟩
  obtain ⟨i,j,ne,sorted⟩ := sides
  let A := S i
  let B := S j
  have split (x : Fin 11) : c x = i ∨ c x = j := by omega
  have inA (x : Fin 11) : x ∈ A ↔ c x = i := by simp [A,S]
  have inB (x : Fin 11) : x ∈ B ↔ c x = j := by simp [B,S]
  have apart : Disjoint A B := Finset.disjoint_left.mpr (fun x hx hx' =>
    ne (((inA x).mp hx).symm.trans ((inB x).mp hx')))
  have cover : A ∪ B = Finset.univ := by
    refine Finset.eq_univ_of_forall ?_
    intro x
    exact Finset.mem_union.mpr ((split x).imp (inA x).mpr (inB x).mpr)
  have isB : J.IsBipartiteWith (A : Set (Fin 11)) (B : Set (Fin 11)) := by
    refine ⟨Finset.disjoint_coe.mpr apart, ?_⟩
    intro x y e
    have diff := c.valid e
    rcases split x with hx|hx <;> rcases split y with hy|hy
    · exact (diff (hx.trans hy.symm)).elim
    · exact Or.inl ⟨(inA x).mpr hx,(inB y).mpr hy⟩
    · exact Or.inr ⟨(inB x).mpr hx,(inA y).mpr hy⟩
    · exact (diff (hx.trans hy.symm)).elim
  have twoNbr (b : B) : ∃ x y : A, x ≠ y ∧ J.Adj x b ∧ J.Adj y b := by
    obtain ⟨x,hx,_⟩ := OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1.exists_other_neighbor J minD b b
    obtain ⟨y,hy,diff⟩ := OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1.exists_other_neighbor J minD b x
    exact ⟨⟨x,isB.mem_of_mem_adj' b.prop hx.symm⟩,⟨y,isB.mem_of_mem_adj' b.prop hy.symm⟩,
      fun h => diff (congrArg Subtype.val h).symm,hx.symm,hy.symm⟩
  have sizes : A.card + B.card = 11 := by
    rw [← Finset.card_union_of_disjoint apart, cover, Finset.card_univ, Fintype.card_fin]
  change A.card ≤ B.card at sorted
  have ab := E713Incidence.color_class_bound J C4 C6 A B apart twoNbr
  have cardA : A.card = 5 := by
    by_contra ne
    have small : A.card ≤ 4 := by omega
    have sq := Nat.pow_le_pow_left small 2
    omega
  have cardB : B.card = 6 := by omega
  have two (b : B) : J.degree b = 2 := by
    have bound := (E713GirthEight.local_side_bounds J c minD C4 C6 b).2.1
    have eq : Finset.univ.filter (fun x => c x ≠ c b) = A := by
      ext x
      rw [inA, Finset.mem_filter, and_iff_right (Finset.mem_univ _), (inB b).mp b.prop]
      exact ⟨fun h => (split x).resolve_right h, fun e => e ▸ ne⟩
    rw [eq, cardA] at bound
    have := minD b
    omega
  have edges : J.edgeFinset.card = 12 := by
    rw [← isBipartiteWith_sum_degrees_eq_card_edges' (s := A) (t := B) isB]
    calc
      _ = ∑ _ ∈ B, (2 : ℕ) := Finset.sum_congr rfl (fun b hb => two ⟨b,hb⟩)
      _ = _ := by simp [cardB]
  choose l u hu hl hr using twoNbr
  obtain ⟨Y,noTri,f,hf⟩ := E713Incidence.select_pairs J C4 C6 A B apart l u hu hl hr
  have ends := chosen_pair_exhausts J A B isB minD edges cardB l u hu hl hr
  refine ⟨A,B,isB,cover,unique_five_six (fun (a : A) (b : B) => J.Adj a b) Y noTri
    (by simpa only [Fintype.card_coe] using cardA)
    (by simpa only [Fintype.card_coe] using cardB) f ?_⟩
  intro a b
  rw [hf, Sym2.mem_iff]
  exact ends b a

end E713IncidenceEquality

end

section

open SimpleGraph

namespace E713OctagonIso

/-- Point and edge labels respecting incidence identify a bipartite graph
with the one-subdivision of the graph on its labelled points. -/
theorem incidence_iso {V W : Type*} [Fintype V] [DecidableEq V] (J : SimpleGraph V)
    (G : SimpleGraph W) {A B : Finset V} (bip : J.IsBipartiteWith (A : Set V) (B : Set V))
    (cover : A ∪ B = Finset.univ) (P : A ≃ W) (L : B ≃ G.edgeSet)
    (inc : ∀ (a : A) (b : B), J.Adj a b ↔ P a ∈ (L b).val) :
    Nonempty (J ≃g SimpleGraph.fromRel (fun x y : W ⊕ G.edgeSet =>
      ∃ p e, x = Sum.inl p ∧ y = Sum.inr e ∧ p ∈ e.val)) := by
  classical
  let f : W ⊕ G.edgeSet → V := Sum.elim (fun p => (P.symm p).val) (fun e => (L.symm e).val)
  have apart (p : W) (e : G.edgeSet) : (P.symm p).val ≠ (L.symm e).val := by
    intro eq
    exact Set.disjoint_left.mp bip.disjoint (P.symm p).property (eq ▸ (L.symm e).property)
  have inj : Function.Injective f := by
    rintro (p|e) (q|d) h
    · exact congrArg Sum.inl (P.symm.injective (Subtype.ext h))
    · exact (apart p d h).elim
    · exact (apart q e h.symm).elim
    · exact congrArg Sum.inr (L.symm.injective (Subtype.ext h))
  have sur : Function.Surjective f := by
    intro v
    have h : v ∈ A ∪ B := cover ▸ Finset.mem_univ _
    rcases Finset.mem_union.mp h with h|h
    · refine ⟨Sum.inl (P ⟨v,h⟩), ?_⟩
      exact congrArg Subtype.val (P.symm_apply_apply _)
    · refine ⟨Sum.inr (L ⟨v,h⟩), ?_⟩
      exact congrArg Subtype.val (L.symm_apply_apply _)
  let K := SimpleGraph.fromRel (fun x y : W ⊕ G.edgeSet =>
      ∃ p e, x = Sum.inl p ∧ y = Sum.inr e ∧ p ∈ e.val)
  have cross (p : W) (e : G.edgeSet) : J.Adj (P.symm p).val (L.symm e).val ↔ p ∈ e.val := by
    simpa only [Equiv.apply_symm_apply] using inc (P.symm p) (L.symm e)
  have sameA (p q : W) : ¬ J.Adj (P.symm p).val (P.symm q).val := fun h =>
    Set.disjoint_left.mp bip.disjoint (P.symm q).property (bip.mem_of_mem_adj (P.symm p).property h)
  have sameB (e d : G.edgeSet) : ¬ J.Adj (L.symm e).val (L.symm d).val := fun h =>
    Set.disjoint_left.mp bip.disjoint.symm (L.symm d).property
      (bip.symm.mem_of_mem_adj (L.symm e).property h)
  have iso : K ≃g J := by
    refine ⟨Equiv.ofBijective f ⟨inj,sur⟩, ?_⟩
    intro x y
    change J.Adj (f x) (f y) ↔ K.Adj x y
    rcases x with p|e <;> rcases y with q|d
    · simp [f,K,SimpleGraph.fromRel_adj,sameA]
    · simpa [f,K,SimpleGraph.fromRel_adj] using cross p d
    · simpa [f,K,SimpleGraph.fromRel_adj,J.adj_comm] using cross q e
    · simp [f,K,SimpleGraph.fromRel_adj,sameB]
  exact ⟨iso.symm⟩

end E713OctagonIso

end

section

open SimpleGraph
open scoped Classical

namespace E713LongCycle

/-- Every finite connected bipartite graph of minimum degree two contains some even cycle. -/
theorem exists_even_cycle {r : ℕ} (J : SimpleGraph (Fin r)) (bip : J.IsBipartite)
    (conn : J.Connected) (minDegree : ∀ v, 2 ≤ J.degree v) :
    ∃ m, 3 ≤ m ∧ Even m ∧ cycleGraph m ⊑ J := by
  classical
  obtain ⟨v⟩ := conn.nonempty
  have : Nontrivial (Fin r) := nontrivial_of_degree_ne_zero (G := J) (v := v) (by
    have := minDegree v
    omega)
  have cyclic : ¬ J.IsAcyclic := by
    intro ac
    have tree : J.IsTree := ⟨conn,ac⟩
    obtain ⟨w,hw⟩ := tree.exists_vert_degree_one_of_nontrivial
    have := minDegree w
    omega
  simp only [SimpleGraph.IsAcyclic, not_forall, not_not] at cyclic
  obtain ⟨w,p,hp⟩ := cyclic
  let c : J.Coloring Bool := recolorOfEquiv J finTwoEquiv bip.some
  exact ⟨p.length,hp.three_le_length,(c.even_length_iff_congr p).mpr Iff.rfl,
    (cycleGraph_isContained_iff hp.three_le_length).mpr ⟨w,p,hp,rfl⟩⟩

/-- The bipartite quadrilateral embeds into the cyclically labelled square. -/
theorem square_copy : completeBipartiteGraph (Fin 2) (Fin 2) ⊑ cycleGraph 4 := by
  let f : Fin 2 ⊕ Fin 2 → Fin 4 := Sum.elim ![0,2] ![1,3]
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · rintro (i | i) (j | j) h
    · simp [completeBipartiteGraph] at h
    · fin_cases i <;> fin_cases j <;> decide
    · fin_cases i <;> fin_cases j <;> decide
    · simp [completeBipartiteGraph] at h
  · decide

/-- Outside the square and hexagon branches a finite core contains a specified
even cycle of length at least eight and at most its number of vertices. -/
theorem cycle_witness {r : ℕ} (J : SimpleGraph (Fin r)) (bip : J.IsBipartite)
    (conn : J.Connected) (minDegree : ∀ v, 2 ≤ J.degree v)
    (no4 : ¬ completeBipartiteGraph (Fin 2) (Fin 2) ⊑ J)
    (no6 : ¬ cycleGraph 6 ⊑ J) :
    ∃ m, 8 ≤ m ∧ m ≤ r ∧ Even m ∧ cycleGraph m ⊑ J := by
  obtain ⟨m,hm,ev,copy⟩ := exists_even_cycle J bip conn minDegree
  have n4 : m ≠ 4 := fun e => no4 (square_copy.trans (e ▸ copy))
  have n6 : m ≠ 6 := fun e => no6 (e ▸ copy)
  refine ⟨m,?_,?_,ev,copy⟩
  · obtain ⟨k,hk⟩ := ev
    omega
  · simpa using Fintype.card_le_of_injective _ copy.some.injective

/-- Excluding the first three even cycles forces at least ten vertices and ten edges. -/
theorem ten_vertices_edges {r : ℕ} (J : SimpleGraph (Fin r)) (bip : J.IsBipartite)
    (conn : J.Connected) (minDegree : ∀ v, 2 ≤ J.degree v)
    (no4 : ¬ completeBipartiteGraph (Fin 2) (Fin 2) ⊑ J)
    (no6 : ¬ cycleGraph 6 ⊑ J) (no8 : ¬ cycleGraph 8 ⊑ J) :
    10 ≤ r ∧ 10 ≤ J.edgeFinset.card := by
  obtain ⟨m,hm,⟨k,hk⟩,copy⟩ := exists_even_cycle J bip conn minDegree
  have n4 : m ≠ 4 := fun e => no4 (square_copy.trans (e ▸ copy))
  have n6 : m ≠ 6 := fun e => no6 (e ▸ copy)
  have n8 : m ≠ 8 := fun e => no8 (e ▸ copy)
  have lower : 10 ≤ m := by omega
  have size : m ≤ r := by simpa using Fintype.card_le_of_injective _ copy.some.injective
  exact ⟨lower.trans size,(lower.trans size).trans
    (OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1.card_le_edges_of_min_deg_two J minDegree)⟩

end E713LongCycle

namespace E713GirthEight

open Finset

/-- A copy that saturates every image vertex's neighbourhood in a connected
host is an isomorphism. -/
theorem iso_of_local_degree_saturation {V W : Type*} [Fintype V] [Fintype W]
    [Nonempty V] (G : SimpleGraph V) (J : SimpleGraph W)
    (f : Copy G J) (connected : J.Connected)
    (sat : ∀ v, J.degree (f v) ≤ G.degree v) : Nonempty (J ≃g G) := by
  classical
  have imageN (v : V) : (G.neighborFinset v).map f.toEmbedding = J.neighborFinset (f v) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
      exact (J.mem_neighborFinset _ _).mpr (f.toHom.map_rel' ((G.mem_neighborFinset _ _).mp hy))
    · simpa only [Finset.card_map, card_neighborFinset_eq_degree] using sat v
  have lift {v : V} {x : W} (h : J.Adj (f v) x) : ∃ w, G.Adj v w ∧ f w = x := by
    obtain ⟨w,hw,eq⟩ := Finset.mem_map.mp ((imageN v) ▸ (J.mem_neighborFinset _ _).mpr h)
    exact ⟨w,(G.mem_neighborFinset _ _).mp hw,eq⟩
  have travel {a b : W} (p : J.Walk a b) : (∃ v, f v = a) → ∃ w, f w = b := by
    induction p with
    | nil => exact id
    | cons e p ih =>
      rintro ⟨v,rfl⟩
      obtain ⟨w,_,eq⟩ := lift e
      exact ih ⟨w,eq⟩
  obtain ⟨v⟩ := ‹Nonempty V›
  have surj : Function.Surjective f := fun w => travel (connected (f v) w).some ⟨v,rfl⟩
  let equiv := Equiv.ofBijective f ⟨f.injective,surj⟩
  let iso : G ≃g J := ⟨equiv, by
    intro a b
    constructor
    · intro e
      obtain ⟨w,hw,eq⟩ := lift e
      simpa only [f.injective eq] using hw
    · exact f.toHom.map_rel'⟩
  exact ⟨iso.symm⟩

end E713GirthEight

namespace E713LongCycle

/-- For a 2-regular connected graph any cycle copy covers the whole component. -/
theorem cycle_iso_of_regular {r m : ℕ} (J : SimpleGraph (Fin r)) (conn : J.Connected)
    (regular : ∀ v, J.degree v = 2) (hm : 3 ≤ m) (copy : cycleGraph m ⊑ J) :
    Nonempty (J ≃g cycleGraph m) := by
  obtain ⟨k,rfl⟩ : ∃ k, m = k+3 := ⟨m-3,by omega⟩
  apply E713GirthEight.iso_of_local_degree_saturation _ _ copy.some conn
  intro x
  rw [regular]
  have deg_irrel (a b : Fintype ((cycleGraph (k+3)).neighborSet x)) :
      @SimpleGraph.degree _ (cycleGraph (k+3)) x a =
        @SimpleGraph.degree _ (cycleGraph (k+3)) x b := by
    cases Subsingleton.elim a b
    rfl
  exact ((cycleGraph_degree_three_le (n := k) (v := x)).symm.trans (deg_irrel _ _)).le

/-- A connected bipartite two-regular graph in the high-girth branch is
exactly the even cycle on all its vertices. -/
theorem classify_regular {r : ℕ} (J : SimpleGraph (Fin r)) (bip : J.IsBipartite)
    (conn : J.Connected) (regular : ∀ v, J.degree v = 2)
    (no4 : ¬ completeBipartiteGraph (Fin 2) (Fin 2) ⊑ J)
    (no6 : ¬ cycleGraph 6 ⊑ J) :
    8 ≤ r ∧ Even r ∧ Nonempty (J ≃g cycleGraph r) := by
  obtain ⟨m,lower,_,even,copy⟩ :=
    cycle_witness J bip conn (fun v => (regular v).ge) no4 no6
  obtain ⟨iso⟩ := cycle_iso_of_regular J conn regular (by omega) copy
  have size : r = m := by simpa using Fintype.card_congr iso.toEquiv
  subst m
  exact ⟨lower,even,⟨iso⟩⟩

end E713LongCycle

end

section

open SimpleGraph

namespace E713OctagonSharp

/- Three internally disjoint four-edge paths with common endpoints attain
the vertex and edge bounds for a core of girth at least eight with branching. -/
set_option synthInstance.maxHeartbeats 500000 in
set_option synthInstance.maxSize 2000 in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem sharp_example : ∃ (J : SimpleGraph (Fin 11)) (_ : DecidableRel J.Adj),
    J.IsBipartite ∧ J.Connected ∧ (∀ v, 2 ≤ J.degree v) ∧ (∃ v, 3 ≤ J.degree v) ∧
    ¬ (completeBipartiteGraph (Fin 2) (Fin 2) ⊑ J) ∧ ¬ (cycleGraph 6 ⊑ J) ∧
    (cycleGraph 8 ⊑ J) ∧ J.edgeFinset.card = 12 := by
  let neighbors : Fin 11 → List (Fin 11) :=
    ([[1,4,7],[0,2],[1,3],[2,10],[0,5],[4,6],[5,10],[0,8],[7,9],[8,10],[3,6,9]]
      : List (List (Fin 11))).get
  let J : SimpleGraph (Fin 11) :=
    { Adj := fun i j => j ∈ neighbors i
      symm := ⟨by
        have h : ∀ i j : Fin 11, j ∈ neighbors i → i ∈ neighbors j := by decide +revert
        exact h⟩
      loopless := ⟨by
        have h : ∀ i : Fin 11, i ∉ neighbors i := by decide +revert
        exact h⟩ }
  let : DecidableRel J.Adj := fun i j => inferInstanceAs (Decidable (j ∈ neighbors i))
  let color : Fin 11 → Fin 2 := ([0,1,0,1,1,0,1,1,0,1,0] : List (Fin 2)).get
  let path : Fin 11 → Fin 11 := ([1,2,3,10,9,8,7,0,4,5,6] : List (Fin 11)).get
  let oct : Fin 8 → Fin 11 := ([0,1,2,3,10,6,5,4] : List (Fin 11)).get
  refine ⟨J, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : ∀ a b, J.Adj a b → color a ≠ color b := by decide +revert
    exact ⟨⟨color, fun {a b} => h a b⟩⟩
  · have h : ∀ a b : Fin 11, a.val+1=b.val ∨ b.val+1=a.val → J.Adj (path a) (path b) := by
      decide +revert
    let f : pathGraph 11 →g J := ⟨path, fun {a b} hab => h a b (pathGraph_adj.mp hab)⟩
    have sur : ∀ b, ∃ a, path a = b := by decide +revert
    exact ⟨(pathGraph_preconnected 11).map f sur⟩
  · decide +revert
  · exact ⟨0, by decide +revert⟩
  · have unique : ∀ a x : Fin 11, J.Adj a x → ∀ b, J.Adj x b → a ≠ b →
        ∀ y, J.Adj a y → J.Adj y b → x = y := by
      change ∀ a : Fin 11, ∀ x ∈ neighbors a, ∀ b ∈ neighbors x,
        a ≠ b → ∀ y ∈ neighbors a, b ∈ neighbors y → x = y
      decide +revert
    rintro ⟨f⟩
    let a : Fin 2 ⊕ Fin 2 := Sum.inl 0
    let b : Fin 2 ⊕ Fin 2 := Sum.inl 1
    let x : Fin 2 ⊕ Fin 2 := Sum.inr 0
    let y : Fin 2 ⊕ Fin 2 := Sum.inr 1
    have e := unique (f a) (f x) (f.toHom.map_adj (by simp [a,x,completeBipartiteGraph_adj]))
      (f b) (f.toHom.map_adj (by simp [b,x,completeBipartiteGraph_adj])) (f.injective.ne (by simp [a,b]))
      (f y) (f.toHom.map_adj (by simp [a,y,completeBipartiteGraph_adj]))
      (f.toHom.map_adj (by simp [b,y,completeBipartiteGraph_adj]))
    exact (by simp [x,y] : x ≠ y) (f.injective e)
  · have unique : ∀ a x : Fin 11, J.Adj a x → ∀ y, J.Adj x y → a ≠ y →
        ∀ b, J.Adj y b → x ≠ b →
        ∀ u, J.Adj a u → ∀ v, J.Adj u v → a ≠ v → J.Adj v b → u ≠ b → x = u := by
      change ∀ a : Fin 11, ∀ x ∈ neighbors a, ∀ y ∈ neighbors x, a ≠ y →
        ∀ b ∈ neighbors y, x ≠ b → ∀ u ∈ neighbors a, ∀ v ∈ neighbors u,
        a ≠ v → b ∈ neighbors v → u ≠ b → x = u
      decide +revert
    rintro ⟨f⟩
    have edge {i j : Fin 6} (h : (cycleGraph 6).Adj i j) : J.Adj (f i) (f j) := f.toHom.map_adj h
    have eq := unique (f 0) (f 1) (edge (by decide)) (f 2) (edge (by decide))
      (f.injective.ne (by decide)) (f 3) (edge (by decide)) (f.injective.ne (by decide))
      (f 5) (edge (by decide)) (f 4) (edge (by decide)) (f.injective.ne (by decide))
      (edge (by decide)) (f.injective.ne (by decide))
    exact (by decide : (1 : Fin 6) ≠ 5) (f.injective eq)
  · have adj : ∀ a b, (cycleGraph 8).Adj a b → J.Adj (oct a) (oct b) := by decide +revert
    have inj : ∀ a b, oct a = oct b → a = b := by decide +revert
    exact ⟨⟨⟨oct, fun {a b} => adj a b⟩, fun {a b} => inj a b⟩⟩
  · have sum : ∑ v, J.degree v = 24 := by decide +revert
    have h := J.sum_degrees_eq_twice_card_edges
    omega

end E713OctagonSharp

end

open SimpleGraph Filter Asymptotics
open scoped Classical Topology

namespace OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H3_R1

/-- Single even cycles of length at least eight. -/
def H1 : Prop := ∀ m : ℕ, 8 ≤ m → Even m →
    ∃ a c : ℝ, a ∈ Set.Ioo 1 2 ∧ 0 < c ∧ IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n (cycleGraph m) : ℝ)) (fun n => c * (n : ℝ) ^ a)

/-- The unique eleven-vertex core: the incidence graph of the balanced complete
bipartite graph on five points. Its three internally disjoint paths have length four. -/
def H2 : Prop :=
    ∃ c : ℝ, 0 < c ∧ IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n (fromRel
        (fun x y : Fin 5 ⊕ (turanGraph 5 2).edgeSet =>
          ∃ p e, x = Sum.inl p ∧ y = Sum.inr e ∧ p ∈ e.val)) : ℝ))
      (fun n => c * (n : ℝ) ^ (5/4 : ℝ))

/-- Larger branching cores, with a strict excess of edges over vertices. -/
def H3 : Prop := ∀ (r : ℕ) (J : SimpleGraph (Fin r)), J.IsBipartite → J.Connected →
    (∀ v, 2 ≤ J.degree v) → (∃ v, 3 ≤ J.degree v) → 12 ≤ r → r < J.edgeFinset.card →
    (¬ completeBipartiteGraph (Fin 2) (Fin 2) ⊑ J) → (¬ cycleGraph 6 ⊑ J) →
    Tendsto (fun n : ℕ => (extremalNumber n J : ℝ) / n) atTop atTop →
    ∃ a c : ℝ, a ∈ Set.Ioo 1 2 ∧ 0 < c ∧ IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n J : ℝ)) (fun n => c * (n : ℝ) ^ a)

theorem main : H1 → H2 → H3 → OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1.H3 := by
  rintro cycles theta larger r J bip conn mindeg _ _ no4 no6 growth
  by_cases branch : ∃ v, 3 ≤ J.degree v
  · obtain ⟨size,_⟩ := E713GirthEight.branching_size J bip mindeg no4 no6 branch
    rcases eq_or_ne r 11 with rfl | ne
    · obtain ⟨A,B,part,cover,P,L,h⟩ := E713IncidenceEquality.eleven_labels J bip mindeg no4 no6
      obtain ⟨iso⟩ := E713OctagonIso.incidence_iso J (turanGraph 5 2) part cover P L h
      obtain ⟨c,hc,fit⟩ := theta
      exact ⟨5/4,c,⟨by norm_num,by norm_num⟩,hc,by simpa only [extremalNumber_congr_right iso] using fit⟩
    · obtain ⟨v,hv⟩ := branch
      have hs : ∑ _ : Fin r, 2 < ∑ w : Fin r, J.degree w :=
        Finset.sum_lt_sum (fun w _ => mindeg w) ⟨v,Finset.mem_univ _,hv⟩
      have handshake := J.sum_degrees_eq_twice_card_edges
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
      exact larger r J bip conn mindeg ⟨v,hv⟩ (by omega) (by omega) no4 no6 growth
  · have regular (v : Fin r) : J.degree v = 2 := by
      have lo := mindeg v
      have hi : ¬ 3 ≤ J.degree v := fun h => branch ⟨v,h⟩
      omega
    obtain ⟨size,even,⟨iso⟩⟩ := E713LongCycle.classify_regular J bip conn regular no4 no6
    obtain ⟨a,c,ha,hc,fit⟩ := cycles r size even
    exact ⟨a,c,ha,hc,by simpa only [extremalNumber_congr_right iso] using fit⟩

end OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H3_R1
