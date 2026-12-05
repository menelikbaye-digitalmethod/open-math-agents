import OMAReductions.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1
-- Written on the Wall II, Graph 189. Integration by @ali-hamdan-007.
-- R2 by @carl2sheriff, with R1 path and metric arguments by
-- @computerfreak97 (PR 2971) and philipsaint's Dirac formalization.
-- Sources and credits are in github.com/ali-hamdan-007/open-math-agents,
-- research/parallel-lean-results, research/graph189/full/direct/continuation.
-- Source module Graph189CutSides
section
namespace Graph189CutSides
open Finset SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
structure CutSides (G : SimpleGraph V) (A B S : Finset V) : Prop where
  left_nonempty : A.Nonempty
  right_nonempty : B.Nonempty
  apart : Disjoint A B
  left_cut : Disjoint A S
  right_cut : Disjoint B S
  cover : ∀ u, u ∈ A ∨ u ∈ B ∨ u ∈ S
  no_cross : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v
namespace CutSides
variable {A B S : Finset V} (sides : CutSides G A B S)
include sides
theorem swap : CutSides G B A S where
  left_nonempty := sides.right_nonempty
  right_nonempty := sides.left_nonempty
  apart := sides.apart.symm
  left_cut := sides.right_cut
  right_cut := sides.left_cut
  cover u := by rcases sides.cover u with h | h | h <;> tauto
  no_cross v hv u hu h := sides.no_cross u hu v hv h.symm
variable [DecidableEq V]
end CutSides
end Graph189CutSides
end
-- Source module Graph189R1Metric
section
open SimpleGraph
open scoped BigOperators
namespace OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
lemma degree_pair [DecidableRel G.Adj] [Nontrivial V] (x y : V) (hne : x ≠ y) :
    secondSmallestDegree G ≤ G.degree x ∨ secondSmallestDegree G ≤ G.degree y := by
  classical
  let ds := degreeSequence G
  have hlen : 2 ≤ ds.length := by
    simpa [ds, degreeSequence] using Nat.succ_le_of_lt (Fintype.one_lt_card (α := V))
  obtain ⟨a,b,l,heq⟩ : ∃ a b l, ds = a :: b :: l := by
    cases h : ds with
    | nil => simp [h] at hlen
    | cons a tail =>
      cases hh : tail with
      | nil => simp [h, hh] at hlen
      | cons b l => exact ⟨a,b,l,rfl⟩
  have hs : ds.Pairwise (· ≤ ·) := by simp [ds, degreeSequence]
  rw [heq] at hs
  have hlow : ∀ t ∈ l, b ≤ t := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1
  have hnil : l.filter (fun t => decide (t < b)) = [] := by
    simpa [List.filter_eq_nil_iff] using hlow
  have hct : (ds.filter (fun t => decide (t < b))).length ≤ 1 := by
    rw [heq]
    by_cases h : a < b <;> simp [h,hnil]
  have hcoeds : (↑ds : Multiset ℕ) = Finset.univ.val.map (fun v : V => G.degree v) := by
    simp [ds, degreeSequence]
  let low := Finset.univ.filter (fun v : V => G.degree v < b)
  have hl : low.card ≤ 1 := by
    change (Multiset.filter (fun t => G.degree t < b) Finset.univ.val).card ≤ 1
    have hct' : (Multiset.filter (fun t => t < b) (↑ds : Multiset ℕ)).card ≤ 1 := hct
    rw [hcoeds, Multiset.filter_map, Multiset.card_map] at hct'
    exact hct'
  have hb : secondSmallestDegree G = b := by
    change ds.getD 1 0 = b
    simp [heq]
  rw [hb]
  by_contra! h
  exact hne (Finset.card_le_one.mp hl x (by simpa [low] using h.1) y (by simpa [low] using h.2))
end OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
end
-- Source module Graph189MinimumCut
section
namespace Graph189CutSides
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
omit [DecidableEq V] in
theorem exists_cutSides_of_disconnected (S : Finset V) (survives : ∃ u, u ∉ S)
    (disc : ¬(G.induce {u : V | u ∉ S}).Connected) :
    ∃ A B, CutSides G A B S := by
  classical
  let T : Set V := {u : V | u ∉ S}
  let H := G.induce T
  obtain ⟨x,hx⟩ := survives
  let a : T := ⟨x,hx⟩
  have disconnected : ¬ H.Connected := disc
  obtain ⟨b,hb⟩ : ∃ b : T, ¬H.Reachable a b := by
    by_contra! hh
    exact disconnected ((H.connected_iff_exists_forall_reachable).mpr ⟨a,hh⟩)
  let P (v : V) := ∃ hv : v ∈ T, H.Reachable a ⟨v,hv⟩
  let A := univ.filter P
  let B := univ.filter (fun v => v ∈ T ∧ ¬P v)
  refine ⟨A,B,?_⟩
  refine ⟨⟨x,mem_filter.mpr ⟨mem_univ _,hx,Reachable.refl a⟩⟩,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨b.val,mem_filter.mpr ⟨mem_univ _,b.property,fun ⟨_,h⟩ => hb h⟩⟩
  · exact disjoint_left.mpr fun _ ha h => (mem_filter.mp h).2.2 (mem_filter.mp ha).2
  ·
    apply Finset.disjoint_left.mpr
    intro v hv hs
    exact ((mem_filter.mp hv).2.choose : v ∈ T) hs
  · exact disjoint_left.mpr fun _ hv hs => (mem_filter.mp hv).2.1 hs
  · intro v
    by_cases hs : v ∈ S
    · exact Or.inr (Or.inr hs)
    by_cases hp : P v
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,hp⟩)
    · exact Or.inr (Or.inl (mem_filter.mpr ⟨mem_univ _,hs,hp⟩))
  · intro u hu v hv edge
    obtain ⟨hut,reach⟩ := (mem_filter.mp hu).2
    obtain ⟨hvt,notP⟩ := (mem_filter.mp hv).2
    have e : H.Adj ⟨u,hut⟩ ⟨v,hvt⟩ := edge
    exact notP ⟨hvt,reach.trans e.reachable⟩
end Graph189CutSides
end
-- Source module Graph189MinimumCutOrder
section
namespace Graph189CutSides
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem connected_after_smaller_deletion (T : Finset V) (ht : T.card < G.vertexConnectivity) :
    (G.induce {u : V | u ∉ T}).Connected := by
  classical
  by_contra bad
  have hn := Fintype.one_lt_card (α := V)
  have bound : G.vertexConnectivity ≤ T.card := by
    unfold vertexConnectivity
    rw [if_neg (by omega : ¬ Fintype.card V ≤ 1)]
    exact Nat.sInf_le ⟨T,rfl,Or.inl bad⟩
  omega
end Graph189CutSides
end
-- Source module Graph189GraphPopulation
section
namespace Graph189GraphPopulation
open SimpleGraph Finset Graph189CutSides
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
omit [DecidableRel G.Adj] in
theorem minimum_sides (room : G.vertexConnectivity < Fintype.card V-1) :
    ∃ A B S : Finset V, S.card=G.vertexConnectivity ∧ CutSides G A B S := by
  classical
  let M : Set ℕ := {j | ∃ S : Finset V, S.card=j ∧
    (¬(G.induce ((S : Set V)ᶜ)).Connected ∨ S.card=Fintype.card V-1)}
  have hn := Fintype.one_lt_card (α:=V)
  have eq : G.vertexConnectivity=sInf M := by
    unfold vertexConnectivity
    rw [if_neg (by omega : ¬ Fintype.card V≤1)]
  let v : V := Classical.arbitrary V
  have hcard : (univ.erase v).card=Fintype.card V-1 := by rw [card_erase_of_mem (mem_univ v),card_univ]
  have inhabited : M.Nonempty := ⟨_,univ.erase v,hcard,Or.inr hcard⟩
  have chosen : G.vertexConnectivity∈M := by rw [eq]; exact Nat.sInf_mem inhabited
  obtain ⟨S,sz,bad|he⟩ := chosen
  · have survives : ∃ u, u ∉ S := by
      by_contra! h
      have all := Finset.eq_univ_iff_forall.mpr h
      rw [all,card_univ] at sz
      omega
    obtain ⟨A,B,sides⟩ := exists_cutSides_of_disconnected S survives bad
    exact ⟨A,B,S,sz,sides⟩
  · omega
end Graph189GraphPopulation
end
-- Source module Graph189HallDeficiency
section
open Finset
namespace Graph189ExteriorGap
variable {L R : Type*} [Fintype L] [DecidableEq L] [DecidableEq R]
theorem hall_at_least (neighbors : L → Finset R) (s : ℕ) (small : s ≤ Fintype.card L)
    (hall : ∀ T : Finset L, T.card ≤ (T.biUnion neighbors).card + (Fintype.card L-s)) :
    ∃ U : Finset L, s ≤ U.card ∧ ∃ f : U ↪ R, ∀ u, f u ∈ neighbors u.val := by
  classical
  let d := Fintype.card L-s
  let choices := fun u : L => (neighbors u).disjSum (Finset.univ : Finset (Fin d))
  have full (T : Finset L) : T.card ≤ (T.biUnion choices).card := by
    by_cases empty : T=∅
    · simp [empty]
    obtain ⟨u,hu⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have eq : T.biUnion choices = (T.biUnion neighbors).disjSum (Finset.univ : Finset (Fin d)) := by
      ext k
      cases k with
      | inl x => simp [choices]
      | inr y =>
        simp [choices]
        exact ⟨u,hu⟩
    rw [eq,Finset.card_disjSum,Finset.card_univ,Fintype.card_fin]
    exact hall T
  obtain ⟨f,hf,acceptable⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' choices).mp full
  let U := (Finset.univ : Finset L).filter (fun u => ∃ r : R, f u = Sum.inl r)
  have real (u : U) : ∃ r : R, f u.val = Sum.inl r := (Finset.mem_filter.mp u.property).2
  let g := fun u : U => (real u).choose
  have hg (u : U) : f u.val = Sum.inl (g u) := (real u).choose_spec
  have gi : Function.Injective g := by
    intro u v eq
    apply Subtype.ext
    apply hf
    exact (hg u).trans ((congrArg Sum.inl eq).trans (hg v).symm)
  let D := (Finset.univ : Finset L) \ U
  have dummy (u : D) : ∃ i : Fin d, f u.val = Sum.inr i := by
    cases eq : f u.val with
    | inr j => exact ⟨j,rfl⟩
    | inl r => exact ((Finset.mem_sdiff.mp u.property).2 (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,r,eq⟩)).elim
  let index := fun u : D => (dummy u).choose
  have di : Function.Injective index := by
    intro u v eq
    apply Subtype.ext
    apply hf
    exact (dummy u).choose_spec.trans ((congrArg Sum.inr eq).trans (dummy v).choose_spec.symm)
  have cap := Fintype.card_le_of_injective index di
  change Fintype.card D ≤ Fintype.card (Fin d) at cap
  simp only [Fintype.card_coe,Fintype.card_fin] at cap
  have part := Finset.card_sdiff_add_card_inter (Finset.univ : Finset L) U
  simp only [Finset.univ_inter,Finset.card_univ] at part
  change D.card+U.card=Fintype.card L at part
  refine ⟨U,by dsimp [d] at cap; omega,⟨g,gi⟩,?_⟩
  intro u
  have spec := acceptable u.val
  rw [hg] at spec
  simpa [choices] using spec
end Graph189ExteriorGap
end
-- Source module Graph189BoundaryMatching
section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
private theorem closed_mem_end {W : Type*} {H : SimpleGraph W} {S : Set W} {a b : W}
    (closed : ∀ u∈S, ∀ v, H.Adj u v → v∈S) (walk : H.Walk a b) (ha : a∈S) : b∈S := by
  induction walk with
  | nil => exact ha
  | cons h q ih => exact ih (closed _ ha _ h)
omit [Fintype V] in
theorem matching_at_buffered_boundary (P K F : Finset V) (apart : Disjoint P K)
    (fP : Disjoint F P) (fK : Disjoint F K)
    (boundary : ∀ u∈K, ∀ v∉K, G.Adj u v → v∈P ∨ v∈F)
    {s : ℕ} (smallP : s ≤ P.card) (smallK : s ≤ K.card)
    (connected : ∀ cut : Finset V, cut.card < s+F.card → (G.induce {u : V | u∉cut}).Connected) :
    ∃ A : Finset V, A⊆P ∧ s ≤ A.card ∧ ∃ f : A ↪ K, ∀ u, G.Adj u.val (f u).val := by
  classical
  let links := fun u : P => K.attach.filter (fun v => G.Adj u.val v.val)
  have hall (T : Finset P) : T.card ≤ (T.biUnion links).card+(Fintype.card P-s) := by
    let A := T.image (fun u : P => u.val)
    let N := T.biUnion links
    let B := N.image (fun v : K => v.val)
    let base := (P \ A) ∪ B
    let cut := base ∪ F
    have aP : A⊆P := by
      intro z hz
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hz
      exact u.property
    have bK : B⊆K := by
      intro z hz
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hz
      exact v.property
    have ca : A.card=T.card := Finset.card_image_of_injective _ Subtype.val_injective
    have cb : B.card=N.card := Finset.card_image_of_injective _ Subtype.val_injective
    have tP : T.card ≤ P.card := by simpa using T.card_le_univ
    by_contra! bad
    change (T.biUnion links).card+(Fintype.card P-s) < T.card at bad
    change N.card+(Fintype.card P-s) < T.card at bad
    simp only [Fintype.card_coe] at bad
    have shortBase : base.card < s := by
      have bound := Finset.card_union_le (P \ A) B
      rw [Finset.card_sdiff_of_subset aP,ca,cb] at bound
      change ((P \ A) ∪ B).card < s
      omega
    have short : cut.card < s+F.card := (Finset.card_union_le base F).trans_lt (Nat.add_lt_add_right shortBase _)
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (K \ B).card by
      rw [Finset.card_sdiff_of_subset bK,cb]
      omega)
    obtain ⟨vK,vB⟩ := Finset.mem_sdiff.mp hv
    have uA : u.val∈A := Finset.mem_image.mpr ⟨u,hu,rfl⟩
    have uSafe : u.val∉cut := by
      intro h
      rcases Finset.mem_union.mp h with core | barrier
      · rcases Finset.mem_union.mp core with h | h
        · exact (Finset.mem_sdiff.mp h).2 uA
        · exact Finset.disjoint_left.mp apart u.property (bK h)
      · exact Finset.disjoint_left.mp fP barrier u.property
    have vSafe : v∉cut := by
      intro h
      rcases Finset.mem_union.mp h with core | barrier
      · rcases Finset.mem_union.mp core with h | h
        · exact Finset.disjoint_left.mp apart (Finset.mem_sdiff.mp h).1 vK
        · exact vB h
      · exact Finset.disjoint_left.mp fK barrier vK
    let H := G.induce {z : V | z∉cut}
    let S : Set {z : V // z∉cut} := {z | z.val∈K}
    have closed : ∀ z∈S, ∀ w, H.Adj z w → w∈S := by
      intro z zk w edge
      change z.val∈K at zk
      change w.val∈K
      by_contra wk
      have ambient : G.Adj z.val w.val := edge
      have wp : w.val∈P := (boundary z.val zk w.val wk ambient).resolve_right
        (fun barrier => w.property (Finset.mem_union_right _ barrier))
      have wa : w.val∈A := by
        by_contra no
        exact w.property (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨wp,no⟩)))
      obtain ⟨t,ht,teq⟩ := Finset.mem_image.mp wa
      let zk' : K := ⟨z.val,zk⟩
      have hit : zk'∈N := Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_filter.mpr
        ⟨Finset.mem_attach _ _,show G.Adj t.val z.val by rw [teq]; exact ambient.symm⟩⟩
      exact z.property (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨zk',hit,rfl⟩)))
    obtain ⟨walk⟩ := (connected cut short).preconnected ⟨v,vSafe⟩ ⟨u.val,uSafe⟩
    have uk := closed_mem_end (S := S) closed walk (show (⟨v,vSafe⟩ : {z : V // z∉cut})∈S from vK)
    exact Finset.disjoint_left.mp apart u.property uk
  obtain ⟨U,wide,f,acceptable⟩ := hall_at_least links s (by simpa using smallP) hall
  let A := U.image (fun u : P => u.val)
  have fromA (z : A) : ∃ u : U, u.val.val=z.val := by
    obtain ⟨t,ht,eq⟩ := Finset.mem_image.mp z.property
    exact ⟨⟨t,ht⟩,eq⟩
  let pick := fun z : A => (fromA z).choose
  have pickEq (z : A) : (pick z).val.val=z.val := (fromA z).choose_spec
  have pi : Function.Injective pick := by
    intro z w h
    apply Subtype.ext
    exact (pickEq z).symm.trans ((congrArg (fun u : U => u.val.val) h).trans (pickEq w))
  let assign := (⟨pick,pi⟩ : A ↪ U).trans f
  refine ⟨A,?_,?_,assign,?_⟩
  · intro v hv
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hv
    exact t.property
  · simpa [A,Finset.card_image_of_injective _ Subtype.val_injective] using wide
  · intro z
    have adj := (Finset.mem_filter.mp (acceptable (pick z))).2
    change G.Adj (pick z).val.val (assign z).val at adj
    rwa [pickEq] at adj
omit [Fintype V] in
theorem matching_at_component_boundary (P K : Finset V) (apart : Disjoint P K)
    (boundary : ∀ u∈K, ∀ v∉K, G.Adj u v → v∈P)
    {s : ℕ} (smallP : s ≤ P.card) (smallK : s ≤ K.card)
    (connected : ∀ cut : Finset V, cut.card < s → (G.induce {u : V | u∉cut}).Connected) :
    ∃ A : Finset V, A⊆P ∧ s ≤ A.card ∧ ∃ f : A ↪ K, ∀ u, G.Adj u.val (f u).val := by
  apply matching_at_buffered_boundary P K ∅ apart (by simp) (by simp)
    (fun u hu v hv e => Or.inl (boundary u hu v hv e)) smallP smallK
  simpa using connected
end Graph189ExteriorGap
end
-- Source module Graph189DistanceLayers
section
namespace Graph189LowDegreeTwo
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem two_edges {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hne : a ≠ c) (hn : ¬ G.Adj a c) : G.dist a c = 2 := by
  let p : G.Walk a c := .cons hab (.cons hbc .nil)
  have hp : G.dist a c ≤ 2 := by simpa [p] using G.dist_le p
  have hpos : 0 < G.dist a c := Nat.pos_of_ne_zero
    (fun h => hne (p.reachable.dist_eq_zero_iff.mp h))
  have hone : G.dist a c ≠ 1 := fun h => hn (dist_eq_one_iff_adj.mp h)
  omega
end Graph189LowDegreeTwo
end
-- Source module Graph189ThreeLargeComponents
section
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189ThreeLargeComponents
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
private theorem count_three (S : Finset V) (W : Fin 3 → Finset V) (p : V) (pS : p∈S)
    (disj : ∀ i j, i≠j → Disjoint (W i) (W j))
    (apart : ∀ i, Disjoint S (W i))
    (closed : ∀ i, ∀ u∈W i, ∀ v, G.Adj u v → v∉W i → v∈S)
    (pick : ∀ i, ∃ x∈W i, G.Adj p x ∧ G.secondSmallestDegree ≤ G.degree x)
    (quota : ∀ x, (univ.filter (fun y => G.dist x y=2)).card ≤ G.secondSmallestDegree) :
    G.secondSmallestDegree+6 ≤ 6*S.card := by
  classical
  let k := G.secondSmallestDegree
  let A (i : Fin 3) := (W i).filter (G.Adj p)
  let D (i : Fin 3) := (W i).filter (fun y => G.dist p y=2)
  have inner (i : Fin 3) : k+1 ≤ S.card+(A i).card+(D i).card := by
    obtain ⟨x,xw,px,high⟩ := pick i
    have sub : insert x (G.neighborFinset x) ⊆ (S∪A i)∪D i := by
      intro v hv
      rcases mem_insert.mp hv with rfl|h
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨xw,px⟩))
      have adj := (G.mem_neighborFinset _ _).mp h
      by_cases vw : v∈W i
      · by_cases e : G.Adj p v
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨vw,e⟩))
        have eq : p≠v := fun h => (Finset.disjoint_left.mp (apart i)) (h ▸ pS) vw
        exact mem_union_right _ (mem_filter.mpr ⟨vw,Graph189LowDegreeTwo.two_edges px adj eq e⟩)
      · exact mem_union_left _ (mem_union_left _ (closed i x xw v adj vw))
    have bound := (card_le_card sub).trans (card_union_le (S∪A i) (D i))
    have first := card_union_le S (A i)
    rw [card_insert_of_notMem (by simp),G.card_neighborFinset_eq_degree] at bound
    change G.secondSmallestDegree+1 ≤ _
    omega
  have across (i j l : Fin 3) (ij : i≠j) (il : i≠l) (jl : j≠l) :
      (A j).card+(A l).card ≤ k := by
    obtain ⟨x,xw,px,_⟩ := pick i
    have two (t : Fin 3) (it : i≠t) (y : V) (hy : y∈A t) : G.dist x y=2 := by
      obtain ⟨yw,py⟩ := mem_filter.mp hy
      have other : y∉W i := fun h => (Finset.disjoint_left.mp (disj i t it)) h yw
      have neq : x≠y := fun eq => other (eq ▸ xw)
      have no : ¬G.Adj x y := fun e => (Finset.disjoint_left.mp (apart t)) (closed i x xw y e other) yw
      exact Graph189LowDegreeTwo.two_edges px.symm py neq no
    have sub : A j∪A l ⊆ univ.filter (fun y => G.dist x y=2) := by
      intro y hy
      exact mem_filter.mpr ⟨mem_univ _,(mem_union.mp hy).elim (two j ij y) (two l il y)⟩
    have cmp := (card_le_card sub).trans (quota x)
    have dj : Disjoint (A j) (A l) := (disj j l jl).mono (filter_subset _ _) (filter_subset _ _)
    rwa [card_union_of_disjoint dj] at cmp
  have dd (i j : Fin 3) (ij : i≠j) : Disjoint (D i) (D j) :=
    (disj i j ij).mono (filter_subset _ _) (filter_subset _ _)
  have sub : (D 0∪D 1)∪D 2 ⊆ univ.filter (fun y => G.dist p y=2) := by
    intro y hy
    have yes (i : Fin 3) (h : y∈D i) := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_univ _,(mem_union.mp hy).elim
      (fun h => (mem_union.mp h).elim (yes 0) (yes 1)) (yes 2)⟩
  have combined := (card_le_card sub).trans (quota p)
  rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨dd 0 2 (by decide),dd 1 2 (by decide)⟩),
    card_union_of_disjoint (dd 0 1 (by decide))] at combined
  have h₀ := inner 0
  have h₁ := inner 1
  have h₂ := inner 2
  have a₀ := across 0 1 2 (by decide) (by decide) (by decide)
  have a₁ := across 1 0 2 (by decide) (by decide) (by decide)
  have a₂ := across 2 0 1 (by decide) (by decide) (by decide)
  change (D 0).card+(D 1).card+(D 2).card ≤ k at combined
  change k+6 ≤ 6*S.card
  omega
theorem three_sides (S : Finset V) (W : Fin 3 → Finset V) (two : 2 ≤ S.card)
    (sc : S.card ≤ G.vertexConnectivity) (size : ∀ i, S.card ≤ (W i).card)
    (disj : ∀ i j, i≠j → Disjoint (W i) (W j))
    (apart : ∀ i, Disjoint S (W i))
    (closed : ∀ i, ∀ u∈W i, ∀ v, G.Adj u v → v∉W i → v∈S)
    (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1) :
    G.secondSmallestDegree+6 ≤ 6*S.card := by
  classical
  have match_side (i : Fin 3) : ∃ f : S ↪ W i, ∀ t : S, G.Adj t.val (f t).val := by
    obtain ⟨T,sub,big,f,edges⟩ := Graph189ExteriorGap.matching_at_component_boundary S (W i)
      (apart i) (fun x hx y hy e => closed i x hx y e hy) le_rfl (size i)
      (fun C small => Graph189CutSides.connected_after_smaller_deletion C (small.trans_le sc))
    have eq : T=S := eq_of_subset_of_card_le sub big
    subst T
    exact ⟨f,edges⟩
  choose f edge using match_side
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp (show 1 < S.card by omega)
  let a : S := ⟨p,hp⟩
  let b : S := ⟨q,hq⟩
  have neq (i j : Fin 3) : (f i a).val ≠ (f j b).val := by
    intro eq
    by_cases same : i=j
    · subst j
      exact ne (congrArg (fun s : S => s.val) ((f i).injective (Subtype.ext eq)))
    · exact (Finset.disjoint_left.mp (disj i j same)) (f i a).property (eq.symm ▸ (f j b).property)
  have high : (∀ i, G.secondSmallestDegree ≤ G.degree (f i a).val) ∨
      (∀ j, G.secondSmallestDegree ≤ G.degree (f j b).val) := by
    by_cases good : ∀ i, G.secondSmallestDegree ≤ G.degree (f i a).val
    · exact Or.inl good
    push_neg at good
    obtain ⟨i,low⟩ := good
    right
    intro j
    rcases degree_pair (G:=G) (f i a).val (f j b).val (neq i j) with h|h
    · omega
    · exact h
  have quota (x : V) : (univ.filter (fun y => G.dist x y=2)).card ≤ G.secondSmallestDegree := by
    let B := univ.filter (fun y => G.dist x y=2)
    have inc : insert x B ⊆ univ.filter (fun y => Even (G.dist x y)) := by
      intro y hy
      rcases mem_insert.mp hy with rfl|h
      · simp
      · exact mem_filter.mpr ⟨mem_univ _,by simp [(mem_filter.mp h).2]⟩
    have no : x∉B := by simp [B]
    have count := card_le_card inc
    rw [card_insert_of_notMem no] at count
    change B.card+1 ≤ G.distEven x at count
    exact Nat.le_of_succ_le_succ (count.trans (cap x))
  rcases high with h|h
  · exact count_three S W p hp disj apart closed
      (fun i => ⟨_,(f i a).property,edge i a,h i⟩) quota
  · exact count_three S W q hq disj apart closed
      (fun i => ⟨_,(f i b).property,edge i b,h i⟩) quota
end Graph189ThreeLargeComponents
end
-- Source module Graph189TwoCutSelectJoint
section
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189TwoCutSelect
open Finset SimpleGraph Graph189CutSides
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
omit [DecidableRel G.Adj] in
theorem exists_least_cut (conn : G.vertexConnectivity=2)
    (room : G.vertexConnectivity < Fintype.card V-1) :
    ∃ A B : Finset V, ∃ p q : V, p≠q ∧ CutSides G A B {p,q} ∧
      ∀ C D T, CutSides G C D T → T.card=2 → A.card ≤ C.card := by
  classical
  obtain ⟨C,D,T,ts,cd⟩ := Graph189GraphPopulation.minimum_sides (G:=G) room
  let Sizes (n : ℕ) := ∃ C D T : Finset V, CutSides G C D T ∧ T.card=2 ∧ C.card=n
  have sizes : ∃ n, Sizes n := ⟨C.card,C,D,T,cd,ts.trans conn,rfl⟩
  obtain ⟨A,B,S,cut,sc,least⟩ := Nat.find_spec sizes
  obtain ⟨p,q,diff,form⟩ := Finset.card_eq_two.mp sc
  refine ⟨A,B,p,q,diff,form ▸ cut,?_⟩
  intro C D T sides two
  rw [least]
  exact Nat.find_min' sizes ⟨C,D,T,sides,two,rfl⟩
omit [Nontrivial V] in
private theorem sector_size (S X : Finset V) (sc : S.card=2) (hx : X.Nonempty)
    (closed : ∀ x∈X, ∀ y, G.Adj x y → y∉X → y∈S)
    (minimum : 3 ≤ G.minDegree) : 2 ≤ X.card := by
  classical
  obtain ⟨x,xx⟩ := hx
  have sub : G.neighborFinset x⊆S∪X.erase x := by
    intro y yn
    have adj := (G.mem_neighborFinset _ _).mp yn
    by_cases yx : y∈X
    · exact mem_union_right _ (mem_erase.mpr ⟨adj.ne.symm,yx⟩)
    · exact mem_union_left _ (closed x xx y adj yx)
  have size := (card_le_card sub).trans (card_union_le S (X.erase x))
  rw [G.card_neighborFinset_eq_degree] at size
  have degree := minimum.trans (G.minDegree_le_degree x)
  have erase := card_erase_add_one xx
  omega
theorem connected_side {A B S : Finset V} (sides : CutSides G A B S)
    (size : S.card=2) (minimumCut : S.card=G.vertexConnectivity)
    (minimum : 3 ≤ G.minDegree) (large : 7 ≤ G.secondSmallestDegree)
    (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1) :
    (G.induce (A : Set V)).Connected := by
  classical
  by_contra bad
  let H := G.induce (A : Set V)
  obtain ⟨a,aa⟩ := sides.left_nonempty
  let x : (A : Set V) := ⟨a,aa⟩
  obtain ⟨y,far⟩ : ∃ y : (A : Set V), ¬H.Reachable x y := by
    by_contra! all
    exact bad (H.connected_iff_exists_forall_reachable.mpr ⟨x,all⟩)
  let X := A.filter (fun v => ∃ hv : v∈(A:Set V), H.Reachable x ⟨v,hv⟩)
  let Y := A.filter (fun v => v∉X)
  have nx : X.Nonempty := ⟨a,mem_filter.mpr ⟨aa,⟨aa,Reachable.refl x⟩⟩⟩
  have ny : Y.Nonempty := ⟨y.val,mem_filter.mpr ⟨y.property,fun h =>
    far (mem_filter.mp h).2.choose_spec⟩⟩
  have noXY : ∀ u∈X, ∀ v∈Y, ¬G.Adj u v := by
    intro u hu v hv e
    obtain ⟨_,uh,conn⟩ := mem_filter.mp hu
    obtain ⟨va,vx⟩ := mem_filter.mp hv
    have adj : H.Adj ⟨u,uh⟩ ⟨v,va⟩ := e
    exact vx (mem_filter.mpr ⟨va,va,conn.trans adj.reachable⟩)
  have xA : X⊆A := filter_subset _ _
  have yA : Y⊆A := filter_subset _ _
  have xy : Disjoint X Y := Finset.disjoint_left.mpr (fun _ hx hy => (mem_filter.mp hy).2 hx)
  have closedX : ∀ u∈X, ∀ v, G.Adj u v → v∉X → v∈S := by
    intro u hu v e nv
    rcases sides.cover v with va|vb|vs
    · exact (noXY u hu v (mem_filter.mpr ⟨va,nv⟩) e).elim
    · exact (sides.no_cross u (xA hu) v vb e).elim
    · exact vs
  have closedY : ∀ u∈Y, ∀ v, G.Adj u v → v∉Y → v∈S := by
    intro u hu v e nv
    rcases sides.cover v with va|vb|vs
    · by_cases vx : v∈X
      · exact (noXY v vx u hu e.symm).elim
      · exact (nv (mem_filter.mpr ⟨va,vx⟩)).elim
    · exact (sides.no_cross u (yA hu) v vb e).elim
    · exact vs
  have closedB : ∀ u∈B, ∀ v, G.Adj u v → v∉B → v∈S := by
    intro u hu v e nv
    rcases sides.cover v with va|vb|vs
    · exact (sides.no_cross v va u hu e.symm).elim
    · exact (nv vb).elim
    · exact vs
  let W (i : Fin 3) := if i=0 then X else if i=1 then Y else B
  have wb : ∀ i, S.card≤(W i).card := by
    intro i
    rw [size]
    fin_cases i
    · exact sector_size S X size nx closedX minimum
    · exact sector_size S Y size ny closedY minimum
    · exact sector_size S B size sides.right_nonempty closedB minimum
  have apart : ∀ i, Disjoint S (W i) := by
    intro i
    fin_cases i
    · exact sides.left_cut.symm.mono_right xA
    · exact sides.left_cut.symm.mono_right yA
    · exact sides.right_cut.symm
  have xb : Disjoint X B := sides.apart.mono_left xA
  have yb : Disjoint Y B := sides.apart.mono_left yA
  have disj : ∀ i j, i≠j → Disjoint (W i) (W j) := by
    intro i j ne
    fin_cases i <;> fin_cases j <;> simp [W,xy,xy.symm,xb,xb.symm,yb,yb.symm] at ne ⊢
  have closed : ∀ i, ∀ u∈W i, ∀ v, G.Adj u v → v∉W i → v∈S := by
    intro i
    fin_cases i
    · exact closedX
    · exact closedY
    · exact closedB
  have bound := Graph189ThreeLargeComponents.three_sides S W (by omega) minimumCut.le
    wb disj apart closed cap
  omega
theorem exists_connected_least_cut (conn : G.vertexConnectivity=2)
    (room : G.vertexConnectivity < Fintype.card V-1) (minimum : 3 ≤ G.minDegree)
    (large : 7 ≤ G.secondSmallestDegree) (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1) :
    ∃ A B : Finset V, ∃ p q : V, p≠q ∧ CutSides G A B {p,q} ∧
      (G.induce (A:Set V)).Connected ∧ (G.induce (B:Set V)).Connected ∧
      2 ≤ A.card ∧ 2 ≤ B.card ∧
      ∀ C D T, CutSides G C D T → T.card=2 → A.card ≤ C.card := by
  obtain ⟨A,B,p,q,pq,sides,least⟩ := exists_least_cut (G:=G) conn room
  have size : ({p,q}:Finset V).card=2 := by simp [pq]
  have border {C D : Finset V} (cut : CutSides G C D {p,q}) :
      ∀ x∈C, ∀ y, G.Adj x y → y∉C → y∈({p,q}:Finset V) := by
    intro x hx y adj hn
    rcases cut.cover y with hy|hy|hy
    · exact (hn hy).elim
    · exact (cut.no_cross x hx y hy adj).elim
    · exact hy
  exact ⟨A,B,p,q,pq,sides,
    connected_side sides size (size.trans conn.symm) minimum large cap,
    connected_side sides.swap size (size.trans conn.symm) minimum large cap,
    sector_size _ A size sides.left_nonempty (border sides) minimum,
    sector_size _ B size sides.right_nonempty (border sides.swap) minimum,least⟩
end Graph189TwoCutSelect
end
-- Source module Graph189SplitCut
section
open SimpleGraph Finset
namespace Graph189SplitCut
theorem selectCut : ∀ {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected → (∀ x, G.distEven x ≤ 1+G.secondSmallestDegree) →
    7 ≤ G.secondSmallestDegree → 3*G.secondSmallestDegree+3 ≤ Fintype.card V → 4*G.secondSmallestDegree ≤ Fintype.card V+5 → 3 ≤ G.minDegree → G.vertexConnectivity=2 →
    let cut := fun (A B S : Finset V) => A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ Disjoint A S ∧ Disjoint B S ∧ (∀x, x∈A ∨ x∈B ∨ x∈S) ∧ (∀u∈A, ∀v∈B, ¬G.Adj u v)
    ∃ A B : Finset V, ∃ p q : V, p≠q ∧ cut A B {p,q} ∧ (G.induce (A:Set V)).Connected ∧ (G.induce (B:Set V)).Connected ∧ 2 ≤ A.card ∧ 2 ≤ B.card ∧ ∀C D T,cut C D T → T.card=2 → A.card ≤ C.card := by
  intro V _ _ _ G _ hc point lo big floor minimum conn
  classical
  have pp (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by simpa [Nat.add_comm] using point v
  obtain ⟨A,B,p,q,ne,c,h,j,m,n,l⟩ := Graph189TwoCutSelect.exists_connected_least_cut conn (by omega) minimum lo pp
  refine ⟨A,B,p,q,ne,⟨c.left_nonempty,c.right_nonempty,c.apart,c.left_cut,c.right_cut,c.cover,c.no_cross⟩,h,j,m,n,?_⟩
  rintro C D T ⟨cn,dn,cd,ct,dt,cover,cross⟩ eq
  exact l C D T ⟨cn,dn,cd,ct,dt,cover,cross⟩ eq
end Graph189SplitCut
end
theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
  exact Graph189SplitCut.selectCut
