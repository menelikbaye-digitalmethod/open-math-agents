import OMAReductions.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H4_R1
-- Written on the Wall II, Graph 189. Integration by @ali-hamdan-007.
-- R2 by @carl2sheriff, with R1 path and metric arguments by
-- @computerfreak97 (PR 2971) and philipsaint's Dirac formalization.
-- Sources and credits are in github.com/ali-hamdan-007/open-math-agents,
-- research/parallel-lean-results, research/graph189/full/direct/continuation.
-- Source module Graph189SupportClassification
section
namespace Graph189SupportClassification
def OneDifference {ι α : Type*} (H : ι → α → Prop) : Prop :=
  ∀ i j a b, H i a → ¬ H j a → H i b → ¬ H j b → a = b
theorem classify {ι α : Type*} {H : ι → α → Prop} (h : OneDifference H) :
    (∀ i a b, H i a → (∃ j, ¬ H j a) → H i b → (∃ j, ¬ H j b) → a = b) ∨
    (∀ i a b, (∃ j, H j a) → ¬ H i a → (∃ j, H j b) → ¬ H i b → a = b) := by
  classical
  by_cases singles : ∀ i a b, H i a → (∃ j, ¬ H j a) → H i b → (∃ j, ¬ H j b) → a = b
  · exact Or.inl singles
  right
  push Not at singles
  obtain ⟨p,x,y,hpx,⟨q,hqx⟩,hpy,⟨r,hry⟩,hxy⟩ := singles
  have keepQ {z} (hz : H p z) (hne : x ≠ z) : H q z := by
    by_contra hz'
    exact hne (h p q x z hpx hqx hz hz')
  have keepR {z} (hz : H p z) (hne : y ≠ z) : H r z := by
    by_contra hz'
    exact hne (h p r y z hpy hry hz hz')
  have hqy := keepQ hpy hxy
  have hrx := keepR hpx hxy.symm
  have outside {z} (hz : ∃ t, H t z) (hpz : ¬ H p z) : H q z ∧ H r z := by
    obtain ⟨t,htz⟩ := hz
    have hxz : x ≠ z := fun he => hpz (he ▸ hpx)
    have hyz : y ≠ z := fun he => hpz (he ▸ hpy)
    have transfer : H q z ↔ H r z := by
      constructor
      · intro hqz
        by_contra hrz
        exact hyz (h q r y z hqy hry hqz hrz)
      · intro hrz
        by_contra hqz
        exact hxz (h r q x z hrx hqx hrz hqz)
    by_contra denied
    have hqz : ¬ H q z := fun hqz => denied ⟨hqz,transfer.mp hqz⟩
    have hrz : ¬ H r z := fun hrz => hqz (transfer.mpr hrz)
    have htx : ¬ H t x := fun htx => hxz (h t q x z htx hqx htz hqz)
    have hty : ¬ H t y := fun hty => hyz (h t r y z hty hry htz hrz)
    exact hxy (h p t x y hpx htx hpy hty)
  have contain {i z} (hz : ∃ t, H t z) (hpz : ¬ H p z) (hiz : ¬ H i z) :
      ∀ v, H p v → H i v := by
    obtain ⟨hqz,hrz⟩ := outside hz hpz
    intro v hpv
    have hvz : v ≠ z := fun he => hpz (he ▸ hpv)
    by_contra hiv
    by_cases hxv : x = v
    · subst v
      exact hvz (h r i x z hrx hiv hrz hiz)
    · exact hvz (h q i v z (keepQ hpv hxv) hiv hqz hiz)
  intro i a b ha hia hb hib
  by_cases hpa : H p a
  · by_cases hpb : H p b
    · exact h p i a b hpa hia hpb hib
    · exact (hia (contain hb hpb hib a hpa)).elim
  · by_cases hpb : H p b
    · exact (hib (contain ha hpa hia b hpb)).elim
    · exact h q p a b (outside ha hpa).1 hpa (outside hb hpb).1 hpb
end Graph189SupportClassification
end
-- Source module Graph189PortLabels
section
namespace Graph189PortLabels
open Finset
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def support (S : Finset V) (v : V) := S.filter (G.Adj v)
theorem classify (A S : Finset V)
    (close : ∀ i ∈ A, ∀ j ∈ A, (support G S i \ support G S j).card ≤ 1) :
    (∀ i ∈ A, ((support G S i).filter (fun z => ∃ j ∈ A, ¬ G.Adj j z)).card ≤ 1) ∨
    (∀ i ∈ A, (S.filter (fun z => ¬ G.Adj i z ∧ ∃ j ∈ A, G.Adj j z)).card ≤ 1) := by
  classical
  let H (i : ↥A) (a : ↥S) := G.Adj i.val a.val
  have near : Graph189SupportClassification.OneDifference H := by
    intro i j a b hia hja hib hjb
    apply Subtype.ext
    apply (card_le_one_iff.mp (close i.val i.property j.val j.property))
    · exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨a.property,hia⟩,fun ha => hja (mem_filter.mp ha).2⟩
    · exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨b.property,hib⟩,fun hb => hjb (mem_filter.mp hb).2⟩
  rcases Graph189SupportClassification.classify near with small | large
  · left
    intro i hi
    apply card_le_one_iff.mpr
    intro a b ha hb
    obtain ⟨ha,ja,hja,hnja⟩ := mem_filter.mp ha
    obtain ⟨hb,jb,hjb,hnjb⟩ := mem_filter.mp hb
    obtain ⟨has,hia⟩ := mem_filter.mp ha
    obtain ⟨hbs,hib⟩ := mem_filter.mp hb
    exact congrArg Subtype.val (small ⟨i,hi⟩ ⟨a,has⟩ ⟨b,hbs⟩ hia
      ⟨⟨ja,hja⟩,hnja⟩ hib ⟨⟨jb,hjb⟩,hnjb⟩)
  · right
    intro i hi
    apply card_le_one_iff.mpr
    intro a b ha hb
    obtain ⟨has,hnia,ja,hja,hja'⟩ := mem_filter.mp ha
    obtain ⟨hbs,hnib,jb,hjb,hjb'⟩ := mem_filter.mp hb
    exact congrArg Subtype.val (large ⟨i,hi⟩ ⟨a,has⟩ ⟨b,hbs⟩
      ⟨⟨ja,hja⟩,hja'⟩ hnia ⟨⟨jb,hjb⟩,hjb'⟩ hnib)
end Graph189PortLabels
end
-- Source module Graph189CutSides
section
namespace Graph189CutSides
open Finset SimpleGraph
variable {V : Type*} {G : SimpleGraph V}
theorem walk_exits (P : V → Prop) {x y : V} (p : G.Walk x y) (hx : P x) (hy : ¬ P y) :
    ∃ u v, P u ∧ ¬ P v ∧ G.Adj u v ∧ v ∈ p.support := by
  classical
  induction p with
  | nil => exact (hy hx).elim
  | @cons x t y e p ih =>
    by_cases ht : P t
    · obtain ⟨u,v,hu,hv,huv,hm⟩ := ih ht hy
      exact ⟨u,v,hu,hv,huv, List.mem_cons_of_mem _ hm⟩
    · exact ⟨x,t,hx,ht,e, List.mem_cons_of_mem _ p.start_mem_support⟩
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
theorem meets {x y : V} (hx : x ∈ A) (hy : y ∈ B) (p : G.Walk x y) :
    ∃ i ∈ S, i ∈ p.support := by
  obtain ⟨u,v,hu,hv,huv,hm⟩ :=
    walk_exits (· ∈ A) p hx (fun ha => disjoint_left.mp sides.apart ha hy)
  rcases sides.cover v with h | h | h
  · exact (hv h).elim
  · exact (sides.no_cross u hu v h huv).elim
  · exact ⟨v,h,hm⟩
variable [DecidableEq V]
theorem contact {i : V}
    (restore : (G.induce {u : V | u ∉ S.erase i}).Connected) :
    ∃ a ∈ A, G.Adj a i := by
  classical
  obtain ⟨x,hx⟩ := sides.left_nonempty
  obtain ⟨y,hy⟩ := sides.right_nonempty
  let T : Set V := {u : V | u ∉ S.erase i}
  have hxt : x ∈ T := fun h => disjoint_left.mp sides.left_cut hx (mem_erase.mp h).2
  have hyt : y ∈ T := fun h => disjoint_left.mp sides.right_cut hy (mem_erase.mp h).2
  obtain ⟨p⟩ := restore (⟨x,hxt⟩ : T) (⟨y,hyt⟩ : T)
  obtain ⟨u,v,hu,hv,edge,_⟩ := walk_exits (G := G.induce T) (fun t : T => t.val ∈ A)
    p hx (fun h => disjoint_left.mp sides.apart h hy)
  have adj : G.Adj u.val v.val := edge
  rcases sides.cover v.val with h | h | h
  · exact (hv h).elim
  · exact (sides.no_cross u.val hu v.val h adj).elim
  · have eq : v.val = i := by
      by_contra ne
      exact v.property (mem_erase.mpr ⟨ne,h⟩)
    exact ⟨u.val,hu,eq ▸ adj⟩
theorem contacts_of_minimum
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {u : V | u ∉ T}).Connected)
    {i : V} (hi : i ∈ S) :
    (∃ a ∈ A, G.Adj a i) ∧ (∃ b ∈ B, G.Adj b i) := by
  have h := smaller (S.erase i) (card_erase_lt_of_mem hi)
  exact ⟨sides.contact h, sides.swap.contact h⟩
end CutSides
end Graph189CutSides
end
-- Source module Graph189SeparatorCover
section
open Finset SimpleGraph
namespace Graph189SeparatorCover
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
theorem first_step_cover (hc : G.Connected) (x : V) (B S R : Finset V)
    (hroot : x ∉ B) (outside : ∀ u ∈ R, u ∉ B)
    (edge : ∀ u ∈ R, G.Adj x u)
    (through : ∀ b ∈ B, ∃ a ∈ S, G.dist x b = G.dist x a + G.dist a b)
    (steps : ∀ a ∈ S, ∃ u ∈ R, G.dist x a = G.dist u a + 1)
    (k : ℕ) (cap : ∀ u, G.distEven u ≤ k+1) :
    B.card ≤ (R.card+1)*k := by
  classical
  let E (v : V) := (univ.filter (fun w => Even (G.dist v w))).erase v
  have ecap (v : V) : (E v).card ≤ k := by
    have hv : v ∈ univ.filter (fun w => Even (G.dist v w)) := by simp
    have hsize := Finset.card_erase_of_mem hv
    change ((univ.filter (fun w => Even (G.dist v w))).erase v).card ≤ k
    have h := cap v
    change (univ.filter (fun w => Even (G.dist v w))).card ≤ k+1 at h
    omega
  have member {v b : V} (h : b ≠ v) (p : Even (G.dist v b)) : b ∈ E v :=
    Finset.mem_erase.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩⟩
  have covered : B ⊆ E x ∪ R.biUnion E := by
    intro b hb
    by_cases p : Even (G.dist x b)
    · exact mem_union_left _ (member (fun eq => hroot (eq ▸ hb)) p)
    obtain ⟨a,ha,route⟩ := through b hb
    obtain ⟨u,hu,shorter⟩ := steps a ha
    have hi := hc.dist_triangle (u:=u) (v:=a) (w:=b)
    have lo := hc.dist_triangle (u:=x) (v:=u) (w:=b)
    rw [dist_eq_one_iff_adj.mpr (edge u hu)] at lo
    have e : Even (G.dist u b) := by rw [Nat.even_iff] at p ⊢; omega
    exact mem_union_right _ (mem_biUnion.mpr ⟨u,hu,member (fun eq => outside u hu (eq ▸ hb)) e⟩)
  calc B.card ≤ (E x ∪ R.biUnion E).card := card_le_card covered
       _ ≤ (E x).card + (R.biUnion E).card := card_union_le _ _
       _ ≤ k + ∑ u ∈ R, (E u).card := Nat.add_le_add (ecap x) Finset.card_biUnion_le
       _ ≤ k + ∑ _u ∈ R, k := Nat.add_le_add_left (Finset.sum_le_sum (fun u _ => ecap u)) k
       _ = (R.card + 1)*k := by
         simp [Nat.add_mul, Nat.add_comm]
theorem of_walk_separator (hc : G.Connected) (x : V) (B S R : Finset V)
    (hroot : x ∉ B) (outside : ∀ u ∈ R, u ∉ B) (edge : ∀ u ∈ R, G.Adj x u)
    (cut : ∀ b ∈ B, ∀ p : G.Walk x b, ∃ a ∈ S, a ∈ p.support)
    (steps : ∀ a ∈ S, ∃ u ∈ R, G.dist x a = G.dist u a + 1)
    (k : ℕ) (cap : ∀ u, G.distEven u ≤ k+1) : B.card ≤ (R.card+1)*k := by
  classical
  apply first_step_cover hc x B S R hroot outside edge _ steps k cap
  intro b hb
  obtain ⟨p,hp⟩ := (hc x b).exists_walk_length_eq_dist
  obtain ⟨a,ha,hmem⟩ := cut b hb p
  refine ⟨a,ha,?_⟩
  have split : (p.takeUntil a hmem).append (p.dropUntil a hmem) = p := Walk.take_spec p hmem
  have lengths := congrArg SimpleGraph.Walk.length split
  rw [SimpleGraph.Walk.length_append] at lengths
  have hleft := G.dist_le (p.takeUntil a hmem)
  have hright := G.dist_le (p.dropUntil a hmem)
  have triangle := hc.dist_triangle (u:=x) (v:=a) (w:=b)
  omega
end Graph189SeparatorCover
end
-- Source module Graph189PortDifference
section
namespace Graph189PortDifference
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {A B S : Finset V}
omit [DecidableRel G.Adj] in
theorem even_cover (R Y : Finset V) (k : ℕ) (dis : Disjoint R Y)
    (cap : ∀ a, G.distEven a ≤ k+1)
    (cover : ∀ v ∈ Y, ∃ a ∈ R, Even (G.dist a v)) : Y.card ≤ R.card*k := by
  classical
  let E (a : V) := (univ.filter (fun y => Even (G.dist a y))).erase a
  have count (a : V) : (E a).card ≤ k := by
    have self : a ∈ univ.filter (fun y => Even (G.dist a y)) := by simp
    have c := card_erase_of_mem self
    have ca := cap a
    change (univ.filter (fun y => Even (G.dist a y))).card ≤ k+1 at ca
    dsimp [E]; omega
  have incl : Y ⊆ R.biUnion E := by
    intro y hy
    obtain ⟨a,ha,he⟩ := cover y hy
    exact mem_biUnion.mpr ⟨a,ha,mem_erase.mpr
      ⟨fun eq => (Finset.disjoint_left.mp dis ha) (eq ▸ hy),mem_filter.mpr ⟨mem_univ _,he⟩⟩⟩
  calc Y.card ≤ (R.biUnion E).card := card_le_card incl
       _ ≤ ∑ a ∈ R, (E a).card := card_biUnion_le
       _ ≤ ∑ _a ∈ R, k := Finset.sum_le_sum (fun a _ => count a)
       _ = _ := by simp
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem cross_two (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    {x v j : V} (hx : x ∈ A) (hv : v ∈ B) (xj : G.Adj x j) (jv : G.Adj j v) :
    G.dist x v = 2 := by
  have ne : x ≠ v := by rintro rfl; exact Finset.disjoint_left.mp sides.apart hx hv
  have lo := (hc x v).one_lt_dist_of_ne_of_not_adj ne (sides.no_cross x hx v hv)
  have hi := hc.dist_triangle (u:=x) (v:=j) (w:=v)
  rw [dist_eq_one_iff_adj.mpr xj,dist_eq_one_iff_adj.mpr jv] at hi
  omega
theorem one_new_label (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    {Y : Finset V} (ys : Y ⊆ B) {x y : V} (hx : x ∈ A) (hy : y ∈ A)
    (diam : ∀ v ∈ Y, G.dist x v ≤ 4)
    (contacts : ∀ i ∈ S, ∃ u ∈ A, G.Adj u i)
    {k : ℕ} (cap : ∀ a, G.distEven a ≤ k+1) (big : S.card*k < Y.card) :
    (Graph189PortLabels.support G S y \ Graph189PortLabels.support G S x).card ≤ 1 := by
  classical
  let T := Graph189PortLabels.support G S x
  let U := Graph189PortLabels.support G S y
  let L := S \ (T ∪ U)
  let f (i : V) := if h : i ∈ S then (contacts i h).choose else x
  have rep (i : V) (hi : i ∈ S) : f i ∈ A ∧ G.Adj (f i) i := by
    simpa [f,hi] using (contacts i hi).choose_spec
  let R := insert x (insert y (T ∪ L.image f))
  have tsub : T ⊆ S := filter_subset _ _
  have usub : U ⊆ S := filter_subset _ _
  have cardL := card_sdiff_add_card_eq_card (union_subset tsub usub)
  have cardU := card_sdiff_add_card U T
  change L.card + (T ∪ U).card = S.card at cardL
  rw [union_comm U T] at cardU
  have rcard : R.card ≤ 2 + T.card + L.card := by
    have ha := card_insert_le x (insert y (T ∪ L.image f))
    have hb := card_insert_le y (T ∪ L.image f)
    have hu := card_union_le T (L.image f)
    have hf : (L.image f).card ≤ L.card := card_image_le
    change (insert x (insert y (T ∪ L.image f))).card ≤ _
    omega
  have rside : ∀ a ∈ R, a ∈ A ∨ a ∈ S := by
    intro a h
    rcases mem_insert.mp h with rfl | h
    · exact Or.inl hx
    rcases mem_insert.mp h with rfl | h
    · exact Or.inl hy
    rcases mem_union.mp h with h | h
    · exact Or.inr (tsub h)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact Or.inl (rep i (mem_sdiff.mp hi).1).1
  have dis : Disjoint R Y := by
    apply Finset.disjoint_left.mpr
    intro v hr hv
    rcases rside v hr with h | h
    · exact Finset.disjoint_left.mp sides.apart h (ys hv)
    · exact Finset.disjoint_left.mp sides.right_cut (ys hv) h
  have cover (v : V) (hv : v ∈ Y) : ∃ a ∈ R, Even (G.dist a v) := by
    have vB := ys hv
    have root (h : Even (G.dist x v)) : ∃ a ∈ R, Even (G.dist a v) := ⟨x,mem_insert_self _ _,h⟩
    by_cases parity : Even (G.dist x v)
    · exact root parity
    have d := diam v hv
    have nx : G.dist x v ≠ 1 := fun eq => sides.no_cross x hx v vB (dist_eq_one_iff_adj.mp eq)
    have d3 : G.dist x v = 3 := by rw [Nat.even_iff] at parity; omega
    obtain ⟨p,hp⟩ := (hc x v).exists_walk_length_eq_dist
    obtain ⟨j,hj,hjp⟩ := sides.meets hx vB p
    have split : (p.takeUntil j hjp).append (p.dropUntil j hjp) = p := Walk.take_spec p hjp
    have lengths := congrArg SimpleGraph.Walk.length split
    rw [SimpleGraph.Walk.length_append] at lengths
    have left := G.dist_le (p.takeUntil j hjp)
    have right := G.dist_le (p.dropUntil j hjp)
    have tri := hc.dist_triangle (u:=x) (v:=j) (w:=v)
    have xj0 : G.dist x j ≠ 0 := by
      intro eq
      exact Finset.disjoint_left.mp sides.left_cut hx ((hc.dist_eq_zero_iff.mp eq).symm ▸ hj)
    have jv0 : G.dist j v ≠ 0 := by
      intro eq
      exact Finset.disjoint_left.mp sides.right_cut vB ((hc.dist_eq_zero_iff.mp eq) ▸ hj)
    have cases' : (G.dist x j = 1 ∧ G.dist j v = 2) ∨ G.dist j v = 1 := by omega
    rcases cases' with ⟨xj,jv⟩ | jv
    · have jt : j ∈ T := mem_filter.mpr ⟨hj,dist_eq_one_iff_adj.mp xj⟩
      exact ⟨j,mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ jt)),by simp [jv]⟩
    have edge := dist_eq_one_iff_adj.mp jv
    by_cases jt : j ∈ T
    · exact root (by simp [cross_two hc sides hx vB (mem_filter.mp jt).2 edge])
    by_cases ju : j ∈ U
    · exact ⟨y,mem_insert_of_mem (mem_insert_self _ _),
        by simp [cross_two hc sides hy vB (mem_filter.mp ju).2 edge]⟩
    have jl : j ∈ L := mem_sdiff.mpr ⟨hj,fun h => (mem_union.mp h).elim jt ju⟩
    have fr : f j ∈ R := mem_insert_of_mem (mem_insert_of_mem
      (mem_union_right _ (mem_image_of_mem _ jl)))
    exact ⟨f j,fr,by simp [cross_two hc sides (rep j hj).1 vB (rep j hj).2 edge]⟩
  have quota := even_cover (G := G) R Y k dis cap cover
  change (U \ T).card ≤ 1
  by_contra! h
  have rc : R.card ≤ S.card := by omega
  exact (not_lt_of_ge (quota.trans (Nat.mul_le_mul_right k rc))) big
omit [DecidableRel G.Adj] in
theorem common_label_capacity (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    {X : Finset V} (xs : X ⊆ A) {i : V} (common : ∀ x ∈ X, G.Adj x i)
    {v : V} (vb : v ∈ B) (vi : G.Adj v i) {k : ℕ} (cap : ∀ a, G.distEven a ≤ k+1) :
    X.card ≤ k := by
  classical
  have dis : Disjoint ({v} : Finset V) X := by
    apply Finset.disjoint_left.mpr
    intro x hx hX
    obtain rfl := mem_singleton.mp hx
    exact Finset.disjoint_left.mp sides.apart (xs hX) vb
  have hit (x : V) (hx : x ∈ X) : ∃ a ∈ ({v} : Finset V), Even (G.dist a x) :=
    ⟨v,mem_singleton_self _,by simp [cross_two hc sides.swap vb (xs hx) vi (common x hx).symm]⟩
  simpa using even_cover (G := G) {v} X k dis cap hit
end Graph189PortDifference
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
lemma geodesic (hc : G.Connected) {a b : V} (p : G.Walk a b) (hp : p.length = G.dist a b)
    (i j : ℕ) (hle : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j - i := by
  have hseg := dist_le ((p.drop i).take (j-i))
  rw [Walk.take_length, Walk.drop_length, Walk.drop_getVert, Nat.add_sub_of_le hle] at hseg
  have hfirst := dist_le (p.take i)
  have hlast := dist_le (p.drop j)
  rw [Walk.take_length] at hfirst
  rw [Walk.drop_length] at hlast
  have ht1 := hc.dist_triangle (u := a) (v := p.getVert i) (w := p.getVert j)
  have ht2 := hc.dist_triangle (u := a) (v := p.getVert j) (w := b)
  omega
private def closedIndicator (n : ℕ) : ℕ := if n ≤ 1 then 1 else 0
private def evenIndicator (n : ℕ) : ℕ := if n % 2 = 0 then 1 else 0
lemma dist_le_one_count [DecidableRel G.Adj] (hc : G.Connected) (x : V) :
    (∑ y : V, (if G.dist x y ≤ 1 then 1 else 0 : ℕ)) = G.degree x + 1 := by
  classical
  rw [← Finset.card_filter]
  have he : Finset.univ.filter (fun y => G.dist x y ≤ 1) = insert x (G.neighborFinset x) := by
    ext y
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,mem_neighborFinset]
    constructor
    · intro hd
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with h | h
      · exact Or.inl ((hc.dist_eq_zero_iff.mp h).symm)
      · exact Or.inr (dist_eq_one_iff_adj.mp h)
    · rintro (rfl | h)
      · simp
      · exact (dist_eq_one_iff_adj.mpr h).le
  rw [he,Finset.card_insert_of_notMem (G.notMem_neighborFinset_self _), card_neighborFinset_eq_degree]
section Five
variable (hc : G.Connected) (v : ℕ → V)
variable (hg : ∀ i j : ℕ, i ≤ j → j ≤ 5 → G.dist (v i) (v j) = j-i)
include hc hg in
lemma profile_bounds (y : V) (i j : ℕ) (hi : i ≤ j) (hj : j ≤ 5) :
    G.dist (v i) y ≤ G.dist (v j) y + (j-i) ∧
    G.dist (v j) y ≤ G.dist (v i) y + (j-i) ∧ j-i ≤ G.dist (v i) y + G.dist (v j) y := by
  have h₁ := hc.dist_triangle (u := v i) (v := v j) (w := y)
  have h₂ := hc.dist_triangle (u := v j) (v := v i) (w := y)
  have h₃ := hc.dist_triangle (u := v i) (v := y) (w := v j)
  rw [SimpleGraph.dist_comm (u := v j) (v := v i)] at h₂
  rw [SimpleGraph.dist_comm (u := y) (v := v j)] at h₃
  rw [hg i j hi hj] at h₁ h₂ h₃
  omega
private lemma sum_evenIndicator [DecidableRel G.Adj] (hb : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1) (x : V) :
    ∑ y : V, evenIndicator (G.dist x y) ≤ G.secondSmallestDegree + 1 := by
  classical
  simpa only [evenIndicator,distEven,Finset.card_filter,Nat.even_iff] using hb x
include hc hg in
lemma low_bad_left [DecidableRel G.Adj]
    (hb : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1)
    (hs3 : G.secondSmallestDegree ≤ G.degree (v 3))
    (hs5 : G.secondSmallestDegree ≤ G.degree (v 5))
    (x : V) (hx0 : G.dist (v 0) x ≤ 1)
    (hx2 : G.dist (v 2) x = 3) (hx3 : G.dist (v 3) x = 3) : G.degree x < G.secondSmallestDegree := by
  classical
  have h5x := profile_bounds hc v hg x 0 5 (by decide) (by decide)
  norm_num1 at h5x
  let B (a y : V) := closedIndicator (G.dist a y)
  let E (i : ℕ) (y : V) := evenIndicator (G.dist (v i) y)
  have hpoint (y : V) : B x y + B (v 3) y + B (v 5) y ≤ E 0 y + E 1 y + E 2 y := by
    have h01 := profile_bounds hc v hg y 0 1 (by decide) (by decide)
    have h12 := profile_bounds hc v hg y 1 2 (by decide) (by decide)
    have h03 := profile_bounds hc v hg y 0 3 (by decide) (by decide)
    have h05 := profile_bounds hc v hg y 0 5 (by decide) (by decide)
    have h23 := profile_bounds hc v hg y 2 3 (by decide) (by decide)
    have h25 := profile_bounds hc v hg y 2 5 (by decide) (by decide)
    have h35 := profile_bounds hc v hg y 3 5 (by decide) (by decide)
    norm_num1 at h01 h12 h03 h05 h23 h25 h35
    have h0 := hc.dist_triangle (u := v 0) (v := x) (w := y)
    have h2 := hc.dist_triangle (u := v 2) (v := y) (w := x)
    have h3 := hc.dist_triangle (u := v 3) (v := y) (w := x)
    have h5 := hc.dist_triangle (u := v 5) (v := y) (w := x)
    rw [SimpleGraph.dist_comm (u := y) (v := x)] at h2 h3 h5
    dsimp only [B,E,closedIndicator,evenIndicator]
    split_ifs <;> omega
  have hstrict : B x (v 0) + B (v 3) (v 0) + B (v 5) (v 0) <
      E 0 (v 0) + E 1 (v 0) + E 2 (v 0) := by
    rw [SimpleGraph.dist_comm] at hx0
    have h1 := hg 0 1 (by decide) (by decide)
    have h2 := hg 0 2 (by decide) (by decide)
    have h3 := hg 0 3 (by decide) (by decide)
    have h5 := hg 0 5 (by decide) (by decide)
    rw [SimpleGraph.dist_comm] at h1 h2 h3 h5
    norm_num [B,E,closedIndicator,evenIndicator,hx0,h1,h2,h3,h5]
  have ht := Finset.sum_lt_sum (s := (Finset.univ : Finset V))
    (f := fun y => B x y + B (v 3) y + B (v 5) y) (g := fun y => E 0 y + E 1 y + E 2 y)
    (fun y _ => hpoint y) ⟨v 0,Finset.mem_univ _,hstrict⟩
  have hB (a : V) : ∑ y : V, B a y = G.degree a + 1 := dist_le_one_count hc a
  have he (i : ℕ) : ∑ y : V, E i y ≤ G.secondSmallestDegree + 1 := sum_evenIndicator hb (v i)
  simp only [Finset.sum_add_distrib,hB] at ht
  have he0 := he 0
  have he1 := he 1
  have he2 := he 2
  omega
include hc hg in
lemma exists_bad [DecidableRel G.Adj] (hb : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1)
    (hs0 : G.secondSmallestDegree ≤ G.degree (v 0)) (hs5 : G.secondSmallestDegree ≤ G.degree (v 5)) :
    ∃ x, (G.dist (v 0) x ≤ 1 ∨ G.dist (v 5) x ≤ 1) ∧
      G.dist (v 2) x = 3 ∧ G.dist (v 3) x = 3 := by
  classical
  let B (i : ℕ) (y : V) := closedIndicator (G.dist (v i) y)
  let E (i : ℕ) (y : V) := evenIndicator (G.dist (v i) y)
  by_contra hno
  have hpoint (y : V) : B 0 y + B 5 y ≤ E 2 y + E 3 y := by
    have hneg : ¬((G.dist (v 0) y ≤ 1 ∨ G.dist (v 5) y ≤ 1) ∧
        G.dist (v 2) y = 3 ∧ G.dist (v 3) y = 3) := fun h => hno ⟨y,h⟩
    have h02 := profile_bounds hc v hg y 0 2 (by decide) (by decide)
    have h03 := profile_bounds hc v hg y 0 3 (by decide) (by decide)
    have h05 := profile_bounds hc v hg y 0 5 (by decide) (by decide)
    have h23 := profile_bounds hc v hg y 2 3 (by decide) (by decide)
    have h25 := profile_bounds hc v hg y 2 5 (by decide) (by decide)
    have h35 := profile_bounds hc v hg y 3 5 (by decide) (by decide)
    norm_num1 at h02 h03 h05 h23 h25 h35
    dsimp only [B,E,closedIndicator,evenIndicator]
    split_ifs <;> omega
  have hstrict : B 0 (v 2) + B 5 (v 2) < E 2 (v 2) + E 3 (v 2) := by
    have h0 := hg 0 2 (by decide) (by decide)
    have h3 := hg 2 3 (by decide) (by decide)
    have h5 := hg 2 5 (by decide) (by decide)
    rw [SimpleGraph.dist_comm] at h3 h5
    norm_num [B,E,closedIndicator,evenIndicator,h0,h3,h5]
  have ht := Finset.sum_lt_sum (s := (Finset.univ : Finset V))
    (f := fun y => B 0 y + B 5 y) (g := fun y => E 2 y + E 3 y)
    (fun y _ => hpoint y) ⟨v 2,Finset.mem_univ _,hstrict⟩
  have hB (i : ℕ) : ∑ y : V, B i y = G.degree (v i) + 1 := dist_le_one_count hc (v i)
  have he (i : ℕ) : ∑ y : V, E i y ≤ G.secondSmallestDegree + 1 := sum_evenIndicator hb (v i)
  simp only [Finset.sum_add_distrib,hB] at ht
  have he2 := he 2
  have he3 := he 3
  omega
include hc hg in
lemma five_low [DecidableRel G.Adj] (hb : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1)
    (hs : ∀ i ∈ ([0,2,3,5] : List ℕ), G.secondSmallestDegree ≤ G.degree (v i)) :
    ∃ x, G.degree x < G.secondSmallestDegree ∧ G.dist (v 2) x = 3 ∧ G.dist (v 3) x = 3 := by
  obtain ⟨x,hnear,hx2,hx3⟩ := exists_bad hc v hg hb (hs 0 (by decide)) (hs 5 (by decide))
  refine ⟨x,?_,hx2,hx3⟩
  rcases hnear with hn | hn
  · exact low_bad_left hc v hg hb (hs 3 (by decide)) (hs 5 (by decide)) x hn hx2 hx3
  · let w (i : ℕ) := v (5-i)
    have hw (i j : ℕ) (hij : i ≤ j) (hj : j ≤ 5) : G.dist (w i) (w j) = j-i := by
      dsimp only [w]
      rw [SimpleGraph.dist_comm, hg _ _ (by omega) (by omega)]
      omega
    exact low_bad_left hc w hw hb (hs 2 (by decide)) (hs 0 (by decide)) x hn hx3 hx2
end Five
lemma five_hits_low [Nontrivial V] [DecidableRel G.Adj] (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1) (v : ℕ → V)
    (hg : ∀ i j : ℕ, i ≤ j → j ≤ 5 → G.dist (v i) (v j) = j-i) :
    ∃ i ∈ ([0,2,3,5] : List ℕ), G.degree (v i) < G.secondSmallestDegree := by
  classical
  by_contra! hs
  obtain ⟨x,hx,_,_⟩ := five_low hc v hg hb hs
  have bad (y : V) (hn : G.dist (v 0) y ≤ 1 ∨ G.dist (v 5) y ≤ 1)
      (hy2 : G.dist (v 2) y = 3) (hy3 : G.dist (v 3) y = 3) : y = x := by
    have hy : G.degree y < G.secondSmallestDegree := by
      rcases hn with hn | hn
      · exact low_bad_left hc v hg hb (hs 3 (by decide)) (hs 5 (by decide)) y hn hy2 hy3
      · let w (i : ℕ) := v (5-i)
        have hw (i j : ℕ) (hi : i ≤ j) (hj : j ≤ 5) : G.dist (w i) (w j) = j-i := by
          dsimp only [w]
          rw [SimpleGraph.dist_comm, hg _ _ (by omega) (by omega)]
          omega
        exact low_bad_left hc w hw hb (hs 2 (by decide)) (hs 0 (by decide)) y hn hy3 hy2
    by_contra h
    have h' := degree_pair (G := G) y x h
    omega
  let B (i : ℕ) (y : V) := closedIndicator (G.dist (v i) y)
  let E (i : ℕ) (y : V) := evenIndicator (G.dist (v i) y)
  let I (a y : V) : ℕ := if a = y then 1 else 0
  have hp (y : V) : B 0 y + B 5 y + I (v 2) y + I (v 3) y ≤ E 2 y + E 3 y + I x y := by
    have h02 := profile_bounds hc v hg y 0 2 (by decide) (by decide)
    have h03 := profile_bounds hc v hg y 0 3 (by decide) (by decide)
    have h05 := profile_bounds hc v hg y 0 5 (by decide) (by decide)
    have h23 := profile_bounds hc v hg y 2 3 (by decide) (by decide)
    have h25 := profile_bounds hc v hg y 2 5 (by decide) (by decide)
    have h35 := profile_bounds hc v hg y 3 5 (by decide) (by decide)
    norm_num1 at h02 h03 h05 h23 h25 h35
    by_cases hy2 : v 2 = y
    · have hdist : G.dist (v 2) y = 0 := by rw [hy2]; simp
      have hne : v 3 ≠ y := by
        intro h
        have h' : G.dist (v 3) y = 0 := by rw [h]; simp
        omega
      dsimp only [B,E,I,closedIndicator,evenIndicator]
      split_ifs <;> omega
    by_cases hy3 : v 3 = y
    · have hdist : G.dist (v 3) y = 0 := by rw [hy3]; simp
      dsimp only [B,E,I,closedIndicator,evenIndicator]
      split_ifs <;> omega
    by_cases hyx : x = y
    · dsimp only [B,E,I,closedIndicator,evenIndicator]
      split_ifs <;> omega
    have hno : ¬((G.dist (v 0) y ≤ 1 ∨ G.dist (v 5) y ≤ 1) ∧
        G.dist (v 2) y = 3 ∧ G.dist (v 3) y = 3) := by
      rintro ⟨hn,h2,h3⟩
      exact hyx (bad y hn h2 h3).symm
    dsimp only [B,E,I,closedIndicator,evenIndicator]
    split_ifs <;> omega
  have ht := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun y _ => hp y)
  have hB (i : ℕ) : ∑ y : V, B i y = G.degree (v i) + 1 := dist_le_one_count hc (v i)
  have he (i : ℕ) : ∑ y : V, E i y ≤ G.secondSmallestDegree + 1 := sum_evenIndicator hb (v i)
  have hI (a : V) : ∑ y : V, I a y = 1 := by simp [I]
  simp only [Finset.sum_add_distrib,hB,hI] at ht
  have he2 := he 2
  have he3 := he 3
  have hs0 := hs 0 (by decide)
  have hs5 := hs 5 (by decide)
  omega
section FiveEndpoint
variable [Nontrivial V] [DecidableRel G.Adj] (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1) (v : ℕ → V)
    (hg : ∀ i j : ℕ, i ≤ j → j ≤ 5 → G.dist (v i) (v j) = j-i)
include hc hb hg in
lemma no_triangle_at_low_middle (hs : G.degree (v 2) < G.secondSmallestDegree) (z : V) :
    ¬(G.dist (v 1) z = 1 ∧ G.dist (v 2) z = 1 ∧ G.dist (v 3) z = 1) := by
  rintro ⟨h1,h2,h3⟩
  let w (i : ℕ) := if i = 2 then z else v i
  have hz (i : ℕ) (hi : i ≤ 5) (hi2 : i ≠ 2) :
      G.dist (v i) z = if i ≤ 2 then 2-i else i-2 := by
    have h01 := profile_bounds hc v hg z 0 1 (by decide) (by decide)
    have h03 := profile_bounds hc v hg z 0 3 (by decide) (by decide)
    have h14 := profile_bounds hc v hg z 1 4 (by decide) (by decide)
    have h34 := profile_bounds hc v hg z 3 4 (by decide) (by decide)
    have h15 := profile_bounds hc v hg z 1 5 (by decide) (by decide)
    have h35 := profile_bounds hc v hg z 3 5 (by decide) (by decide)
    norm_num1 at h01 h03 h14 h34 h15 h35
    interval_cases i <;> norm_num1 <;> simp only [if_true,if_false] <;> omega
  have hw (i j : ℕ) (hij : i ≤ j) (hj : j ≤ 5) : G.dist (w i) (w j) = j-i := by
    by_cases hi2 : i = 2
    · subst i
      by_cases hj2 : j = 2
      · subst j
        simp
      · have h := hz j hj hj2
        rw [SimpleGraph.dist_comm] at h
        simp only [w,if_pos rfl,if_neg hj2]
        rw [h,if_neg (by omega)]
    · by_cases hj2 : j = 2
      · subst j
        simpa only [w,if_pos rfl,if_neg hi2,if_pos hij] using hz i (by omega) hi2
      · simpa only [w,if_neg hi2,if_neg hj2] using hg i j hij hj
  obtain ⟨i,hi,hl⟩ := five_hits_low hc hb w hw
  have hne : v 2 ≠ w i := by
    by_cases hi2 : i = 2
    · subst i
      simp only [w,if_pos rfl]
      intro he
      rw [he,SimpleGraph.dist_self] at h2
      omega
    · have hi5 : i ≤ 5 := by simp at hi; omega
      simp only [w,if_neg hi2]
      intro he
      rcases lt_or_gt_of_ne hi2 with h | h
      · have hh := hg i 2 h.le (by decide)
        rw [he,SimpleGraph.dist_self] at hh
        omega
      · have hh := hg 2 i h.le hi5
        rw [he,SimpleGraph.dist_self] at hh
        omega
  have h := degree_pair (G := G) _ _ hne
  omega
private lemma right_cost (d0 d1 d2 d3 d4 d5 t : ℕ)
    (h01 : d0 ≤ d1+1 ∧ d1 ≤ d0+1) (h12 : d1 ≤ d2+1 ∧ d2 ≤ d1+1)
    (h23 : d2 ≤ d3+1 ∧ d3 ≤ d2+1) (h34 : d3 ≤ d4+1 ∧ d4 ≤ d3+1)
    (h45 : d4 ≤ d5+1 ∧ d5 ≤ d4+1) (h05 : 5 ≤ d0+d5)
    (ht : ¬(d1 = 1 ∧ d2 = 1 ∧ d3 = 1)) (h3 : 3 ≤ d3+t) (h5 : d5 ≤ t+1) :
    closedIndicator d0 + closedIndicator d1 + closedIndicator d3 + closedIndicator t ≤
      evenIndicator d2 + evenIndicator d3 + evenIndicator d4 + evenIndicator d5 := by
  unfold closedIndicator evenIndicator
  split_ifs <;> omega
include hc hg hb in
lemma bad_right_middle (hs2 : G.degree (v 2) < G.secondSmallestDegree)
    (hs : ∀ i ∈ ([0,1,3] : List ℕ), G.secondSmallestDegree ≤ G.degree (v i))
    (x : V) (hx5 : G.dist (v 5) x ≤ 1) (hx3 : G.dist (v 3) x = 3) :
    G.degree x < G.secondSmallestDegree := by
  classical
  let B (a y : V) := closedIndicator (G.dist a y)
  let E (i : ℕ) (y : V) := evenIndicator (G.dist (v i) y)
  have hp (y : V) : B (v 0) y + B (v 1) y + B (v 3) y + B x y ≤
      E 2 y + E 3 y + E 4 y + E 5 y := by
    have h01 := profile_bounds hc v hg y 0 1 (by decide) (by decide)
    have h12 := profile_bounds hc v hg y 1 2 (by decide) (by decide)
    have h23 := profile_bounds hc v hg y 2 3 (by decide) (by decide)
    have h34 := profile_bounds hc v hg y 3 4 (by decide) (by decide)
    have h45 := profile_bounds hc v hg y 4 5 (by decide) (by decide)
    have h05 := profile_bounds hc v hg y 0 5 (by decide) (by decide)
    norm_num1 at h01 h12 h23 h34 h45 h05
    have h3 := hc.dist_triangle (u := v 3) (v := y) (w := x)
    rw [SimpleGraph.dist_comm (u := y) (v := x)] at h3
    have h5 := hc.dist_triangle (u := v 5) (v := x) (w := y)
    exact right_cost _ _ _ _ _ _ _ ⟨h01.1,h01.2.1⟩ ⟨h12.1,h12.2.1⟩
      ⟨h23.1,h23.2.1⟩ ⟨h34.1,h34.2.1⟩ ⟨h45.1,h45.2.1⟩ h05.2.2
      (no_triangle_at_low_middle hc hb v hg hs2 y) (by omega) (by omega)
  have hstrict : B (v 0) (v 5) + B (v 1) (v 5) + B (v 3) (v 5) + B x (v 5) <
      E 2 (v 5) + E 3 (v 5) + E 4 (v 5) + E 5 (v 5) := by
    have h0 := hg 0 5 (by decide) (by decide)
    have h1 := hg 1 5 (by decide) (by decide)
    have h2 := hg 2 5 (by decide) (by decide)
    have h3 := hg 3 5 (by decide) (by decide)
    have h4 := hg 4 5 (by decide) (by decide)
    rw [SimpleGraph.dist_comm] at hx5
    norm_num [B,E,closedIndicator,evenIndicator,h0,h1,h2,h3,h4,hx5]
  have ht := Finset.sum_lt_sum (s := (Finset.univ : Finset V))
    (f := fun y => B (v 0) y + B (v 1) y + B (v 3) y + B x y)
    (g := fun y => E 2 y + E 3 y + E 4 y + E 5 y)
    (fun y _ => hp y) ⟨v 5,Finset.mem_univ _,hstrict⟩
  have hB (a : V) : ∑ y : V, B a y = G.degree a + 1 := dist_le_one_count hc a
  have he (i : ℕ) : ∑ y : V, E i y ≤ G.secondSmallestDegree + 1 := sum_evenIndicator hb (v i)
  simp only [Finset.sum_add_distrib,hB] at ht
  have he2 := he 2
  have he3 := he 3
  have he4 := he 4
  have he5 := he 5
  have hs0 := hs 0 (by decide)
  have hs1 := hs 1 (by decide)
  have hs3 := hs 3 (by decide)
  omega
include hc hg hb in
lemma middle_cannot_be_low (hs2 : G.degree (v 2) < G.secondSmallestDegree) : False := by
  have hs (i : ℕ) (hi : i ≤ 5) (hi2 : i ≠ 2) : G.secondSmallestDegree ≤ G.degree (v i) := by
    have hne : v 2 ≠ v i := by
      intro he
      rcases lt_or_gt_of_ne hi2 with h | h
      · have hh := hg i 2 h.le (by decide)
        rw [he,SimpleGraph.dist_self] at hh
        omega
      · have hh := hg 2 i h.le hi
        rw [he,SimpleGraph.dist_self] at hh
        omega
    exact (degree_pair _ _ hne).resolve_left (by omega)
  obtain ⟨x,hn,h2,h3⟩ := exists_bad hc v hg hb (hs 0 (by decide) (by decide)) (hs 5 (by decide) (by decide))
  have hx : G.degree x < G.secondSmallestDegree := by
    rcases hn with h | h
    · exact low_bad_left hc v hg hb (hs 3 (by decide) (by decide)) (hs 5 (by decide) (by decide)) x h h2 h3
    · refine bad_right_middle hc hb v hg hs2 ?_ x h h3
      intro i hi
      simp at hi
      exact hs i (by omega) (by omega)
  have hne : v 2 ≠ x := by
    intro he
    rw [he,SimpleGraph.dist_self] at h2
    omega
  have h := degree_pair (G := G) _ _ hne
  omega
include hc hg hb in
lemma geodesic_five_endpoints :
    G.degree (v 0) < G.secondSmallestDegree ∨ G.degree (v 5) < G.secondSmallestDegree := by
  obtain ⟨i,hi,hl⟩ := five_hits_low hc hb v hg
  simp at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact Or.inl hl
  · exact (middle_cannot_be_low hc hb v hg hl).elim
  · let w (i : ℕ) := v (5-i)
    have hw (i j : ℕ) (hi : i ≤ j) (hj : j ≤ 5) : G.dist (w i) (w j) = j-i := by
      dsimp only [w]
      rw [SimpleGraph.dist_comm, hg _ _ (by omega) (by omega)]
      omega
    exact (middle_cannot_be_low hc hb w hw hl).elim
  · exact Or.inr hl
end FiveEndpoint
lemma five_endpoints [Nontrivial V] [DecidableRel G.Adj] (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1) (a b : V) (hd : G.dist a b = 5) :
    G.degree a < G.secondSmallestDegree ∨ G.degree b < G.secondSmallestDegree := by
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist a b
  have hg (i j : ℕ) (hi : i ≤ j) (hj : j ≤ 5) :
      G.dist (p.getVert i) (p.getVert j) = j-i := geodesic hc p hp _ _ hi (by omega)
  have h := geodesic_five_endpoints hc hb p.getVert hg
  rw [p.getVert_zero,p.getVert_of_length_le (by omega : p.length ≤ 5)] at h
  exact h
lemma diameter_le_five [Nontrivial V] [DecidableRel G.Adj] (hc : G.Connected)
    (hb : ∀ x, distEven G x ≤ 1 + G.secondSmallestDegree) : G.diam ≤ 5 := by
  have hb' : ∀ x, distEven G x ≤ G.secondSmallestDegree + 1 := by
    simpa only [Nat.add_comm 1] using hb
  by_contra! h
  obtain ⟨a,b,hab⟩ := G.exists_dist_eq_diam
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist a b
  let v := p.getVert
  have hg (i j : ℕ) (hi : i ≤ j) (hj : j ≤ 6) :
      G.dist (v i) (v j) = j-i := geodesic hc p hp _ _ hi (by omega)
  have vne (i j : ℕ) (hi : i < j) (hj : j ≤ 6) : v i ≠ v j := by
    intro he
    have h := hg i j hi.le hj
    rw [he,SimpleGraph.dist_self] at h
    omega
  have h05 := five_endpoints hc hb' _ _ (hg 0 5 (by decide) (by decide))
  have h16 := five_endpoints hc hb' _ _ (hg 1 6 (by decide) (by decide))
  have h01 := degree_pair (G := G) _ _ (vne 0 1 (by decide) (by decide))
  have h06 := degree_pair (G := G) _ _ (vne 0 6 (by decide) (by decide))
  have h15 := degree_pair (G := G) _ _ (vne 1 5 (by decide) (by decide))
  have h56 := degree_pair (G := G) _ _ (vne 5 6 (by decide) (by decide))
  omega
end OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
end
-- Source module Graph189CutClassification
section
namespace Graph189CutClassification
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {A B S : Finset V}
theorem classify_actual (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {v : V | v ∉ T}).Connected)
    (cap : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    (big : S.card*G.secondSmallestDegree <
      (B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card) :
    let X := A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
    (∀ i ∈ X, ((Graph189PortLabels.support G S i).filter
      (fun z => ∃ j ∈ X, ¬ G.Adj j z)).card ≤ 1) ∨
    (∀ i ∈ X, (S.filter (fun z => ¬ G.Adj i z ∧ ∃ j ∈ X, G.Adj j z)).card ≤ 1) := by
  classical
  let X := A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
  let Y := B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
  apply Graph189PortLabels.classify G X S
  intro i hi j hj
  have c' (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by simpa [Nat.add_comm] using cap v
  apply Graph189PortDifference.one_new_label (Y := Y) hc sides (filter_subset _ _)
    (mem_filter.mp hj).1 (mem_filter.mp hi).1 _ (fun a ha => (sides.contacts_of_minimum smaller ha).1)
    c' big
  intro v hv
  have d := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u:=j) (v:=v)).trans
    (diameter_le_five hc cap)
  have not5 : G.dist j v ≠ 5 := by
    intro eq
    rcases five_endpoints hc c' j v eq with h | h
    · exact (not_lt_of_ge (mem_filter.mp hj).2) h
    · exact (not_lt_of_ge (mem_filter.mp hv).2) h
  omega
end Graph189CutClassification
end
-- Source module Graph189CoSingleton
section
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189CoSingleton
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A B S D Y : Finset V}
omit [Fintype V] in
theorem odd_to_nonport (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    {x v : V} (ax : x ∈ A) (bv : v ∈ B) (np : ∀ j ∈ S, ¬G.Adj j v)
    (near : G.dist x v ≤ 4) (odd : ¬Even (G.dist x v)) :
    ∃ j ∈ S, G.Adj x j ∧ G.dist j v = 2 := by
  classical
  have no : G.dist x v ≠ 1 := fun h => sides.no_cross x ax v bv (dist_eq_one_iff_adj.mp h)
  have three : G.dist x v = 3 := by rw [Nat.even_iff] at odd; omega
  obtain ⟨p,hp⟩ := (hc x v).exists_walk_length_eq_dist
  obtain ⟨j,hj,mem⟩ := sides.meets ax bv p
  have split := congrArg SimpleGraph.Walk.length (Walk.take_spec p mem)
  rw [Walk.length_append] at split
  have left := G.dist_le (p.takeUntil j mem)
  have right := G.dist_le (p.dropUntil j mem)
  have tri := hc.dist_triangle (u:=x) (v:=j) (w:=v)
  have nz : G.dist x j ≠ 0 := fun eq =>
    Finset.disjoint_left.mp sides.left_cut ax ((hc.dist_eq_zero_iff.mp eq).symm ▸ hj)
  have nz' : G.dist j v ≠ 0 := fun eq =>
    Finset.disjoint_left.mp sides.right_cut bv ((hc.dist_eq_zero_iff.mp eq) ▸ hj)
  have none : G.dist j v ≠ 1 := fun h => np j hj (dist_eq_one_iff_adj.mp h)
  exact ⟨j,hj,dist_eq_one_iff_adj.mp (by omega),by omega⟩
private theorem dbl {k : ℕ} (s y : Finset V) (first second : V → V)
    (away : ∀ i ∈ s, first i ∉ y ∧ second i ∉ y) (cap : ∀ v, G.distEven v ≤ k+1)
    (twice : ∀ v ∈ y, 2 ≤ (s.filter (fun i => Even (G.dist (first i) v))).card +
      (s.filter (fun i => Even (G.dist (second i) v))).card) : y.card ≤ s.card*k := by
  classical
  have count (w : V) (nw : w ∉ y) : (y.filter (fun v => Even (G.dist w v))).card ≤ k := by
    let E := univ.filter (fun v => Even (G.dist w v))
    have ew : w ∈ E := by simp [E]
    have sub : y.filter (fun v => Even (G.dist w v)) ⊆ E.erase w := by
      intro v hv
      obtain ⟨hy,he⟩ := mem_filter.mp hv
      exact mem_erase.mpr ⟨fun eq => nw (eq ▸ hy),mem_filter.mpr ⟨mem_univ _,he⟩⟩
    have h := card_le_card sub
    rw [card_erase_of_mem ew] at h
    have b := cap w
    change E.card ≤ k+1 at b
    omega
  have swap (f : V → V) : (∑ v ∈ y, (s.filter (fun i => Even (G.dist (f i) v))).card) =
      ∑ i ∈ s, (y.filter (fun v => Even (G.dist (f i) v))).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  have both := Finset.sum_le_sum twice
  rw [Finset.sum_add_distrib,swap first,swap second] at both
  have one := Finset.sum_le_sum (fun i hi => count (first i) (away i hi).1)
  have two := Finset.sum_le_sum (fun i hi => count (second i) (away i hi).2)
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at one two both
  omega
theorem bound (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (ds : D ⊆ S) (ys : Y ⊆ B) (many : 3 ≤ D.card) {f : V → V}
    (reps : ∀ i ∈ D, f i ∈ A ∧ ¬G.Adj (f i) i ∧ ∀ j ∈ S, j ≠ i → G.Adj (f i) j)
    (diam : ∀ i ∈ D, ∀ v ∈ Y, G.dist (f i) v ≤ 4) {k : ℕ}
    (cap : ∀ v, G.distEven v ≤ k+1) : Y.card ≤ S.card*k := by
  classical
  let g (i : V) := if i ∈ D then f i else i
  have rdis (i : V) (hi : i ∈ S) : i ∉ Y := fun hv => Finset.disjoint_left.mp sides.right_cut (ys hv) hi
  refine dbl (G:=G) S Y id g ?_ cap ?_
  · intro i hi
    refine ⟨rdis i hi,?_⟩
    by_cases d : i ∈ D
    · simpa [g,d] using (show f i ∉ Y from fun hv =>
        Finset.disjoint_left.mp sides.apart (reps i d).1 (ys hv))
    · simpa [g,d] using rdis i hi
  · intro v hv
    let E := S.filter (fun i => Even (G.dist i v))
    let F := S.filter (fun i => Even (G.dist (g i) v))
    change 2 ≤ E.card + F.card
    by_cases port : ∃ j ∈ S, G.Adj j v
    · obtain ⟨j,hj,jv⟩ := port
      have incl : D.erase j ⊆ F := by
        intro i hi
        obtain ⟨ij,id'⟩ := mem_erase.mp hi
        have hit := Graph189PortDifference.cross_two hc sides (reps i id').1 (ys hv) ((reps i id').2.2 j hj ij.symm) jv
        exact mem_filter.mpr ⟨ds id',by simp [g,id',hit]⟩
      have n := card_le_card incl
      by_cases jd : j ∈ D
      · rw [card_erase_of_mem jd] at n; omega
      · rw [erase_eq_of_notMem jd] at n; omega
    · push Not at port
      have miss (i : V) (di : i ∈ D) (skip : ∀ j ∈ E, j=i) : i ∈ F := by
        apply mem_filter.mpr
        refine ⟨ds di,?_⟩
        simp only [g,if_pos di]
        by_contra odd
        obtain ⟨j,hj,hit,dj⟩ := odd_to_nonport hc sides (reps i di).1 (ys hv) port (diam i di v hv) odd
        have eq := skip j (mem_filter.mpr ⟨hj,by simp [dj]⟩)
        exact (reps i di).2.1 (eq ▸ hit)
      by_cases large : 2 ≤ E.card
      · omega
      have unique {i j : V} (hi : i ∈ E) (hj : j ∈ E) : i=j :=
        card_le_one_iff.mp (show E.card ≤ 1 by omega) hi hj
      by_cases empty : E = ∅
      · have incl : D ⊆ F := fun i hi => miss i hi (fun j hj => by simp [empty] at hj)
        have b := card_le_card incl; omega
      · obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr empty
        have pos := card_pos.mpr (show E.Nonempty from ⟨j,hj⟩)
        have other : j ∈ F := by
          by_cases jd : j ∈ D
          · exact miss j jd (fun i hi => unique hi hj)
          · exact mem_filter.mpr ⟨(mem_filter.mp hj).1,by simpa [g,jd] using (mem_filter.mp hj).2⟩
        have pos' := card_pos.mpr (show F.Nonempty from ⟨j,other⟩)
        omega
end Graph189CoSingleton
end
-- Source module Graph189DoubleDescent
section
open SimpleGraph Finset
namespace Graph189DoubleDescent
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
omit [Fintype V] [DecidableEq V] in
private theorem first {x a : V} (hc : G.Connected) (ne : x ≠ a) :
    ∃ u, G.Adj x u ∧ G.dist x a = G.dist u a + 1 := by
  obtain ⟨p,d⟩ := (hc x a).exists_walk_length_eq_dist
  cases p with
  | nil => exact (ne rfl).elim
  | cons he tail =>
    rename_i y
    refine ⟨_,he,?_⟩
    have h := G.dist_le tail
    have t := hc.dist_triangle (u:=x) (v:=y) (w:=a)
    rw [dist_eq_one_iff_adj.mpr he] at t
    rw [Walk.length_cons] at d
    omega
theorem unique_anchor (hc : G.Connected) (x : V) (S B : Finset V)
    (xs : x ∉ S) (xb : x ∉ B) (out : ∀ y, G.Adj x y → y ∉ B)
    (cut : ∀ b ∈ B, ∀ p : G.Walk x b, ∃ a ∈ S, a ∈ p.support)
    (k : ℕ) (cap : ∀ u, G.distEven u ≤ k+1) (big : S.card*k < B.card)
    {u a b : V} (hu : G.Adj x u) (ha : a ∈ S) (hb : b ∈ S)
    (da : G.dist x a = G.dist u a + 1) (db : G.dist x b = G.dist u b + 1) :
    a = b := by
  classical
  let valid (z y : V) := G.Adj x y ∧ G.dist x z = G.dist y z + 1
  have sel (z) (hz : z ∈ S) : ∃ y, valid z y := first hc (by rintro rfl; exact xs hz)
  let f (z : V) := if z = a ∨ z = b then u else if h : z ∈ S then (sel z h).choose else u
  have works (z) (hz : z ∈ S) : valid z (f z) := by
    by_cases hh : z = a ∨ z = b
    · rcases hh with he | he
      · subst z
        simpa [f] using (show valid a u from ⟨hu,da⟩)
      · subst z
        simpa [f] using (show valid b u from ⟨hu,db⟩)
    · simpa only [f,if_neg hh,dif_pos hz] using (sel z hz).choose_spec
  let R := S.image f
  have edge (y) (hy : y ∈ R) : G.Adj x y := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact (works i hi).1
  have steps (i) (hi : i ∈ S) : ∃ y ∈ R, G.dist x i = G.dist y i + 1 :=
    ⟨f i,mem_image_of_mem _ hi,(works i hi).2⟩
  have bound := Graph189SeparatorCover.of_walk_separator hc x B S R xb
    (fun y hy => out y (edge y hy)) edge cut steps k cap
  have same : R.card = S.card := by
    have le : R.card ≤ S.card := card_image_le
    by_contra hn
    have hl : R.card + 1 ≤ S.card := by omega
    exact (not_lt_of_ge (bound.trans (Nat.mul_le_mul_right k hl))) big
  have inj : Set.InjOn f (S : Set V) := card_image_iff.mp same
  exact inj ha hb (by simp [f])
end Graph189DoubleDescent
end
-- Source module Graph189EdgeOrder
section
namespace Graph189EdgeOrder
open Finset SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem predecessor {x z : V} {j : ℕ} (hz : G.dist x z = j+1) :
    ∃ a, G.dist x a = j ∧ G.Adj a z := by
  have hr : G.dist z x = j+1 := by rwa [dist_comm]
  have hp : G.Reachable z x := Reachable.of_dist_ne_zero (by omega)
  obtain ⟨walk,hlen⟩ := hp.exists_walk_length_eq_dist
  cases walk with
  | nil => simp at hz
  | cons he tail =>
    rename_i a
    have ht : tail.length = j := by rw [Walk.length_cons,hr] at hlen; omega
    have hh : G.dist x a ≤ j := by rw [dist_comm]; exact ht ▸ G.dist_le tail
    have := he.diff_dist_adj (u := x)
    exact ⟨a,by omega,he.symm⟩
theorem edge_order (hc : G.Connected) {x y : V} (hxy : G.Adj x y) {k : ℕ}
    (cap : ∀ v, G.distEven v ≤ k+1) :
    Fintype.card V ≤ 2*k+2+(G.neighborFinset x ∩ G.neighborFinset y).card +
      k*(k+1+(G.neighborFinset x ∩ G.neighborFinset y).card-G.degree y) := by
  classical
  let E (v : V) := Finset.univ.filter (fun w => Even (G.dist v w))
  let X := G.neighborFinset x
  let Y := G.neighborFinset y
  let C := X ∩ Y
  let A := E x \ Y
  let T := univ.filter (fun w => 3 ≤ G.dist x w ∧ 3 ≤ G.dist y w ∧ ¬Even (G.dist x w))
  have ecap (v : V) : (E v).card ≤ k+1 := cap v
  have yw (w : V) (hw : w ∈ Y) : G.Adj y w := (G.mem_neighborFinset _ _).mp hw
  have yn (w : V) (hw : w ∈ Y \ X) : w ∈ E x := by
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hw
    have htwo := hc.dist_triangle (u := x) (v := y) (w := w)
    rw [dist_eq_one_iff_adj.mpr hxy,dist_eq_one_iff_adj.mpr (yw _ hy)] at htwo
    have notone : G.dist x w ≠ 1 := fun h => hn ((G.mem_neighborFinset _ _).mpr (dist_eq_one_iff_adj.mp h))
    exact mem_filter.mpr ⟨mem_univ _,by rw [Nat.even_iff]; omega⟩
  have asub : A ∪ (Y \ X) ⊆ E x := by
    intro w hw
    exact (mem_union.mp hw).elim (fun ha => (mem_sdiff.mp ha).1) (yn w)
  have dj : Disjoint A (Y \ X) := by
    rw [Finset.disjoint_left]
    exact fun _ ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
  have ac : A.card ≤ k+1+C.card-G.degree y := by
    have hh := (card_le_card asub).trans (ecap x)
    rw [card_union_of_disjoint dj] at hh
    have hs := Finset.card_sdiff_add_card_inter Y X
    rw [Finset.inter_comm Y X] at hs
    have hy : Y.card = G.degree y := G.card_neighborFinset_eq_degree y
    change A.card ≤ k+1+(X ∩ Y).card-G.degree y
    omega
  let row (a : V) := T.filter (fun w => G.Adj a w ∧ G.dist x w = G.dist x a+1)
  have rcap (a : V) : (row a).card ≤ k := by
    by_cases hn : (row a).Nonempty
    · obtain ⟨w,hw⟩ := hn
      obtain ⟨ht,_,he⟩ := mem_filter.mp hw
      have hh := (mem_filter.mp ht).2.1
      obtain ⟨b,hb,hab⟩ := predecessor (G := G) (x := x) (z := a) (j := G.dist x a-1) (by omega)
      have hs : insert b (row a) ⊆ E b := by
        intro v hv
        rcases mem_insert.mp hv with rfl | hv
        · exact mem_filter.mpr ⟨mem_univ _,by simp⟩
        · obtain ⟨_,hav,hvlen⟩ := mem_filter.mp hv
          have hlu := hc.dist_triangle (u := b) (v := a) (w := v)
          rw [dist_eq_one_iff_adj.mpr hab,dist_eq_one_iff_adj.mpr hav] at hlu
          have hlo := hc.dist_triangle (u := x) (v := b) (w := v)
          exact mem_filter.mpr ⟨mem_univ _,by rw [Nat.even_iff]; omega⟩
      have hnb : b ∉ row a := by intro h; have := (mem_filter.mp h).2.2; omega
      have hsize := (card_le_card hs).trans (ecap b)
      rw [Finset.card_insert_of_notMem hnb] at hsize
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  have tr : T ⊆ A.biUnion row := by
    intro w hw
    obtain ⟨hx,hy,ho⟩ := (mem_filter.mp hw).2
    obtain ⟨a,ha,haw⟩ := predecessor (G := G) (x := x) (z := w) (j := G.dist x w-1) (by omega)
    have he : Even (G.dist x a) := by rw [Nat.even_iff] at ho ⊢; omega
    have hna : a ∉ Y := by
      intro h
      have ht := hc.dist_triangle (u := y) (v := a) (w := w)
      rw [dist_eq_one_iff_adj.mpr (yw _ h),dist_eq_one_iff_adj.mpr haw] at ht
      omega
    exact mem_biUnion.mpr ⟨a,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,he⟩,hna⟩,
      mem_filter.mpr ⟨hw,haw,by omega⟩⟩
  have tc : T.card ≤ k*A.card := calc
    T.card ≤ (A.biUnion row).card := card_le_card tr
    _ ≤ ∑ a ∈ A, (row a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ A, k := Finset.sum_le_sum fun a _ => rcap a
    _ = _ := by simp [Nat.mul_comm]
  have all : univ ⊆ ((E x ∪ E y) ∪ C) ∪ T := by
    intro v _
    by_cases ex : Even (G.dist x v)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,ex⟩)))
    by_cases ey : Even (G.dist y v)
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,ey⟩)))
    have h1 := hc.dist_triangle (u:=x) (v:=y) (w:=v)
    have h2 := hc.dist_triangle (u:=y) (v:=x) (w:=v)
    rw [dist_eq_one_iff_adj.mpr hxy] at h1
    rw [dist_eq_one_iff_adj.mpr hxy.symm] at h2
    have o1 := ex
    have o2 := ey
    rw [Nat.even_iff] at o1 o2
    by_cases large : 3 ≤ G.dist x v
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,large,by omega,ex⟩)
    · have ax : G.dist x v = 1 := by omega
      have ay : G.dist y v = 1 := by omega
      exact mem_union_left _ (mem_union_right _ (mem_inter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr (dist_eq_one_iff_adj.mp ax),
         (G.mem_neighborFinset _ _).mpr (dist_eq_one_iff_adj.mp ay)⟩))
  have total := card_le_card all
  rw [card_univ] at total
  have h1 := Finset.card_union_le (E x) (E y)
  have h2 := Finset.card_union_le (E x ∪ E y) C
  have h3 := Finset.card_union_le ((E x ∪ E y) ∪ C) T
  have mul := Nat.mul_le_mul_left k ac
  have ecx := ecap x
  have ecy := ecap y
  change Fintype.card V ≤ 2*k+2+C.card+k*(k+1+C.card-G.degree y)
  omega
end Graph189EdgeOrder
end
-- Source module Graph189CommonCutLabel
section
namespace Graph189CommonCutLabel
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem complete_label (hc : G.Connected) {S : Finset V} {i z : V} (hi : i ∈ S)
    (zi : G.Adj z i) (within : G.neighborFinset z ∩ G.neighborFinset i ⊆ S)
    {k : ℕ} (cap : ∀ v, G.distEven v ≤ k+1) (high : k ≤ G.degree i)
    (big : (S.card+1)*k+S.card < Fintype.card V) :
    ∀ j ∈ S, j ≠ i → G.Adj i j := by
  classical
  let C := G.neighborFinset z ∩ G.neighborFinset i
  have cut : C ⊆ S.erase i := by
    intro j hj
    have e := (G.mem_neighborFinset _ _).mp (mem_inter.mp hj).2
    exact mem_erase.mpr ⟨e.ne.symm,within hj⟩
  have order := Graph189EdgeOrder.edge_order hc zi cap
  change Fintype.card V ≤ 2*k+2+C.card+k*(k+1+C.card-G.degree i) at order
  have linear : Fintype.card V ≤ 2*k+2+C.card+k*(1+C.card) :=
    order.trans (Nat.add_le_add_left (Nat.mul_le_mul_left k (by omega)) _)
  have all : C = S.erase i := by
    apply Finset.eq_of_subset_of_card_le cut
    by_contra hlt
    have erased := card_erase_of_mem hi
    have c : C.card+2 ≤ S.card := by omega
    have prod := Nat.mul_le_mul_left k c
    nlinarith
  intro j hj ne
  have hj' : j ∈ C := all ▸ mem_erase.mpr ⟨ne,hj⟩
  exact (G.mem_neighborFinset _ _).mp (mem_inter.mp hj').2
theorem forced_contact (hc : G.Connected) {x i j : V} (S B : Finset V)
    (xs : x ∉ S) (xb : x ∉ B) (out : ∀ y, G.Adj x y → y ∉ B)
    (cut : ∀ b ∈ B, ∀ p : G.Walk x b, ∃ a ∈ S, a ∈ p.support)
    {k : ℕ} (cap : ∀ u, G.distEven u ≤ k+1) (big : S.card*k < B.card)
    (hi : i ∈ S) (hj : j ∈ S) (xj : G.Adj x j) (ij : G.Adj i j) :
    G.Adj x i := by
  by_contra missing
  have ne : x ≠ i := by rintro rfl; exact xs hi
  have lo := (hc x i).one_lt_dist_of_ne_of_not_adj ne missing
  have hi2 := hc.dist_triangle (u:=x) (v:=j) (w:=i)
  rw [dist_eq_one_iff_adj.mpr xj, dist_eq_one_iff_adj.mpr ij.symm] at hi2
  have dj : G.dist x j = G.dist j j + 1 := by simp [dist_eq_one_iff_adj.mpr xj]
  have di : G.dist x i = G.dist j i + 1 := by rw [dist_eq_one_iff_adj.mpr ij.symm]; omega
  exact ij.ne (Graph189DoubleDescent.unique_anchor hc x S B xs xb out cut k cap big xj hi hj di dj)
end Graph189CommonCutLabel
end
-- Source module Graph189HighLabel
section
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189HighLabel
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {A B S : Finset V}
theorem all_labels (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {u : V | u ∉ T}).Connected)
    (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1)
    (population : S.card * G.secondSmallestDegree < B.card)
    (order : (S.card+1)*G.secondSmallestDegree+S.card < Fintype.card V)
    (port : ∃ x ∈ A, G.secondSmallestDegree ≤ G.degree x ∧ ∃ j ∈ S, G.Adj x j)
    {i : V} (hi : i ∈ S) :
    ∃ x ∈ A, G.secondSmallestDegree ≤ G.degree x ∧ G.Adj x i := by
  classical
  by_contra refused
  obtain ⟨⟨z,hz,zi⟩,_⟩ := sides.contacts_of_minimum smaller hi
  have low : G.degree z < G.secondSmallestDegree := by
    by_contra! high
    exact refused ⟨z,hz,high,zi⟩
  have high_of_ne {v} (ne : z ≠ v) : G.secondSmallestDegree ≤ G.degree v :=
    (degree_pair (G := G) z v ne).resolve_left (not_le_of_gt low)
  have ihigh := high_of_ne zi.ne
  have within : G.neighborFinset z ∩ G.neighborFinset i ⊆ S := by
    intro v hv
    obtain ⟨zv,iv⟩ := mem_inter.mp hv
    have zv' := (G.mem_neighborFinset _ _).mp zv
    have iv' := (G.mem_neighborFinset _ _).mp iv
    rcases sides.cover v with ha | hb | hs
    · exact (refused ⟨v,ha,high_of_ne zv'.ne,iv'.symm⟩).elim
    · exact (sides.no_cross z hz v hb zv').elim
    · exact hs
  have all := Graph189CommonCutLabel.complete_label hc hi zi within cap ihigh order
  obtain ⟨x,hx,xhigh,j,hj,xj⟩ := port
  apply refused
  refine ⟨x,hx,xhigh,?_⟩
  by_cases eq : j = i
  · exact eq ▸ xj
  have ij := all j hj eq
  apply Graph189CommonCutLabel.forced_contact hc S B
    (fun hs => Finset.disjoint_left.mp sides.left_cut hx hs)
    (fun hb => Finset.disjoint_left.mp sides.apart hx hb)
    (fun y edge hy => sides.no_cross x hx y hy edge)
    (fun b hb p => sides.meets hx hb p) cap population hi hj xj ij
theorem large_side_has_high_port (sides : Graph189CutSides.CutSides G A B S)
    (deletion : ∀ z : V, (G.induce {v : V | v ≠ z}).Connected)
    (size : 2 ≤ A.card) {z i : V} (hz : z ∈ A) (hi : i ∈ S) (zi : G.Adj z i) :
    ∃ x ∈ A, G.secondSmallestDegree ≤ G.degree x ∧ ∃ j ∈ S, G.Adj x j := by
  classical
  by_cases h : G.secondSmallestDegree ≤ G.degree z
  · exact ⟨z,hz,h,i,hi,zi⟩
  have sz := card_erase_of_mem hz
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < (A.erase z).card)
  obtain ⟨b,hb⟩ := sides.right_nonempty
  have bn : b ≠ z := by
    rintro rfl
    exact Finset.disjoint_left.mp sides.apart hz hb
  let D : Set V := {v | v ≠ z}
  obtain ⟨walk⟩ := deletion z (⟨a,(mem_erase.mp ha).1⟩ : D) (⟨b,bn⟩ : D)
  obtain ⟨v,w,hv,hw,edge,_⟩ := Graph189CutSides.walk_exits (G := G.induce D)
    (fun t : D => t.val ∈ A) walk (mem_erase.mp ha).2
    (fun hba => Finset.disjoint_left.mp sides.apart hba hb)
  have vw : G.Adj v.val w.val := edge
  have high := (degree_pair (G := G) z v.val v.property.symm).resolve_left h
  rcases sides.cover w.val with hwa | hwb | hws
  · exact (hw hwa).elim
  · exact (sides.no_cross v.val hv w.val hwb vw).elim
  · exact ⟨v.val,hv,high,w.val,hws,vw⟩
theorem all_labels_of_large_side (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (deletion : ∀ z : V, (G.induce {v : V | v ≠ z}).Connected)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {u : V | u ∉ T}).Connected)
    (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1)
    (population : S.card * G.secondSmallestDegree < B.card) (size : 2 ≤ A.card)
    (order : (S.card+1)*G.secondSmallestDegree+S.card < Fintype.card V)
    {i : V} (hi : i ∈ S) :
    ∃ x ∈ A, G.secondSmallestDegree ≤ G.degree x ∧ G.Adj x i := by
  obtain ⟨⟨z,hz,zi⟩,_⟩ := sides.contacts_of_minimum smaller hi
  exact all_labels hc sides smaller cap population order
    (large_side_has_high_port sides deletion size hz hi zi) hi
omit [Nontrivial V] [DecidableRel G.Adj] in
theorem singleton_side_order (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {u : V | u ∉ T}).Connected)
    {k : ℕ} (cap : ∀ v, G.distEven v ≤ k+1) (size : A.card = 1) :
    Fintype.card V ≤ (S.card+1)*k+S.card+1 := by
  classical
  obtain ⟨z,hz⟩ := card_eq_one.mp size
  have zm : z ∈ A := hz ▸ mem_singleton_self _
  have touches (a : V) (ha : a ∈ S) : G.Adj z a := by
    obtain ⟨⟨v,hv,edge⟩,_⟩ := sides.contacts_of_minimum smaller ha
    have vz : v = z := mem_singleton.mp (hz ▸ hv)
    exact vz ▸ edge
  have bcount := Graph189SeparatorCover.of_walk_separator hc z B S S
    (fun hb => Finset.disjoint_left.mp sides.apart zm hb)
    (fun a ha hb => Finset.disjoint_left.mp sides.right_cut hb ha)
    touches (fun b hb p => sides.meets zm hb p)
    (fun a ha => ⟨a,ha,by simp [dist_eq_one_iff_adj.mpr (touches a ha)]⟩) k cap
  have cov : univ ⊆ (A ∪ B) ∪ S := by
    intro v _
    rcases sides.cover v with h | h | h
    · exact mem_union_left _ (mem_union_left _ h)
    · exact mem_union_left _ (mem_union_right _ h)
    · exact mem_union_right _ h
  have n := card_le_card cov
  rw [card_univ] at n
  have h1 := card_union_le (A ∪ B) S
  have h2 := card_union_le A B
  omega
theorem all_labels_in_order_range (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (deletion : ∀ z : V, (G.induce {v : V | v ≠ z}).Connected)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {u : V | u ∉ T}).Connected)
    (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1)
    (population : S.card * G.secondSmallestDegree < B.card)
    (order : (S.card+1)*G.secondSmallestDegree+S.card+1 < Fintype.card V)
    {i : V} (hi : i ∈ S) :
    ∃ x ∈ A, G.secondSmallestDegree ≤ G.degree x ∧ G.Adj x i := by
  have pos : 0 < A.card := card_pos.mpr sides.left_nonempty
  have size : 2 ≤ A.card := by
    by_contra! small
    have singleton : A.card = 1 := by omega
    exact (not_lt_of_ge (singleton_side_order hc sides smaller cap singleton)) order
  exact all_labels_of_large_side hc sides deletion smaller cap population size (by omega) hi
end Graph189HighLabel
end
-- Source module Graph189CutFamilies
section
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189CutFamilies
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V}
theorem singleton_or_two_missing (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {v : V | v ∉ T}).Connected)
    (deletion : ∀ z : V, (G.induce {v : V | v ≠ z}).Connected)
    (cap : ∀ v, G.distEven v ≤ 1+G.secondSmallestDegree)
    (big : S.card*G.secondSmallestDegree < (B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card)
    (order : (S.card+1)*G.secondSmallestDegree+S.card+1 < Fintype.card V) :
    let X := A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
    let D := S.filter (fun i => ∃ x ∈ X, ¬G.Adj x i)
    (∀ x ∈ X, ((Graph189PortLabels.support G S x).filter (fun i => ∃ y ∈ X, ¬G.Adj y i)).card ≤ 1) ∨
      D.card ≤ 2 := by
  classical
  let X := A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
  let Y := B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
  let D := S.filter (fun i => ∃ x ∈ X, ¬G.Adj x i)
  change _ ∨ D.card ≤ 2
  rcases Graph189CutClassification.classify_actual hc sides smaller cap big with single | co
  · exact Or.inl single
  right
  by_contra! large
  have cap' (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by simpa [Nat.add_comm] using cap v
  have bcard : Y.card ≤ B.card := card_le_card (filter_subset _ _)
  have each (i : V) (si : i ∈ S) : ∃ x ∈ X, G.Adj x i := by
    obtain ⟨x,xa,high,xi⟩ := Graph189HighLabel.all_labels_in_order_range hc sides deletion
      smaller cap' (big.trans_le bcard) order si
    exact ⟨x,mem_filter.mpr ⟨xa,high⟩,xi⟩
  obtain ⟨z,_⟩ := sides.left_nonempty
  let f (i : V) := if h : i ∈ D then ((mem_filter.mp h).2 : ∃ x ∈ X, ¬G.Adj x i).choose else z
  have rep (i : V) (di : i ∈ D) : f i ∈ X ∧ ¬G.Adj (f i) i := by
    simpa only [f,dif_pos di] using ((mem_filter.mp di).2 : ∃ x ∈ X, ¬G.Adj x i).choose_spec
  have spec (i : V) (di : i ∈ D) : f i ∈ A ∧ ¬G.Adj (f i) i ∧ ∀ j ∈ S, j ≠ i → G.Adj (f i) j := by
    obtain ⟨high,no⟩ := rep i di
    refine ⟨(mem_filter.mp high).1,no,?_⟩
    intro j sj ji
    by_contra nope
    have si := (mem_filter.mp di).1
    exact ji (card_le_one_iff.mp (co (f i) high)
      (mem_filter.mpr ⟨sj,nope,each j sj⟩) (mem_filter.mpr ⟨si,no,each i si⟩))
  have diam (i : V) (di : i ∈ D) (y : V) (hy : y ∈ Y) : G.dist (f i) y ≤ 4 := by
    have h := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u:=f i) (v:=y)).trans (diameter_le_five hc cap)
    have nf : G.dist (f i) y ≠ 5 := by
      intro eq
      rcases five_endpoints hc cap' (f i) y eq with h | h
      · exact (not_lt_of_ge (mem_filter.mp (rep i di).1).2) h
      · exact (not_lt_of_ge (mem_filter.mp hy).2) h
    omega
  exact (not_lt_of_ge (Graph189CoSingleton.bound hc sides (filter_subset _ _) (filter_subset _ _)
    large spec diam cap')) big
end Graph189CutFamilies
end
-- Source module Graph189ResidualWindows
section
namespace Graph189PrivateQuota
open Finset SimpleGraph
open scoped BigOperators
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} {G : SimpleGraph V} {A B S : Finset V}
theorem exact_two (hc : G.Connected) {x i y : V}
    (xi : G.Adj x i) (iy : G.Adj i y) (ne : x ≠ y) (no : ¬G.Adj x y) : G.dist x y = 2 := by
  have lo := (hc x y).one_lt_dist_of_ne_of_not_adj ne no
  have hi := hc.dist_triangle (u:=x) (v:=i) (w:=y)
  rw [dist_eq_one_iff_adj.mpr xi,dist_eq_one_iff_adj.mpr iy] at hi
  omega
variable [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj]
omit [Nontrivial V] [DecidableRel G.Adj] in
theorem two_layer_budget (G : SimpleGraph V) {k : ℕ} {i : V}
    (cap : G.distEven i ≤ k+1) (C D : Finset V) (dis : Disjoint C D)
    (hc2 : ∀ v ∈ C, G.dist i v = 2) (hd2 : ∀ v ∈ D, G.dist i v = 2) :
    C.card + D.card ≤ k := by
  classical
  have notMem : i ∉ C ∪ D := by
    intro h
    rcases mem_union.mp h with hc | hd
    · simpa using hc2 i hc
    · simpa using hd2 i hd
  have sub : insert i (C ∪ D) ⊆ univ.filter (fun v => Even (G.dist i v)) := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · simp
    rcases mem_union.mp hv with hc | hd
    · simp [hc2 v hc]
    · simp [hd2 v hd]
  have h := (card_le_card sub).trans cap
  rw [card_insert_of_notMem notMem,card_union_of_disjoint dis] at h
  omega
omit [Fintype V] [Nontrivial V] [DecidableRel G.Adj] in
theorem support_card_le {U C : Finset V} (h : (U \ C).card ≤ 1) : U.card ≤ C.card+1 := by
  have h1 := card_sdiff_add_card_inter U C
  have h2 : (U ∩ C).card ≤ C.card := card_le_card inter_subset_right
  omega
private theorem own_anchor_window (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1) {i a : V} (hi : i ∈ S)
    (ha : a ∈ A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)) (ai : G.Adj a i)
    {c : ℕ} (limited : (Graph189PortLabels.support G S a).card ≤ c+1)
    (Z : Finset V) (sub : Z ⊆ B) (metric : ∀ v ∈ Z, G.dist i v = 2) :
    Z.card ≤ ((A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).filter (G.Adj i)).card+c+1 := by
  classical
  let k := G.secondSmallestDegree
  let X := A.filter (fun v => k ≤ G.degree v)
  let QA (i : V) := X.filter (G.Adj i)
  let EA (i : V) := X.filter (fun v => G.dist i v = 2)
  have xs : X ⊆ A := filter_subset _ _
  let Nhood := insert a (A ∩ G.neighborFinset a)
  let H := Nhood.filter (fun v => k ≤ G.degree v)
  let L := Nhood.filter (fun v => ¬ k ≤ G.degree v)
  have cs : Nhood ⊆ A := by
    intro v hv
    exact (mem_insert.mp hv).elim (fun e => e ▸ xs ha) (fun h => (mem_inter.mp h).1)
  have degree_split : G.neighborFinset a ⊆ (A ∩ G.neighborFinset a) ∪ Graph189PortLabels.support G S a := by
    intro v hv
    rcases sides.cover v with hA | hB | hS
    · exact mem_union_left _ (mem_inter.mpr ⟨hA,hv⟩)
    · exact (sides.no_cross a (xs ha) v hB ((G.mem_neighborFinset _ _).mp hv)).elim
    · exact mem_union_right _ (mem_filter.mpr ⟨hS,(G.mem_neighborFinset _ _).mp hv⟩)
  have point := limited
  have adeg := (card_le_card degree_split).trans (card_union_le _ _)
  rw [G.card_neighborFinset_eq_degree] at adeg
  have hhigh := (mem_filter.mp ha).2
  have csize : k ≤ Nhood.card + c := by
    unfold Nhood
    rw [card_insert_of_notMem (show a ∉ A ∩ G.neighborFinset a from by simp)]
    omega
  have low_size : L.card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    by_contra hne
    exact (degree_pair (G:=G) u v hne).elim (mem_filter.mp hu).2 (mem_filter.mp hv).2
  have sizes := Nhood.card_filter_add_card_filter_not (fun v => k ≤ G.degree v)
  change H.card + L.card = Nhood.card at sizes
  have high_near : H ⊆ QA i ∪ EA i := by
    intro v hv
    obtain ⟨hC,dv⟩ := mem_filter.mp hv
    have hX : v ∈ X := mem_filter.mpr ⟨cs hC,dv⟩
    by_cases iv : G.Adj i v
    · exact mem_union_left _ (mem_filter.mpr ⟨hX,iv⟩)
    rcases mem_insert.mp hC with rfl | hneigh
    · exact (iv ai.symm).elim
    · have ne : i ≠ v := by
        rintro rfl
        exact Finset.disjoint_left.mp sides.left_cut (xs hX) hi
      exact mem_union_right _ (mem_filter.mpr ⟨hX,exact_two hc ai.symm
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp hneigh).2) ne iv⟩)
  have nearCount := (card_le_card high_near).trans (card_union_le _ _)
  have evenDis : Disjoint (EA i) Z := by
    rw [Finset.disjoint_left]
    intro v hv hz
    exact Finset.disjoint_left.mp sides.apart (xs (mem_filter.mp hv).1) (sub hz)
  have quota := two_layer_budget G (cap i) (EA i) Z evenDis
    (fun _ hv => (mem_filter.mp hv).2) metric
  change (EA i).card + Z.card ≤ k at quota
  change Z.card ≤ (QA i).card+c+1
  omega
theorem residual_even_windows (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (C : Finset V) (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1)
    (contacts : ∀ i ∈ S \ C, ∃ a ∈ A, G.secondSmallestDegree ≤ G.degree a ∧ G.Adj a i)
    (privatePorts : ∀ a ∈ A, G.secondSmallestDegree ≤ G.degree a →
      (Graph189PortLabels.support G S a \ C).card ≤ 1)
    (Z : V → Finset V) (sub : ∀ i ∈ S \ C, Z i ⊆ B)
    (metric : ∀ i ∈ S \ C, ∀ y ∈ Z i, G.dist i y = 2) :
    (∑ i ∈ S \ C, (Z i).card) ≤ (A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card+
      (S \ C).card*(C.card+1) := by
  classical
  let X := A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
  let D := S \ C
  let QA (i : V) := X.filter (G.Adj i)
  have labels_unique (a : V) (ha : a ∈ X) {i j : V} (hi : i ∈ D) (hj : j ∈ D)
      (ai : G.Adj a i) (aj : G.Adj a j) : i = j :=
    card_le_one_iff.mp (privatePorts a (mem_filter.mp ha).1 (mem_filter.mp ha).2)
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hi).1,ai⟩,(mem_sdiff.mp hi).2⟩)
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hj).1,aj⟩,(mem_sdiff.mp hj).2⟩)
  have A_sum : ∑ i ∈ D, (QA i).card ≤ X.card := by
    have hdis : (D : Set V).PairwiseDisjoint QA := by
      intro i hi j hj hne
      change Disjoint (QA i) (QA j)
      rw [Finset.disjoint_left]
      intro a hai haj
      obtain ⟨ha,ia⟩ := mem_filter.mp hai
      exact hne (labels_unique a ha hi hj ia.symm (mem_filter.mp haj).2.symm)
    have hsub : D.biUnion QA ⊆ X := by
      intro a ha
      obtain ⟨i,_,hai⟩ := mem_biUnion.mp ha
      exact (mem_filter.mp hai).1
    rw [← card_biUnion hdis]
    exact card_le_card hsub
  have own_row (i : V) (hi : i ∈ D) : (Z i).card ≤ (QA i).card+C.card+1 := by
    obtain ⟨a,ha,hk,edge⟩ := contacts i hi
    exact own_anchor_window hc sides cap (mem_sdiff.mp hi).1 (mem_filter.mpr ⟨ha,hk⟩) edge
      (support_card_le (privatePorts a ha hk)) (Z i) (sub i hi) (metric i hi)
  calc
    ∑ i ∈ D, (Z i).card ≤ ∑ i ∈ D, ((QA i).card+(C.card+1)) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := own_row i hi
      omega
    _ = (∑ i ∈ D, (QA i).card) + D.card*(C.card+1) := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul]
    _ ≤ _ := Nat.add_le_add_right A_sum _
end Graph189PrivateQuota
end
-- Source module Graph189ResidualSingleton
section
namespace Graph189PrivateQuota
open Finset SimpleGraph
open scoped BigOperators
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} {G : SimpleGraph V} {A B S : Finset V}
private theorem private_distance (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    {C : Finset V} {x y i : V} (hx : x ∈ A) (hy : y ∈ B) (hmax : G.dist x y ≤ 4)
    (one : ∀ j ∈ S, j ∉ C → G.Adj x j → j = i)
    (nonport : ∀ j ∈ S, ¬G.Adj y j) (missCommon : ∀ j ∈ C, G.dist j y ≠ 2)
    (notTwo : G.dist i y ≠ 2) : Even (G.dist x y) := by
  classical
  by_contra hodd
  have noOne : G.dist x y ≠ 1 := fun h => sides.no_cross x hx y hy (dist_eq_one_iff_adj.mp h)
  have d3 : G.dist x y = 3 := by rw [Nat.even_iff] at hodd; omega
  obtain ⟨p,hp⟩ := (hc x y).exists_walk_length_eq_dist
  obtain ⟨j,hj,hmem⟩ := sides.meets hx hy p
  have lengths := congrArg SimpleGraph.Walk.length (Walk.take_spec p hmem)
  rw [Walk.length_append] at lengths
  have left := G.dist_le (p.takeUntil j hmem)
  have right := G.dist_le (p.dropUntil j hmem)
  have tri := hc.dist_triangle (u:=x) (v:=j) (w:=y)
  have xj0 : G.dist x j ≠ 0 := by
    intro h
    exact Finset.disjoint_left.mp sides.left_cut hx ((hc.dist_eq_zero_iff.mp h).symm ▸ hj)
  have jy0 : G.dist j y ≠ 0 := by
    intro h
    exact Finset.disjoint_left.mp sides.right_cut hy ((hc.dist_eq_zero_iff.mp h) ▸ hj)
  have jy1 : G.dist j y ≠ 1 := fun h => nonport j hj (dist_eq_one_iff_adj.mp h).symm
  have xj1 : G.dist x j = 1 := by omega
  have jy2 : G.dist j y = 2 := by omega
  have njC : j ∉ C := fun hjC => missCommon j hjC jy2
  have ji := one j hj njC (dist_eq_one_iff_adj.mp xj1)
  apply notTwo
  rw [←ji]
  omega
variable [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj]
theorem residual_singleton_quota (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (C : Finset V) (csub : C ⊆ S) (remain : (S \ C).Nonempty)
    (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1)
    (contacts : ∀ i ∈ S \ C, ∃ a ∈ A, G.secondSmallestDegree ≤ G.degree a ∧ G.Adj a i)
    (common : ∀ a ∈ A, G.secondSmallestDegree ≤ G.degree a → ∀ i ∈ C, G.Adj a i)
    (privatePorts : ∀ a ∈ A, G.secondSmallestDegree ≤ G.degree a →
      (Graph189PortLabels.support G S a \ C).card ≤ 1)
    (debit : ∀ a ∈ A,
      ((B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).filter
        (fun v => Even (G.dist a v))).card + S.card ≤
        G.secondSmallestDegree + (Graph189PortLabels.support G S a).card) :
    let X := A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
    let Y := B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
    let d : ℤ := (S \ C).card
    ((X.card : ℤ) + Y.card) * d ≤
      ((S.card : ℤ)*G.secondSmallestDegree - d*(d-1) + X.card + C.card + 1)*d + X.card := by
  classical
  let k := G.secondSmallestDegree
  let X := A.filter (fun v => k ≤ G.degree v)
  let Y := B.filter (fun v => k ≤ G.degree v)
  let D := S \ C
  let P := Y.filter (fun v => ∃ i ∈ S, G.Adj v i)
  let PC := P.filter (fun v => ∃ i ∈ C, G.Adj v i)
  let PD := P \ PC
  let N := Y \ P
  let GN := N.filter (fun v => ∀ i ∈ C, G.dist i v ≠ 2)
  let HN := N \ GN
  let QB (i : V) := PD.filter (G.Adj i)
  let Z (i : V) := GN.filter (fun v => G.dist i v = 2)
  let r := k+1-D.card
  have xs : X ⊆ A := filter_subset _ _
  have ys : Y ⊆ B := filter_subset _ _
  have ps : P ⊆ Y := filter_subset _ _
  have pcs : PC ⊆ P := filter_subset _ _
  have pds : PD ⊆ P := sdiff_subset
  have ns : N ⊆ Y := sdiff_subset
  have gs : GN ⊆ N := filter_subset _ _
  have dsum : D.card + C.card = S.card := card_sdiff_add_card_eq_card csub
  have nonport (y : V) (hy : y ∈ N) (i : V) (hi : i ∈ S) : ¬G.Adj y i := by
    intro h
    exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨ns hy,i,hi,h⟩)
  have labels_unique (a : V) (ha : a ∈ X) {i j : V} (hi : i ∈ D) (hj : j ∈ D)
      (ai : G.Adj a i) (aj : G.Adj a j) : i = j :=
    card_le_one_iff.mp (privatePorts a (xs ha) (mem_filter.mp ha).2)
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hi).1,ai⟩,(mem_sdiff.mp hi).2⟩)
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hj).1,aj⟩,(mem_sdiff.mp hj).2⟩)
  have support_size (a : V) (ha : a ∈ X) : (Graph189PortLabels.support G S a).card ≤ C.card+1 :=
    support_card_le (privatePorts a (xs ha) (mem_filter.mp ha).2)
  have degree_pair_bound (a : V) (ha : a ∈ X) (b : V) (hb : b ∈ Y) : G.dist a b ≤ 4 := by
    have c' (v : V) : G.distEven v ≤ 1+k := by simpa only [Nat.add_comm] using cap v
    have top := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u:=a) (v:=b)).trans
      (diameter_le_five hc c')
    have n5 : G.dist a b ≠ 5 := by
      intro eq
      rcases five_endpoints hc cap a b eq with h | h
      · exact (not_lt_of_ge (mem_filter.mp ha).2) h
      · exact (not_lt_of_ge (mem_filter.mp hb).2) h
    omega
  have representative (i : V) (hi : i ∈ D) : ∃ a ∈ X, G.Adj a i := by
    obtain ⟨a,ha,hk,edge⟩ := contacts i hi
    exact ⟨a,mem_filter.mpr ⟨ha,hk⟩,edge⟩
  have d_le : D.card ≤ k+1 := by
    obtain ⟨i,hi⟩ := remain
    obtain ⟨a,ha,_⟩ := representative i hi
    have hd := debit a (xs ha)
    have hp := support_size a ha
    omega
  have rEq : r + D.card = k+1 := Nat.sub_add_cancel d_le
  have opposite_row (i : V) (hi : i ∈ D) : (QB i).card ≤ r ∧
      PC.card + (QB i).card + GN.card ≤ r + (Z i).card := by
    obtain ⟨a,ha,ai⟩ := representative i hi
    let E := Y.filter (fun v => Even (G.dist a v))
    have hquota := debit a (xs ha)
    have hprivate := support_size a ha
    change E.card + S.card ≤ k + _ at hquota
    have Ecap : E.card ≤ r := by omega
    have sees (y : V) (hy : y ∈ Y) {j : V} (aj : G.Adj a j) (jy : G.Adj j y) : y ∈ E := by
      have ay : a ≠ y := by
        rintro rfl
        exact Finset.disjoint_left.mp sides.apart (xs ha) (ys hy)
      exact mem_filter.mpr ⟨hy,by simp [exact_two hc aj jy ay (sides.no_cross a (xs ha) y (ys hy))]⟩
    have common_even : PC ⊆ E := by
      intro y hy
      obtain ⟨hP,j,hj,edge⟩ := mem_filter.mp hy
      exact sees y (ps hP) (common a (xs ha) (mem_filter.mp ha).2 j hj) edge.symm
    have port_even : QB i ⊆ E := by
      intro y hy
      obtain ⟨hP,edge⟩ := mem_filter.mp hy
      exact sees y (ps (pds hP)) ai edge
    have nonport_even : GN \ Z i ⊆ E := by
      intro y hy
      obtain ⟨hg,notZ⟩ := mem_sdiff.mp hy
      obtain ⟨hn,ncommon⟩ := mem_filter.mp hg
      have hY := ns hn
      exact mem_filter.mpr ⟨hY,private_distance hc sides (xs ha) (ys hY)
        (degree_pair_bound a ha y hY) (fun j hj jn aj => labels_unique a ha (mem_sdiff.mpr ⟨hj,jn⟩) hi aj ai)
        (nonport y hn) ncommon (fun d => notZ (mem_filter.mpr ⟨hg,d⟩))⟩
    have dis1 : Disjoint PC (QB i) := by
      rw [Finset.disjoint_left]
      intro y hy hq
      exact (mem_sdiff.mp (mem_filter.mp hq).1).2 hy
    have dis2 : Disjoint (PC ∪ QB i) (GN \ Z i) := by
      rw [Finset.disjoint_left]
      intro y hy hn
      apply (mem_sdiff.mp (gs (mem_sdiff.mp hn).1)).2
      exact (mem_union.mp hy).elim (fun hc => pcs hc) (fun hq => pds (mem_filter.mp hq).1)
    have h := (card_le_card (union_subset (union_subset common_even port_even) nonport_even)).trans Ecap
    rw [card_union_of_disjoint dis2,card_union_of_disjoint dis1] at h
    have eq := card_sdiff_add_card_eq_card (filter_subset (fun v => G.dist i v = 2) GN)
    exact ⟨(card_le_card port_even).trans Ecap,by change (GN \ Z i).card + (Z i).card = GN.card at eq; omega⟩
  have ports : PD.card ≤ ∑ i ∈ D, (QB i).card := by
    have hsub : PD ⊆ D.biUnion QB := by
      intro y hy
      obtain ⟨hP,notC⟩ := mem_sdiff.mp hy
      obtain ⟨_,i,hi,edge⟩ := mem_filter.mp hP
      have ni : i ∉ C := fun hC => notC (mem_filter.mpr ⟨hP,i,hC,edge⟩)
      exact mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨hi,ni⟩,mem_filter.mpr ⟨hy,edge.symm⟩⟩
    exact (card_le_card hsub).trans card_biUnion_le
  have portsCap : PD.card ≤ D.card*r := ports.trans (by
    calc
      ∑ i ∈ D, (QB i).card ≤ ∑ _i ∈ D, r := Finset.sum_le_sum fun i hi => (opposite_row i hi).1
      _ = _ := by rw [Finset.sum_const,Nat.nsmul_eq_mul])
  have zSum : ∑ i ∈ D, (Z i).card ≤ X.card+D.card*(C.card+1) :=
    residual_even_windows hc sides C cap contacts privatePorts Z
      (fun _ _ y hy => ys (ns (gs (mem_filter.mp hy).1)))
      (fun _ _ _ hy => (mem_filter.mp hy).2)
  have rows : (∑ i ∈ D, (QB i).card) + D.card*(PC.card+GN.card) ≤
      D.card*r + ∑ i ∈ D, (Z i).card := by
    calc
      _ = ∑ i ∈ D, ((QB i).card+(PC.card+GN.card)) := by
        rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul]
      _ ≤ ∑ i ∈ D, (r+(Z i).card) := by
        apply Finset.sum_le_sum
        intro i hi
        have h := (opposite_row i hi).2
        omega
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul]
  have nearCommon : HN.card ≤ C.card*k := by
    let T (i : V) := HN.filter (fun v => G.dist i v = 2)
    have incl : HN ⊆ C.biUnion T := by
      intro y hy
      obtain ⟨hn,ng⟩ := mem_sdiff.mp hy
      have h : ∃ i ∈ C, G.dist i y = 2 := by
        by_contra hnone
        exact ng (mem_filter.mpr ⟨hn,fun i hi he => hnone ⟨i,hi,he⟩⟩)
      obtain ⟨i,hi,edge⟩ := h
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hy,edge⟩⟩
    have bound (i : V) : (T i).card ≤ k := by
      simpa using two_layer_budget G (cap i) (T i) ∅ (disjoint_empty_right _)
        (fun v hv => (mem_filter.mp hv).2) (by simp)
    calc
      HN.card ≤ (C.biUnion T).card := card_le_card incl
      _ ≤ ∑ i ∈ C, (T i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ C, k := Finset.sum_le_sum fun i _ => bound i
      _ = _ := by rw [Finset.sum_const,Nat.nsmul_eq_mul]
  have net : PD.card + D.card*(PC.card+GN.card) ≤ D.card*r + X.card+D.card*(C.card+1) := by omega
  have partP : PD.card + PC.card = P.card := card_sdiff_add_card_eq_card pcs
  have partN : HN.card + GN.card = N.card := card_sdiff_add_card_eq_card gs
  have partY : N.card + P.card = Y.card := card_sdiff_add_card_eq_card ps
  have splitting : PD.card + (PC.card+GN.card) + HN.card = Y.card := by omega
  have netI : (PD.card : ℤ) + (D.card : ℤ)*((PC.card : ℤ)+GN.card) ≤
      (D.card : ℤ)*r + X.card + (D.card : ℤ)*(C.card+1) := by exact_mod_cast net
  have pcI : (PD.card : ℤ) ≤ (D.card : ℤ)*r := by exact_mod_cast portsCap
  have hnI : (HN.card : ℤ) ≤ (C.card : ℤ)*k := by exact_mod_cast nearCommon
  have hsplitI : (PD.card : ℤ)+((PC.card : ℤ)+GN.card)+HN.card = Y.card := by exact_mod_cast splitting
  have hsP : (1:ℤ) ≤ D.card := by exact_mod_cast card_pos.mpr remain
  have extra := mul_le_mul_of_nonneg_right pcI (show 0 ≤ (D.card : ℤ)-1 by omega)
  have hcquota := mul_le_mul_of_nonneg_right hnI (show 0 ≤ (D.card : ℤ) by omega)
  have total := congrArg (fun v : ℤ => v*(D.card : ℤ)) hsplitI
  have rI : (r : ℤ)+(D.card : ℤ) = (k : ℤ)+1 := by exact_mod_cast rEq
  have dsumI : (D.card : ℤ)+(C.card : ℤ) = S.card := by exact_mod_cast dsum
  have re : (D.card : ℤ)*(r : ℤ)+(C.card : ℤ)*(k : ℤ) =
      (S.card : ℤ)*(k : ℤ) - (D.card : ℤ)*((D.card : ℤ)-1) := by
    nlinarith only [congrArg (fun q : ℤ => (D.card : ℤ)*q) rI,
      congrArg (fun q : ℤ => (k : ℤ)*q) dsumI]
  change ((X.card : ℤ)+Y.card)*D.card ≤
    ((S.card : ℤ)*k-(D.card : ℤ)*((D.card : ℤ)-1)+X.card+C.card+1)*D.card+X.card
  rw [← re]
  nlinarith only [netI,extra,hcquota,total]
theorem private_from_residual (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1)
    (contacts : ∀ i ∈ S, ∃ a ∈ A, G.secondSmallestDegree ≤ G.degree a ∧ G.Adj a i)
    (privatePorts : ∀ a ∈ A, G.secondSmallestDegree ≤ G.degree a →
      (Graph189PortLabels.support G S a).card ≤ 1)
    (debit : ∀ a ∈ A,
      ((B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).filter
        (fun v => Even (G.dist a v))).card + S.card ≤
        G.secondSmallestDegree + (Graph189PortLabels.support G S a).card) :
    let X := A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
    let Y := B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
    ((X.card : ℤ) + Y.card) * S.card ≤
      ((S.card : ℤ)*G.secondSmallestDegree - (S.card : ℤ)*((S.card : ℤ)-1) + X.card + 1)*S.card + X.card := by
  have Sne : S.Nonempty := by
    obtain ⟨a,ha⟩ := sides.left_nonempty
    obtain ⟨b,hb⟩ := sides.right_nonempty
    obtain ⟨p⟩ := hc a b
    obtain ⟨i,hi,_⟩ := sides.meets ha hb p
    exact ⟨i,hi⟩
  have h := residual_singleton_quota hc sides ∅ (empty_subset _)
    (by simpa using Sne) cap (fun i hi => contacts i (mem_sdiff.mp hi).1)
    (by simp) (by simpa using privatePorts) debit
  simpa using h
end Graph189PrivateQuota
end
-- Source module Graph189BoundaryDebit
section
open Finset SimpleGraph
namespace Graph189BoundaryDebit
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S Y : Finset V}
theorem even_quota (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {u : V | u ∉ T}).Connected)
    {k : ℕ} (cap : ∀ v, G.distEven v ≤ k+1) (sub : Y ⊆ B) {x : V} (hx : x ∈ A) :
    (Y.filter (fun v => Even (G.dist x v))).card + S.card ≤
      k + (Graph189PortLabels.support G S x).card := by
  classical
  let P := Graph189PortLabels.support G S x
  let regions := (univ.filter (fun y => Even (G.dist x y))).erase x
  let E := regions \ B
  let K := P ∪ E
  let W := A.filter (fun y => y = x ∨ G.Adj x y)
  have xw : x ∈ W := mem_filter.mpr ⟨hx,Or.inl rfl⟩
  have xk : x ∉ K := by
    intro h
    rcases mem_union.mp h with p | e
    · exact Finset.disjoint_left.mp sides.left_cut hx (mem_filter.mp p).1
    · exact (mem_erase.mp (mem_sdiff.mp e).1).1 rfl
  have b_free {b : V} (hb : b ∈ B) : b ∉ K := by
    intro h
    rcases mem_union.mp h with p | e
    · exact Finset.disjoint_left.mp sides.right_cut hb (mem_filter.mp p).1
    · exact (mem_sdiff.mp e).2 hb
  have exit {a b : V} (ha : a ∈ W) (hb : b ∉ W) (ab : G.Adj a b) : b ∈ K := by
    obtain ⟨aa,ax⟩ := mem_filter.mp ha
    have nb : b ∉ B := fun h => sides.no_cross a aa b h ab
    by_cases xb : G.Adj x b
    · rcases sides.cover b with ba | bb | bs
      · exact (hb (mem_filter.mpr ⟨ba,Or.inr xb⟩)).elim
      · exact (nb bb).elim
      · exact mem_union_left _ (mem_filter.mpr ⟨bs,xb⟩)
    · have ne : x ≠ b := fun eq => hb (eq ▸ xw)
      have xa : G.Adj x a := ax.resolve_left (fun e => xb (e ▸ ab))
      have two := hc.dist_triangle (u:=x) (v:=a) (w:=b)
      rw [dist_eq_one_iff_adj.mpr xa,dist_eq_one_iff_adj.mpr ab] at two
      have nz : G.dist x b ≠ 0 := fun eq => ne (hc.dist_eq_zero_iff.mp eq)
      have no : G.dist x b ≠ 1 := fun eq => xb (dist_eq_one_iff_adj.mp eq)
      have dist : G.dist x b = 2 := by omega
      have even : Even (G.dist x b) := by rw [dist]; decide
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne.symm,
        mem_filter.mpr ⟨mem_univ _,even⟩⟩,nb⟩)
  have minbound : S.card ≤ K.card := by
    by_contra! lt
    obtain ⟨b,hb⟩ := sides.right_nonempty
    have bw : b ∉ W := fun h => Finset.disjoint_left.mp sides.apart (mem_filter.mp h).1 hb
    let T : Set V := {v | v ∉ K}
    obtain ⟨walk⟩ := smaller K lt (⟨x,xk⟩ : T) (⟨b,b_free hb⟩ : T)
    obtain ⟨u,v,hu,hv,edge,_⟩ := Graph189CutSides.walk_exits (G := G.induce T)
      (fun v : T => v.val ∈ W) walk xw bw
    exact v.property (exit hu hv edge)
  let Z := Y.filter (fun v => Even (G.dist x v))
  have ez : Disjoint E Z := Finset.disjoint_left.mpr (fun _ a b =>
    (mem_sdiff.mp a).2 (sub (mem_filter.mp b).1))
  have inside : E ∪ Z ⊆ regions := by
    intro v h
    rcases mem_union.mp h with he | hz
    · exact (mem_sdiff.mp he).1
    · obtain ⟨vy,ev⟩ := mem_filter.mp hz
      have ne : v ≠ x := fun eq => Finset.disjoint_left.mp sides.apart hx (eq ▸ sub vy)
      exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,ev⟩⟩
  have ezcard := card_le_card inside
  rw [card_union_of_disjoint ez] at ezcard
  have ec := card_erase_of_mem (show x ∈ univ.filter (fun y => Even (G.dist x y)) by simp)
  have capx := cap x
  change (univ.filter (fun y => Even (G.dist x y))).card ≤ k+1 at capx
  have kc : K.card ≤ P.card + E.card := card_union_le _ _
  change Z.card + S.card ≤ k + P.card
  change regions.card = _ at ec
  omega
end Graph189BoundaryDebit
end
-- Source module Graph189MinimumQuotas
section
namespace Graph189MinimumQuotas
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {A B S : Finset V}
theorem high_population_lower (sides : Graph189CutSides.CutSides G A B S) :
    (Fintype.card V : ℤ) - S.card - 1 ≤
      ((A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card : ℤ) +
      ((B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card : ℤ) := by
  classical
  let X := A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
  let Y := B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
  let L := univ.filter (fun v => ¬G.secondSmallestDegree ≤ G.degree v)
  have small : L.card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    by_contra hne
    exact (OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) u v hne).elim
      (mem_filter.mp hu).2 (mem_filter.mp hv).2
  have cover : univ ⊆ ((X ∪ Y) ∪ S) ∪ L := by
    intro v hv
    by_cases high : G.secondSmallestDegree ≤ G.degree v
    · apply mem_union_left
      rcases sides.cover v with h|h|h
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,high⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,high⟩))
      · exact mem_union_right _ h
    · exact mem_union_right _ (mem_filter.mpr ⟨hv,high⟩)
  have h := card_le_card cover
  rw [card_univ] at h
  have h₁ := card_union_le X Y
  have h₂ := card_union_le (X ∪ Y) S
  have h₃ := card_union_le ((X ∪ Y) ∪ S) L
  have full : Fintype.card V ≤ X.card+Y.card+S.card+1 := by omega
  have fullI : (Fintype.card V : ℤ) ≤ X.card+Y.card+S.card+1 := by exact_mod_cast full
  change _ ≤ (X.card : ℤ)+Y.card
  omega
end Graph189MinimumQuotas
end
-- Source module Graph189CrossPort
section
open SimpleGraph Finset
namespace Graph189CrossPort
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
theorem pair_bound (hc : G.Connected) (A B S : Finset V)
    (separate : Disjoint A B) (source : Disjoint A S) (target : Disjoint B S)
    (diam : ∀ x ∈ A, ∀ y ∈ B, G.dist x y ≤ 4)
    (through : ∀ x ∈ A, ∀ y ∈ B, ∃ i ∈ S, G.dist x y = G.dist x i + G.dist i y)
    (k : ℕ) (cap : ∀ u, G.distEven u ≤ k+1) :
    A.card * B.card ≤ A.card * k + ∑ i ∈ S,
      ((A.filter (fun x => G.dist x i = 1)).card * (B.filter (fun y => G.dist i y = 2)).card +
       (A.filter (fun x => G.dist x i = 2)).card * (B.filter (fun y => G.dist i y = 1)).card) := by
  classical
  let EvenRow (x : V) := B.filter (fun y => Even (G.dist x y))
  let Cross (i : V) :=
    (A.filter (fun x => G.dist x i = 1) ×ˢ B.filter (fun y => G.dist i y = 2)) ∪
    (A.filter (fun x => G.dist x i = 2) ×ˢ B.filter (fun y => G.dist i y = 1))
  have even_count (x : V) (hx : x ∈ A) : (EvenRow x).card ≤ k := by
    let E := Finset.univ.filter (fun y => Even (G.dist x y))
    have inE : x ∈ E := by simp [E]
    have hcap := cap x
    change E.card ≤ k+1 at hcap
    have sub : EvenRow x ⊆ E.erase x := by
      intro y hy
      obtain ⟨hyB, h⟩ := Finset.mem_filter.mp hy
      refine Finset.mem_erase.mpr ⟨?_, mem_filter.mpr ⟨mem_univ _, h⟩⟩
      rintro rfl
      exact Finset.disjoint_left.mp separate hx hyB
    have hle := card_le_card sub
    rw [card_erase_of_mem inE] at hle
    omega
  have covered : A ×ˢ B ⊆ (A.biUnion (fun x => {x} ×ˢ EvenRow x)) ∪ S.biUnion Cross := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    by_cases parity : Even (G.dist x y)
    · apply mem_union_left
      exact mem_biUnion.mpr ⟨x,hx,mem_product.mpr ⟨mem_singleton_self _,mem_filter.mpr ⟨hy,parity⟩⟩⟩
    · obtain ⟨i,hi,route⟩ := through x hx y hy
      have left : G.dist x i ≠ 0 := fun eq => Finset.disjoint_left.mp source hx ((hc.dist_eq_zero_iff.mp eq).symm ▸ hi)
      have right : G.dist i y ≠ 0 := fun eq => Finset.disjoint_left.mp target hy ((hc.dist_eq_zero_iff.mp eq) ▸ hi)
      have hd := diam x hx y hy
      rw [Nat.even_iff] at parity
      have alternatives : (G.dist x i = 1 ∧ G.dist i y = 2) ∨
          (G.dist x i = 2 ∧ G.dist i y = 1) := by omega
      apply mem_union_right
      refine mem_biUnion.mpr ⟨i,hi,?_⟩
      rcases alternatives with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨hx,h₁⟩, mem_filter.mpr ⟨hy,h₂⟩⟩)
      · exact mem_union_right _ (mem_product.mpr ⟨mem_filter.mpr ⟨hx,h₁⟩, mem_filter.mpr ⟨hy,h₂⟩⟩)
  rw [← card_product]
  apply le_trans (card_le_card covered)
  apply le_trans (card_union_le _ _)
  apply Nat.add_le_add
  · apply le_trans card_biUnion_le
    calc (∑ x ∈ A, (({x} : Finset V) ×ˢ EvenRow x).card)
        ≤ ∑ _ ∈ A, k := by
          apply Finset.sum_le_sum
          intro x hx
          simpa using even_count x hx
      _ = A.card * k := by simp
  · apply le_trans card_biUnion_le
    apply Finset.sum_le_sum
    intro i hi
    simpa only [Cross, card_product] using
      (card_union_le
        (A.filter (fun x => G.dist x i = 1) ×ˢ B.filter (fun y => G.dist i y = 2))
        (A.filter (fun x => G.dist x i = 2) ×ˢ B.filter (fun y => G.dist i y = 1)))
end Graph189CrossPort
end
-- Source module Graph189CrossOrder
section
open SimpleGraph Finset
namespace Graph189CrossPort
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
theorem cut_product (hc : G.Connected) (A B S : Finset V)
    (separate : Disjoint A B) (source : Disjoint A S) (target : Disjoint B S)
    (diam : ∀ x ∈ A, ∀ y ∈ B, G.dist x y ≤ 4)
    (cut : ∀ x ∈ A, ∀ y ∈ B, ∀ p : G.Walk x y, ∃ i ∈ S, i ∈ p.support)
    (wa : ∀ i ∈ S, ∃ w, G.Adj w i ∧ w ∉ A ∧ ∀ v ∈ A, ¬G.Adj w v)
    (wb : ∀ i ∈ S, ∃ w, G.Adj w i ∧ w ∉ B ∧ ∀ v ∈ B, ¬G.Adj w v)
    (k : ℕ) (cap : ∀ u, G.distEven u ≤ k+1) :
    A.card * B.card ≤ A.card * k + S.card * (k*k) := by
  classical
  let E (w : V) := (univ.filter (fun v => Even (G.dist w v))).erase w
  have quota (w : V) : (E w).card ≤ k := by
    have mem : w ∈ univ.filter (fun v => Even (G.dist w v)) := by simp
    have h := cap w
    change (univ.filter (fun v => Even (G.dist w v))).card ≤ k+1 at h
    unfold E
    rw [card_erase_of_mem mem]
    omega
  have pairQuota (i : V) (T : Finset V)
      (witness : ∃ w, G.Adj w i ∧ w ∉ T ∧ ∀ v ∈ T, ¬G.Adj w v) :
      (T.filter (fun v => G.dist i v = 1)).card ≤ k := by
    obtain ⟨w,hwi,hw,hn⟩ := witness
    apply (card_le_card (t := E w) ?_).trans (quota w)
    intro v hv
    obtain ⟨hm,hiv⟩ := mem_filter.mp hv
    have bound := hc.dist_triangle (u:=w) (v:=i) (w:=v)
    rw [dist_eq_one_iff_adj.mpr hwi, hiv] at bound
    have distinct : v ≠ w := fun e => hw (e ▸ hm)
    have nz : G.dist w v ≠ 0 := fun e => distinct (hc.dist_eq_zero_iff.mp e).symm
    have noedge : G.dist w v ≠ 1 := fun e => hn v hm (dist_eq_one_iff_adj.mp e)
    have hd : G.dist w v = 2 := by omega
    exact mem_erase.mpr ⟨distinct, mem_filter.mpr ⟨mem_univ _, by simp [hd]⟩⟩
  have through (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ B) :
      ∃ i ∈ S, G.dist x y = G.dist x i + G.dist i y := by
    obtain ⟨p,hp⟩ := (hc x y).exists_walk_length_eq_dist
    obtain ⟨i,hi,hm⟩ := cut x hx y hy p
    refine ⟨i,hi,?_⟩
    have eq := congrArg SimpleGraph.Walk.length (Walk.take_spec p hm)
    rw [Walk.length_append] at eq
    have h₁ := G.dist_le (p.takeUntil i hm)
    have h₂ := G.dist_le (p.dropUntil i hm)
    have h₃ := hc.dist_triangle (u:=x) (v:=i) (w:=y)
    omega
  apply (pair_bound hc A B S separate source target diam through k cap).trans
  apply Nat.add_le_add_left
  calc _ ≤ ∑ _ ∈ S, k*k := by
          apply Finset.sum_le_sum
          intro i hi
          let U := A.filter (fun x => G.dist x i = 2)
          let W := B.filter (fun y => G.dist i y = 2)
          have dis : Disjoint U W :=
            separate.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          have both : U.card+W.card ≤ k := by
            rw [← card_union_of_disjoint dis]
            apply (card_le_card (t := E i) ?_).trans (quota i)
            intro z hz
            rcases mem_union.mp hz with a | b
            · obtain ⟨hzA,h⟩ := mem_filter.mp a
              have hd : G.dist i z = 2 := dist_comm.trans h
              have hne : z ≠ i := fun e => disjoint_left.mp source (e ▸ hzA) hi
              exact mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_univ _, by simp [hd]⟩⟩
            · obtain ⟨hzB,h⟩ := mem_filter.mp b
              have hne : z ≠ i := fun e => disjoint_left.mp target (e ▸ hzB) hi
              exact mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_univ _, by simp [h]⟩⟩
          have a₁ : (A.filter (fun x => G.dist x i = 1)).card ≤ k := by
            simpa only [dist_comm (u:=i)] using pairQuota i A (wa i hi)
          have b₁ := pairQuota i B (wb i hi)
          calc _ ≤ k * W.card + U.card * k :=
                  Nat.add_le_add (Nat.mul_le_mul_right _ a₁) (Nat.mul_le_mul_left _ b₁)
               _ = (U.card + W.card)*k := by rw [Nat.add_mul, Nat.mul_comm k W.card, Nat.add_comm]
               _ ≤ k*k := Nat.mul_le_mul_right k both
       _ = _ := by simp
end Graph189CrossPort
end
-- Source module Graph189HighPredecessor
section
open Finset SimpleGraph
namespace Graph189HighPredecessor
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem common_lower {a b z : V} (hab : a ≠ b) (hna : ¬ G.Adj a b)
    (hza : G.Adj z a) (hzb : G.Adj z b) {k : ℕ}
    (cap : G.distEven z ≤ k+1) :
    G.degree a + G.degree b + 1 ≤ G.degree z + k +
      (G.neighborFinset a ∩ G.neighborFinset b).card := by
  classical
  let U := G.neighborFinset a ∪ G.neighborFinset b
  let E := univ.filter (fun v => Even (G.dist z v))
  have inside {v u : V} (hzu : G.Adj z u) (huv : G.Adj u v) :
      v ∈ G.neighborFinset z ∪ E := by
    by_cases hzv : G.Adj z v
    · exact mem_union_left _ ((G.mem_neighborFinset z v).mpr hzv)
    apply mem_union_right
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    by_cases he : z = v
    · subst v; simp
    let path : G.Walk z v := .cons hzu (.cons huv .nil)
    have hlo := path.reachable.one_lt_dist_of_ne_of_not_adj he hzv
    have hhi : G.dist z v ≤ 2 := G.dist_le path
    have : G.dist z v = 2 := by omega
    simp [this]
  have cover : insert a (insert b U) ⊆ G.neighborFinset z ∪ E := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact mem_union_left _ ((G.mem_neighborFinset _ _).mpr hza)
    rcases mem_insert.mp hv with rfl | hv
    · exact mem_union_left _ ((G.mem_neighborFinset _ _).mpr hzb)
    rcases mem_union.mp hv with hv | hv
    · exact inside hza ((G.mem_neighborFinset _ _).mp hv)
    · exact inside hzb ((G.mem_neighborFinset _ _).mp hv)
  have ha : a ∉ U := by
    intro hv
    rcases mem_union.mp hv with hv | hv
    · exact G.loopless.irrefl a ((G.mem_neighborFinset _ _).mp hv)
    · exact hna ((G.mem_neighborFinset _ _).mp hv).symm
  have hb : b ∉ U := by simp [U, hna]
  have ha' : a ∉ insert b U := by simp [hab,ha]
  have hsize := (card_le_card cover).trans (card_union_le (G.neighborFinset z) E)
  rw [card_insert_of_notMem ha',card_insert_of_notMem hb,G.card_neighborFinset_eq_degree] at hsize
  have he : E.card ≤ k+1 := cap
  have hu := card_union_add_card_inter (G.neighborFinset a) (G.neighborFinset b)
  rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree] at hu
  change U.card + _ = _ at hu
  omega
theorem another_common {a b z : V} (hab : a ≠ b) (hna : ¬ G.Adj a b)
    (hza : G.Adj z a) (hzb : G.Adj z b) {k : ℕ}
    (cap : G.distEven z ≤ k+1) (ha : k ≤ G.degree a) (hb : k ≤ G.degree b)
    (hz : G.degree z < k) :
    ∃ w ≠ z, G.Adj a w ∧ G.Adj b w := by
  classical
  have count := common_lower hab hna hza hzb cap
  by_contra! bad
  have only : G.neighborFinset a ∩ G.neighborFinset b ⊆ {z} := by
    intro w hw
    obtain ⟨wa,wb⟩ := mem_inter.mp hw
    apply mem_singleton.mpr
    by_contra ne
    exact bad w ne ((G.mem_neighborFinset _ _).mp wa) ((G.mem_neighborFinset _ _).mp wb)
  have hle := card_le_card only
  rw [card_singleton] at hle
  omega
end Graph189HighPredecessor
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
namespace CutSides
variable {A B S : Finset V} (sides : CutSides G A B S)
include sides
variable [Nontrivial V] [DecidableRel G.Adj]
theorem high_product (hc : G.Connected)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {u : V | u ∉ T}).Connected)
    (cap : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree) :
    (A.filter (fun x => G.secondSmallestDegree ≤ G.degree x)).card *
      (B.filter (fun x => G.secondSmallestDegree ≤ G.degree x)).card ≤
    (A.filter (fun x => G.secondSmallestDegree ≤ G.degree x)).card * G.secondSmallestDegree +
      S.card * (G.secondSmallestDegree * G.secondSmallestDegree) := by
  classical
  let H (v : V) := G.secondSmallestDegree ≤ G.degree v
  let X := A.filter H
  let Y := B.filter H
  have left : X ⊆ A := filter_subset _ _
  have right : Y ⊆ B := filter_subset _ _
  have cap' (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    simpa only [Nat.add_comm 1] using cap v
  apply Graph189CrossPort.cut_product hc X Y S (sides.apart.mono left right)
    (sides.left_cut.mono_left left) (sides.right_cut.mono_left right) _ _ _ _ _ cap'
  · intro x hx y hy
    have upper := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u := x) (v := y)).trans
      (diameter_le_five hc cap)
    have notfive : G.dist x y ≠ 5 := by
      intro d
      rcases five_endpoints hc cap' x y d with h | h
      · exact (not_lt_of_ge (mem_filter.mp hx).2) h
      · exact (not_lt_of_ge (mem_filter.mp hy).2) h
    omega
  · exact fun _ hx _ hy p => sides.meets (left hx) (right hy) p
  · intro i hi
    obtain ⟨b,hb,e⟩ := (sides.contacts_of_minimum smaller hi).2
    exact ⟨b,e,fun h => disjoint_left.mp sides.apart (left h) hb,
      fun x hx ex => sides.no_cross x (left hx) b hb ex.symm⟩
  · intro i hi
    obtain ⟨a,ha,e⟩ := (sides.contacts_of_minimum smaller hi).1
    exact ⟨a,e,fun h => disjoint_left.mp sides.apart ha (right h),
      fun y hy => sides.no_cross a ha y (right hy)⟩
end CutSides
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
-- Source module Graph189PositiveEvenCut
section
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189PositiveEvenCut
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
noncomputable def evenOthers (G : SimpleGraph V) (x : V) : Finset V := by
  classical
  exact (univ.filter (fun y => Even (G.dist x y))).erase x
theorem mem_even_others {x y : V} (ne : y≠x) (parity : Even (G.dist x y)) :
    y∈evenOthers G x := by
  classical
  exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,parity⟩⟩
theorem even_others_card {x : V} {k : ℕ} (cap : G.distEven x ≤ k+1) : (evenOthers G x).card ≤ k := by
  classical
  have self : x∈univ.filter (fun y => Even (G.dist x y)) := by simp
  change ((univ.filter (fun y => Even (G.dist x y))).erase x).card ≤ k
  rw [card_erase_of_mem self]
  change (univ.filter (fun y => Even (G.dist x y))).card ≤ k+1 at cap
  omega
end Graph189PositiveEvenCut
end
-- Source module Graph189ThreePrivateDensity
section
namespace Graph189ThreePrivateDensity
open Graph189PrivateQuota Graph189PositiveEvenCut
open Finset SimpleGraph
open scoped BigOperators
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} {G : SimpleGraph V} {A B S : Finset V}
private theorem private_distance (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    {x y i : V} (hx : x ∈ A) (hy : y ∈ B) (hmax : G.dist x y ≤ 4)
    (one : ∀ j ∈ S, G.Adj x j → j = i)
    (nonport : ∀ j ∈ S, ¬G.Adj y j) (notTwo : G.dist i y ≠ 2) : Even (G.dist x y) := by
  classical
  by_contra hodd
  have noOne : G.dist x y ≠ 1 := fun h => sides.no_cross x hx y hy (dist_eq_one_iff_adj.mp h)
  have d3 : G.dist x y = 3 := by rw [Nat.even_iff] at hodd; omega
  obtain ⟨p,hp⟩ := (hc x y).exists_walk_length_eq_dist
  obtain ⟨j,hj,hmem⟩ := sides.meets hx hy p
  have lengths := congrArg SimpleGraph.Walk.length (Walk.take_spec p hmem)
  rw [Walk.length_append] at lengths
  have left := G.dist_le (p.takeUntil j hmem)
  have right := G.dist_le (p.dropUntil j hmem)
  have tri := hc.dist_triangle (u:=x) (v:=j) (w:=y)
  have xj0 : G.dist x j ≠ 0 := by
    intro h
    exact Finset.disjoint_left.mp sides.left_cut hx ((hc.dist_eq_zero_iff.mp h).symm ▸ hj)
  have jy0 : G.dist j y ≠ 0 := by
    intro h
    exact Finset.disjoint_left.mp sides.right_cut hy ((hc.dist_eq_zero_iff.mp h) ▸ hj)
  have jy1 : G.dist j y ≠ 1 := fun h => nonport j hj (dist_eq_one_iff_adj.mp h).symm
  have xj1 : G.dist x j = 1 := by omega
  have ji := one j hj (dist_eq_one_iff_adj.mp xj1)
  apply notTwo
  rw [←ji]
  omega
variable [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj]
theorem quota (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1)
    (contacts : ∀ i ∈ S, ∃ a ∈ A, G.secondSmallestDegree ≤ G.degree a ∧ G.Adj a i)
    (privatePorts : ∀ a ∈ A, G.secondSmallestDegree ≤ G.degree a →
      (Graph189PortLabels.support G S a).card ≤ 1)
    (debit : ∀ a ∈ A,
      ((B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).filter
        (fun v => Even (G.dist a v))).card + S.card ≤
        G.secondSmallestDegree + (Graph189PortLabels.support G S a).card)
    (three : S.card=3)
    (depth : ∀ {a u : V}, a∈A → G.secondSmallestDegree ≤ G.degree a → u∈A →
      G.secondSmallestDegree ≤ G.degree u → a≠u → ¬G.Adj a u → G.dist a u=2) :
    2*(A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card+
      3*(B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card+12 ≤ 12*G.secondSmallestDegree := by
  classical
  let k := G.secondSmallestDegree
  let X := A.filter (fun v => k ≤ G.degree v)
  let Y := B.filter (fun v => k ≤ G.degree v)
  let P := Y.filter (fun v => ∃ i ∈ S, G.Adj v i)
  let N := Y \ P
  let QA (i : V) := X.filter (G.Adj i)
  let QB (i : V) := Y.filter (G.Adj i)
  let Z (i : V) := N.filter (fun v => G.dist i v = 2)
  let EA (i : V) := X.filter (fun v => G.dist i v = 2)
  let T (a : V) := X.filter (fun u => u=a ∨ G.Adj a u)
  let r := k+1-S.card
  have xs : X ⊆ A := filter_subset _ _
  have ys : Y ⊆ B := filter_subset _ _
  have ps : P ⊆ Y := filter_subset _ _
  have ns : N ⊆ Y := sdiff_subset
  have Sne : S.Nonempty := by
    obtain ⟨a,ha⟩ := sides.left_nonempty
    obtain ⟨b,hb⟩ := sides.right_nonempty
    obtain ⟨p⟩ := hc a b
    obtain ⟨i,hi,_⟩ := sides.meets ha hb p
    exact ⟨i,hi⟩
  have nonport (y : V) (hy : y ∈ N) (i : V) (hi : i ∈ S) : ¬G.Adj y i := by
    intro h
    exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨ns hy,i,hi,h⟩)
  have labels_unique (a : V) (ha : a ∈ X) {i j : V} (hi : i ∈ S) (hj : j ∈ S)
      (ai : G.Adj a i) (aj : G.Adj a j) : i = j :=
    card_le_one_iff.mp (privatePorts a (xs ha) (mem_filter.mp ha).2)
      (mem_filter.mpr ⟨hi,ai⟩) (mem_filter.mpr ⟨hj,aj⟩)
  have degree_pair_bound (a : V) (ha : a ∈ X) (b : V) (hb : b ∈ Y) : G.dist a b ≤ 4 := by
    have c' (v : V) : G.distEven v ≤ 1+k := by simpa only [k,Nat.add_comm 1] using cap v
    have top := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u:=a) (v:=b)).trans
      (diameter_le_five hc c')
    have n5 : G.dist a b ≠ 5 := by
      intro eq
      rcases five_endpoints hc cap a b eq with h | h
      · exact (not_lt_of_ge (mem_filter.mp ha).2) h
      · exact (not_lt_of_ge (mem_filter.mp hb).2) h
    omega
  have representative (i : V) (hi : i ∈ S) : ∃ a ∈ X, G.Adj a i := by
    obtain ⟨a,ha,hk,edge⟩ := contacts i hi
    exact ⟨a,mem_filter.mpr ⟨ha,hk⟩,edge⟩
  have s_le : S.card ≤ k+1 := by
    obtain ⟨i,hi⟩ := Sne
    obtain ⟨a,ha,_⟩ := representative i hi
    have hd := debit a (xs ha)
    have hp := privatePorts a (xs ha) (mem_filter.mp ha).2
    change _ + S.card ≤ k + _ at hd
    omega
  have rEq : r + S.card = k+1 := Nat.sub_add_cancel s_le
  have qBport (i : V) (hi : i ∈ S) : QB i ⊆ P := by
    intro y hy
    obtain ⟨hY,edge⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hY,i,hi,edge.symm⟩
  have opposite_row (i : V) (hi : i ∈ S) : (QB i).card ≤ r ∧
      (QB i).card + N.card + X.card ≤ 2*k+(QA i).card := by
    obtain ⟨a,ha,ai⟩ := representative i hi
    let E := Y.filter (fun v => Even (G.dist a v))
    have hquota := debit a (xs ha)
    have hprivate := privatePorts a (xs ha) (mem_filter.mp ha).2
    change E.card + S.card ≤ k + _ at hquota
    have Ecap : E.card ≤ r := by omega
    have port_even : QB i ⊆ E := by
      intro y hy
      obtain ⟨hY,edge⟩ := mem_filter.mp hy
      have ay : a ≠ y := by
        rintro rfl
        exact Finset.disjoint_left.mp sides.apart (xs ha) (ys hY)
      exact mem_filter.mpr ⟨hY,by simp [exact_two hc ai edge ay (sides.no_cross a (xs ha) y (ys hY))]⟩
    have nonport_even : N \ Z i ⊆ E := by
      intro y hy
      obtain ⟨hn,notZ⟩ := mem_sdiff.mp hy
      have hY := ns hn
      exact mem_filter.mpr ⟨hY,private_distance hc sides (xs ha) (ys hY)
        (degree_pair_bound a ha y hY) (fun j hj aj => labels_unique a ha hj hi aj ai)
        (nonport y hn) (fun d => notZ (mem_filter.mpr ⟨hn,d⟩))⟩
    have dis : Disjoint (QB i) (N \ Z i) := by
      rw [Finset.disjoint_left]
      intro y hy hn
      exact (mem_sdiff.mp (mem_sdiff.mp hn).1).2 (qBport i hi hy)
    have cross := card_le_card (union_subset port_even nonport_even)
    rw [card_union_of_disjoint dis] at cross
    have eq := card_sdiff_add_card_eq_card (filter_subset (fun v => G.dist i v = 2) N)
    change (N \ Z i).card+(Z i).card=N.card at eq
    have tsplit := card_sdiff_add_card_eq_card (show T a⊆X from filter_subset _ _)
    have nonnear : X \ T a ⊆ evenOthers G a := by
      intro u hu
      obtain ⟨ux,absent⟩ := mem_sdiff.mp hu
      have outside : ¬(u=a ∨ G.Adj a u) := fun h => absent (mem_filter.mpr ⟨ux,h⟩)
      have ne : u≠a := fun h => outside (Or.inl h)
      have no : ¬G.Adj a u := fun h => outside (Or.inr h)
      have hd := depth (xs ha) (mem_filter.mp ha).2 (xs ux) (mem_filter.mp ux).2 ne.symm no
      exact mem_even_others ne (by simp [hd])
    have evrow : E⊆evenOthers G a := by
      intro v hv
      have ne : v≠a := fun e => Finset.disjoint_left.mp sides.apart (xs ha) (e ▸ ys (mem_filter.mp hv).1)
      exact mem_even_others ne (mem_filter.mp hv).2
    have disA : Disjoint (X \ T a) E :=
      sides.apart.mono (sdiff_subset.trans xs) ((filter_subset _ _).trans ys)
    have allEven := (card_le_card (union_subset nonnear evrow)).trans (even_others_card (cap a))
    rw [card_union_of_disjoint disA] at allEven
    have tnear : T a⊆QA i ∪ EA i := by
      intro u hu
      obtain ⟨huX,close⟩ := mem_filter.mp hu
      by_cases edge : G.Adj i u
      · exact mem_union_left _ (mem_filter.mpr ⟨huX,edge⟩)
      rcases close with eq | au
      · exact (edge (eq ▸ ai.symm)).elim
      have ne : i≠u := fun eq => disjoint_left.mp sides.left_cut (xs huX) (eq ▸ hi)
      exact mem_union_right _ (mem_filter.mpr ⟨huX,exact_two hc ai.symm au ne edge⟩)
    have counts := (card_le_card tnear).trans (card_union_le _ _)
    have ez : Disjoint (EA i) (Z i) := sides.apart.mono
      ((filter_subset _ _).trans xs) ((filter_subset _ _).trans (ns.trans ys))
    have quota := two_layer_budget G (cap i) (EA i) (Z i) ez
      (fun _ hv => (mem_filter.mp hv).2) (fun _ hz => (mem_filter.mp hz).2)
    exact ⟨(card_le_card port_even).trans Ecap,by omega⟩
  have A_sum : ∑ i ∈ S, (QA i).card ≤ X.card := by
    have hdis : (S : Set V).PairwiseDisjoint QA := by
      intro i hi j hj hne
      change Disjoint (QA i) (QA j)
      rw [Finset.disjoint_left]
      intro a hai haj
      obtain ⟨ha,ia⟩ := mem_filter.mp hai
      exact hne (labels_unique a ha hi hj ia.symm (mem_filter.mp haj).2.symm)
    have hsub : S.biUnion QA ⊆ X := by
      intro a ha
      obtain ⟨i,_,hai⟩ := mem_biUnion.mp ha
      exact (mem_filter.mp hai).1
    rw [← card_biUnion hdis]
    exact card_le_card hsub
  have ports : P.card ≤ ∑ i ∈ S, (QB i).card := by
    have hsub : P ⊆ S.biUnion QB := by
      intro y hy
      obtain ⟨hY,i,hi,edge⟩ := mem_filter.mp hy
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hY,edge.symm⟩⟩
    exact (card_le_card hsub).trans card_biUnion_le
  have portsCap : P.card ≤ S.card*r := ports.trans (by
    calc
      ∑ i ∈ S, (QB i).card ≤ ∑ _i ∈ S, r := Finset.sum_le_sum fun i hi => (opposite_row i hi).1
      _ = _ := by rw [Finset.sum_const,Nat.nsmul_eq_mul])
  have rows : (∑ i∈S,(QB i).card)+S.card*(N.card+X.card) ≤ S.card*(2*k)+∑ i∈S,(QA i).card := by
    calc
      _ = ∑ i∈S,((QB i).card+(N.card+X.card)) := by simp [Finset.sum_add_distrib]
      _ ≤ ∑ i∈S,(2*k+(QA i).card) := Finset.sum_le_sum fun i hi => by
        have h := (opposite_row i hi).2
        omega
      _ = _ := by simp [Finset.sum_add_distrib]
  have part := card_sdiff_add_card_eq_card ps
  change N.card+P.card=Y.card at part
  rw [three] at rows portsCap rEq
  change 2*X.card+3*Y.card+12≤12*k
  omega
private theorem dense_depth (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (small : A.card<2*G.secondSmallestDegree)
    (privatePorts : ∀ a∈A, G.secondSmallestDegree ≤ G.degree a →
      (Graph189PortLabels.support G S a).card≤1) {a v : V}
    (aa : a∈A) (ah : G.secondSmallestDegree ≤ G.degree a)
    (va : v∈A) (vh : G.secondSmallestDegree ≤ G.degree v)
    (ne : a≠v) (no : ¬G.Adj a v) : G.dist a v=2 := by
  classical
  let U (w : V) := A ∩ G.neighborFinset w
  have internal (w : V) (m : w∈A) (h : G.secondSmallestDegree ≤ G.degree w) :
      G.secondSmallestDegree≤(U w).card+1 := by
    have sub : G.neighborFinset w⊆U w ∪ Graph189PortLabels.support G S w := by
      intro u hu
      have wu := (G.mem_neighborFinset w u).mp hu
      rcases cut.cover u with ua | ub | us
      · exact mem_union_left _ (mem_inter.mpr ⟨ua,hu⟩)
      · exact (cut.no_cross w m u ub wu).elim
      · exact mem_union_right _ (mem_filter.mpr ⟨us,wu⟩)
    have size := (card_le_card sub).trans (card_union_le _ _)
    rw [G.card_neighborFinset_eq_degree] at size
    have labels := privatePorts w m h
    omega
  have manyA := internal a aa ah
  have manyV := internal v va vh
  by_cases overlap : (U a ∩ U v).Nonempty
  · obtain ⟨w,hw⟩ := overlap
    exact Graph189PrivateQuota.exact_two hc
      ((G.mem_neighborFinset a w).mp (mem_inter.mp (mem_inter.mp hw).1).2)
      ((G.mem_neighborFinset v w).mp (mem_inter.mp (mem_inter.mp hw).2).2).symm ne no
  have both : Disjoint (U a) (U v) :=
    disjoint_left.mpr fun _ ha hv => overlap ⟨_,mem_inter.mpr ⟨ha,hv⟩⟩
  have card := card_union_of_disjoint both
  have av : a∉U a ∪ U v := by
    intro ha
    rcases mem_union.mp ha with ha | ha
    · exact G.loopless.irrefl a ((G.mem_neighborFinset a a).mp (mem_inter.mp ha).2)
    · exact no ((G.mem_neighborFinset v a).mp (mem_inter.mp ha).2).symm
  have vv : v∉U a ∪ U v := by
    intro hv
    rcases mem_union.mp hv with hv | hv
    · exact no ((G.mem_neighborFinset a v).mp (mem_inter.mp hv).2)
    · exact G.loopless.irrefl v ((G.mem_neighborFinset v v).mp (mem_inter.mp hv).2)
  have incl : insert a (insert v (U a∪U v))⊆A :=
    insert_subset aa (insert_subset va (union_subset inter_subset_left inter_subset_left))
  have count := card_le_card incl
  rw [card_insert_of_notMem (fun h => (mem_insert.mp h).elim ne av),card_insert_of_notMem vv,card] at count
  omega
theorem dense_private_quota (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {v : V | v∉T}).Connected)
    (three : S.card=3) (small : A.card<2*G.secondSmallestDegree)
    (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1)
    (contacts : ∀ i∈S, ∃ a∈A, G.secondSmallestDegree ≤ G.degree a ∧ G.Adj a i)
    (privatePorts : ∀ a∈A, G.secondSmallestDegree ≤ G.degree a →
      (Graph189PortLabels.support G S a).card≤1) :
    2*(A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card+
      3*(B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card+12 ≤ 12*G.secondSmallestDegree :=
  quota hc cut cap contacts privatePorts
    (fun a aa => Graph189BoundaryDebit.even_quota hc cut smaller cap (filter_subset _ _) aa)
    three (dense_depth hc cut small privatePorts)
end Graph189ThreePrivateDensity
end
-- Source module Graph189ConnectivityDegree
section
open SimpleGraph Finset
namespace Graph189CutSides
variable {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem connectivity_le_degree (z : V) : G.vertexConnectivity ≤ G.degree z := by
  classical
  let S := G.neighborFinset z
  have sz : S.card=G.degree z := G.card_neighborFinset_eq_degree z
  have convention : G.vertexConnectivity ≤ Fintype.card V-1 := by
    unfold vertexConnectivity
    rw [if_neg (not_le.mpr (Fintype.one_lt_card (α:=V)))]
    exact Nat.sInf_le ⟨univ.erase z,by simp,Or.inr (by simp)⟩
  by_contra! fail
  have conn := connected_after_smaller_deletion (G:=G) S (sz ▸ fail)
  let W := {v : V | v ∉ S}
  let z' : W := ⟨z, show z ∉ G.neighborFinset z by simp⟩
  have card : 1 < Fintype.card W := by
    have same : W = ((Sᶜ : Finset V) : Set V) := by ext v; simp [W]
    rw [Fintype.card_congr (Equiv.setCongr same)]
    change 1 < Fintype.card (Sᶜ : Finset V)
    rw [Fintype.card_coe,Finset.card_compl]
    omega
  let _ : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp card
  obtain ⟨w,edge⟩ := conn.preconnected.exists_adj_of_nontrivial z'
  exact w.property ((G.mem_neighborFinset z w.val).mpr edge)
end Graph189CutSides
end
-- Source module Graph189TwoResidual
section
namespace Graph189TwoResidual
open Graph189PrivateQuota
open Finset SimpleGraph
open scoped BigOperators
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} {G : SimpleGraph V} {A B S : Finset V}
private theorem private_distance (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    {C : Finset V} {x y i : V} (hx : x ∈ A) (hy : y ∈ B) (hmax : G.dist x y ≤ 4)
    (one : ∀ j ∈ S, j ∉ C → G.Adj x j → j = i)
    (nonport : ∀ j ∈ S, ¬G.Adj y j) (missCommon : ∀ j ∈ C, G.dist j y ≠ 2)
    (notTwo : G.dist i y ≠ 2) : Even (G.dist x y) := by
  classical
  by_contra hodd
  have noOne : G.dist x y ≠ 1 := fun h => sides.no_cross x hx y hy (dist_eq_one_iff_adj.mp h)
  have d3 : G.dist x y = 3 := by rw [Nat.even_iff] at hodd; omega
  obtain ⟨p,hp⟩ := (hc x y).exists_walk_length_eq_dist
  obtain ⟨j,hj,hmem⟩ := sides.meets hx hy p
  have lengths := congrArg SimpleGraph.Walk.length (Walk.take_spec p hmem)
  rw [Walk.length_append] at lengths
  have left := G.dist_le (p.takeUntil j hmem)
  have right := G.dist_le (p.dropUntil j hmem)
  have tri := hc.dist_triangle (u:=x) (v:=j) (w:=y)
  have xj0 : G.dist x j ≠ 0 := by
    intro h
    exact Finset.disjoint_left.mp sides.left_cut hx ((hc.dist_eq_zero_iff.mp h).symm ▸ hj)
  have jy0 : G.dist j y ≠ 0 := by
    intro h
    exact Finset.disjoint_left.mp sides.right_cut hy ((hc.dist_eq_zero_iff.mp h) ▸ hj)
  have jy1 : G.dist j y ≠ 1 := fun h => nonport j hj (dist_eq_one_iff_adj.mp h).symm
  have xj1 : G.dist x j = 1 := by omega
  have jy2 : G.dist j y = 2 := by omega
  have njC : j ∉ C := fun hjC => missCommon j hjC jy2
  have ji := one j hj njC (dist_eq_one_iff_adj.mp xj1)
  apply notTwo
  rw [←ji]
  omega
variable [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj]
theorem strict_quota (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (C : Finset V) (csub : C ⊆ S) (remain : (S \ C).Nonempty)
    (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1)
    (contacts : ∀ i ∈ S \ C, ∃ a ∈ A, G.secondSmallestDegree ≤ G.degree a ∧ G.Adj a i)
    (common : ∀ a ∈ A, G.secondSmallestDegree ≤ G.degree a → ∀ i ∈ C, G.Adj a i)
    (privatePorts : ∀ a ∈ A, G.secondSmallestDegree ≤ G.degree a →
      (Graph189PortLabels.support G S a \ C).card ≤ 1)
    (debit : ∀ a ∈ A,
      ((B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).filter
        (fun v => Even (G.dist a v))).card + S.card ≤
        G.secondSmallestDegree + (Graph189PortLabels.support G S a).card)
    (three : S.card=3) (one : C.card=1) (enough : 2 ≤ G.secondSmallestDegree) :
    2*(B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card+2≤
      6*G.secondSmallestDegree+(A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card := by
  classical
  let k := G.secondSmallestDegree
  let X := A.filter (fun v => k ≤ G.degree v)
  let Y := B.filter (fun v => k ≤ G.degree v)
  let D := S \ C
  let P := Y.filter (fun v => ∃ i ∈ S, G.Adj v i)
  let PC := P.filter (fun v => ∃ i ∈ C, G.Adj v i)
  let PD := P \ PC
  let N := Y \ P
  let GN := N.filter (fun v => ∀ i ∈ C, G.dist i v ≠ 2)
  let HN := N \ GN
  let QB (i : V) := PD.filter (G.Adj i)
  let Z (i : V) := GN.filter (fun v => G.dist i v = 2)
  let r := k+1-D.card
  have xs : X ⊆ A := filter_subset _ _
  have ys : Y ⊆ B := filter_subset _ _
  have ps : P ⊆ Y := filter_subset _ _
  have pcs : PC ⊆ P := filter_subset _ _
  have pds : PD ⊆ P := sdiff_subset
  have ns : N ⊆ Y := sdiff_subset
  have gs : GN ⊆ N := filter_subset _ _
  have dsum : D.card + C.card = S.card := card_sdiff_add_card_eq_card csub
  have nonport (y : V) (hy : y ∈ N) (i : V) (hi : i ∈ S) : ¬G.Adj y i := by
    intro h
    exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨ns hy,i,hi,h⟩)
  have labels_unique (a : V) (ha : a ∈ X) {i j : V} (hi : i ∈ D) (hj : j ∈ D)
      (ai : G.Adj a i) (aj : G.Adj a j) : i = j :=
    card_le_one_iff.mp (privatePorts a (xs ha) (mem_filter.mp ha).2)
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hi).1,ai⟩,(mem_sdiff.mp hi).2⟩)
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hj).1,aj⟩,(mem_sdiff.mp hj).2⟩)
  have support_size (a : V) (ha : a ∈ X) : (Graph189PortLabels.support G S a).card ≤ C.card+1 :=
    support_card_le (privatePorts a (xs ha) (mem_filter.mp ha).2)
  have degree_pair_bound (a : V) (ha : a ∈ X) (b : V) (hb : b ∈ Y) : G.dist a b ≤ 4 := by
    have c' (v : V) : G.distEven v ≤ 1+k := by simpa only [Nat.add_comm] using cap v
    have top := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u:=a) (v:=b)).trans
      (diameter_le_five hc c')
    have n5 : G.dist a b ≠ 5 := by
      intro eq
      rcases five_endpoints hc cap a b eq with h | h
      · exact (not_lt_of_ge (mem_filter.mp ha).2) h
      · exact (not_lt_of_ge (mem_filter.mp hb).2) h
    omega
  have representative (i : V) (hi : i ∈ D) : ∃ a ∈ X, G.Adj a i := by
    obtain ⟨a,ha,hk,edge⟩ := contacts i hi
    exact ⟨a,mem_filter.mpr ⟨ha,hk⟩,edge⟩
  have d_le : D.card ≤ k+1 := by
    obtain ⟨i,hi⟩ := remain
    obtain ⟨a,ha,_⟩ := representative i hi
    have hd := debit a (xs ha)
    have hp := support_size a ha
    omega
  have rEq : r + D.card = k+1 := Nat.sub_add_cancel d_le
  have opposite_row (i : V) (hi : i ∈ D) : (QB i).card ≤ r ∧
      PC.card + (QB i).card + GN.card ≤ r + (Z i).card := by
    obtain ⟨a,ha,ai⟩ := representative i hi
    let E := Y.filter (fun v => Even (G.dist a v))
    have hquota := debit a (xs ha)
    have hprivate := support_size a ha
    change E.card + S.card ≤ k + _ at hquota
    have Ecap : E.card ≤ r := by omega
    have sees (y : V) (hy : y ∈ Y) {j : V} (aj : G.Adj a j) (jy : G.Adj j y) : y ∈ E := by
      have ay : a ≠ y := by
        rintro rfl
        exact Finset.disjoint_left.mp sides.apart (xs ha) (ys hy)
      exact mem_filter.mpr ⟨hy,by simp [exact_two hc aj jy ay (sides.no_cross a (xs ha) y (ys hy))]⟩
    have common_even : PC ⊆ E := by
      intro y hy
      obtain ⟨hP,j,hj,edge⟩ := mem_filter.mp hy
      exact sees y (ps hP) (common a (xs ha) (mem_filter.mp ha).2 j hj) edge.symm
    have port_even : QB i ⊆ E := by
      intro y hy
      obtain ⟨hP,edge⟩ := mem_filter.mp hy
      exact sees y (ps (pds hP)) ai edge
    have nonport_even : GN \ Z i ⊆ E := by
      intro y hy
      obtain ⟨hg,notZ⟩ := mem_sdiff.mp hy
      obtain ⟨hn,ncommon⟩ := mem_filter.mp hg
      have hY := ns hn
      exact mem_filter.mpr ⟨hY,private_distance hc sides (xs ha) (ys hY)
        (degree_pair_bound a ha y hY) (fun j hj jn aj => labels_unique a ha (mem_sdiff.mpr ⟨hj,jn⟩) hi aj ai)
        (nonport y hn) ncommon (fun d => notZ (mem_filter.mpr ⟨hg,d⟩))⟩
    have dis1 : Disjoint PC (QB i) := by
      rw [Finset.disjoint_left]
      intro y hy hq
      exact (mem_sdiff.mp (mem_filter.mp hq).1).2 hy
    have dis2 : Disjoint (PC ∪ QB i) (GN \ Z i) := by
      rw [Finset.disjoint_left]
      intro y hy hn
      apply (mem_sdiff.mp (gs (mem_sdiff.mp hn).1)).2
      exact (mem_union.mp hy).elim (fun hc => pcs hc) (fun hq => pds (mem_filter.mp hq).1)
    have h := (card_le_card (union_subset (union_subset common_even port_even) nonport_even)).trans Ecap
    rw [card_union_of_disjoint dis2,card_union_of_disjoint dis1] at h
    have eq := card_sdiff_add_card_eq_card (filter_subset (fun v => G.dist i v = 2) GN)
    exact ⟨(card_le_card port_even).trans Ecap,by change (GN \ Z i).card + (Z i).card = GN.card at eq; omega⟩
  have ports : PD.card ≤ ∑ i ∈ D, (QB i).card := by
    have hsub : PD ⊆ D.biUnion QB := by
      intro y hy
      obtain ⟨hP,notC⟩ := mem_sdiff.mp hy
      obtain ⟨_,i,hi,edge⟩ := mem_filter.mp hP
      have ni : i ∉ C := fun hC => notC (mem_filter.mpr ⟨hP,i,hC,edge⟩)
      exact mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨hi,ni⟩,mem_filter.mpr ⟨hy,edge.symm⟩⟩
    exact (card_le_card hsub).trans card_biUnion_le
  have portsCap : PD.card ≤ D.card*r := ports.trans (by
    calc
      ∑ i ∈ D, (QB i).card ≤ ∑ _i ∈ D, r := Finset.sum_le_sum fun i hi => (opposite_row i hi).1
      _ = _ := by rw [Finset.sum_const,Nat.nsmul_eq_mul])
  have zSum : ∑ i ∈ D, (Z i).card ≤ X.card+D.card*(C.card+1) :=
    residual_even_windows hc sides C cap contacts privatePorts Z
      (fun _ _ y hy => ys (ns (gs (mem_filter.mp hy).1)))
      (fun _ _ _ hy => (mem_filter.mp hy).2)
  have rows : (∑ i ∈ D, (QB i).card) + D.card*(PC.card+GN.card) ≤
      D.card*r + ∑ i ∈ D, (Z i).card := by
    calc
      _ = ∑ i ∈ D, ((QB i).card+(PC.card+GN.card)) := by
        rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul]
      _ ≤ ∑ i ∈ D, (r+(Z i).card) := by
        apply Finset.sum_le_sum
        intro i hi
        have h := (opposite_row i hi).2
        omega
      _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul]
  have nearCommon : HN.card ≤ C.card*k := by
    let T (i : V) := HN.filter (fun v => G.dist i v = 2)
    have incl : HN ⊆ C.biUnion T := by
      intro y hy
      obtain ⟨hn,ng⟩ := mem_sdiff.mp hy
      have h : ∃ i ∈ C, G.dist i y = 2 := by
        by_contra hnone
        exact ng (mem_filter.mpr ⟨hn,fun i hi he => hnone ⟨i,hi,he⟩⟩)
      obtain ⟨i,hi,edge⟩ := h
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hy,edge⟩⟩
    have bound (i : V) : (T i).card ≤ k := by
      simpa using two_layer_budget G (cap i) (T i) ∅ (disjoint_empty_right _)
        (fun v hv => (mem_filter.mp hv).2) (by simp)
    calc
      HN.card ≤ (C.biUnion T).card := card_le_card incl
      _ ≤ ∑ i ∈ C, (T i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ C, k := Finset.sum_le_sum fun i _ => bound i
      _ = _ := by rw [Finset.sum_const,Nat.nsmul_eq_mul]
  have net : PD.card + D.card*(PC.card+GN.card) ≤ D.card*r + X.card+D.card*(C.card+1) := by omega
  have partP : PD.card + PC.card = P.card := card_sdiff_add_card_eq_card pcs
  have partN : HN.card + GN.card = N.card := card_sdiff_add_card_eq_card gs
  have partY : N.card + P.card = Y.card := card_sdiff_add_card_eq_card ps
  have splitting : PD.card + (PC.card+GN.card) + HN.card = Y.card := by omega
  obtain ⟨i,ci⟩ := card_eq_one.mp one
  have iC : i∈C := ci ▸ mem_singleton_self _
  have H2 (y : V) (hy : y∈HN) : G.dist i y=2 := by
    obtain ⟨hn,ng⟩ := mem_sdiff.mp hy
    by_contra no
    exact ng (mem_filter.mpr ⟨hn,fun j hj => by
      have ji := mem_singleton.mp (ci ▸ hj)
      simpa only [ji] using no⟩)
  have spare (z : V) (zh : z∉HN) (z2 : G.dist i z=2) : HN.card+1 ≤ k := by
    have dis : Disjoint HN {z} := disjoint_singleton_right.mpr zh
    have h := two_layer_budget G (cap i) HN {z} dis H2 (fun v hv => mem_singleton.mp hv ▸ z2)
    simpa using h
  have save : PD.card=0 ∨ HN.card+1 ≤ k := by
    by_cases zero : PD.card=0
    · exact Or.inl zero
    right
    by_contra! full
    obtain ⟨v,vp⟩ := card_pos.mp (show 0 < PD.card by omega)
    have between (j : V) (dj : j∈D) : G.Adj i j := by
      obtain ⟨a,xa,aj⟩ := representative j dj
      have ai := common a (xs xa) (mem_filter.mp xa).2 i iC
      by_contra missing
      have distinct : i≠j := fun eq => (mem_sdiff.mp dj).2 (eq ▸ iC)
      have z2 := exact_two hc ai.symm aj distinct missing
      have jnot : j∉HN := fun jn => disjoint_left.mp sides.right_cut
        (ys (ns (mem_sdiff.mp jn).1)) (mem_sdiff.mp dj).1
      have h := spare j jnot z2
      omega
    obtain ⟨vP,vC⟩ := mem_sdiff.mp vp
    obtain ⟨vY,j,js,vj⟩ := mem_filter.mp vP
    have jc : j∉C := fun h => vC (mem_filter.mpr ⟨vP,j,h,vj⟩)
    have vnot : v∉HN := fun h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 vP
    have iv : i≠v := fun eq => disjoint_left.mp sides.right_cut (ys vY) (eq ▸ csub iC)
    have no : ¬G.Adj i v := fun h => vC (mem_filter.mpr ⟨vP,i,iC,h.symm⟩)
    have z2 := exact_two hc (between j (mem_sdiff.mpr ⟨js,jc⟩)) vj.symm iv no
    have h := spare v vnot z2
    omega
  have two : D.card=2 := by omega
  rw [two] at net portsCap rEq
  rw [one] at net nearCommon
  change 2*Y.card+2≤6*k+X.card
  change 2 ≤ k at enough
  rcases save with low|spare <;> omega
end Graph189TwoResidual
end
-- Source module Graph189QuadraticOrder
section
open SimpleGraph Finset
namespace Graph189QuadraticOrder
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem second_attained [Nontrivial V] : ∃ z : V, G.degree z = G.secondSmallestDegree := by
  classical
  let ds := G.degreeSequence
  have len : 1 < ds.length := by simpa [ds,degreeSequence] using Fintype.one_lt_card (α := V)
  have mem : G.secondSmallestDegree ∈ ds := by
    change ds.getD 1 0 ∈ ds
    cases h : ds with
    | nil => simp [h] at len
    | cons a t =>
      cases h' : t with
      | nil => simp [h,h'] at len
      | cons b t => simp
  have hm : G.secondSmallestDegree ∈ univ.val.map (fun v : V => G.degree v) := by
    simpa [ds,degreeSequence] using mem
  obtain ⟨z,_,hz⟩ := Multiset.mem_map.mp hm
  exact ⟨z,hz⟩
end Graph189QuadraticOrder
end
-- Source module Graph189PrivatePredecessor
section
namespace Graph189PrivatePredecessor
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A B S : Finset V}
variable [DecidableRel G.Adj]
theorem high_private [Nontrivial V] (hc : G.Connected)
    (sides : Graph189CutSides.CutSides G A B S)
    (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1)
    {i y : V} (_hi : i ∈ S) (hy : y ∈ B) (iy : G.dist i y = 2)
    (nonport : ∀ j ∈ S, ¬ G.Adj y j)
    (sole : ∀ j ∈ S, G.dist j y = 2 → j = i) :
    ∃ b ∈ B, G.secondSmallestDegree ≤ G.degree b ∧ G.Adj y b ∧ G.Adj i b ∧
      ∀ j ∈ S, G.Adj j b → j = i := by
  classical
  have iyne : i ≠ y := by intro h; simp [h] at iy
  have iyadj : ¬ G.Adj i y := fun g => by have := dist_eq_one_iff_adj.mpr g; omega
  have info {u : V} (_iu : G.Adj i u) (yu : G.Adj y u) :
      u ∈ B ∧ ∀ j ∈ S, G.Adj j u → j = i := by
    have ub : u ∈ B := by
      rcases sides.cover u with ha | hb | hs
      · exact (sides.no_cross u ha y hy yu.symm).elim
      · exact hb
      · exact (nonport u hs yu).elim
    refine ⟨ub,?_⟩
    intro j hj edge
    have jny : j ≠ y := by
      intro eq
      exact disjoint_left.mp sides.right_cut hy (eq ▸ hj)
    have h1 := hc.one_lt_dist_of_ne_of_not_adj jny (fun g => nonport j hj g.symm)
    have h2 := hc.dist_triangle (u := j) (v := u) (w := y)
    rw [dist_eq_one_iff_adj.mpr edge, dist_eq_one_iff_adj.mpr yu.symm] at h2
    exact sole j hj (by omega)
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist i y
  let b := p.getVert 1
  have ib : G.Adj i b := dist_eq_one_iff_adj.mp (by
    simpa [b] using geodesic hc p hp 0 1 (by decide) (by omega))
  have yb : G.Adj y b := Adj.symm (dist_eq_one_iff_adj.mp (by
    have hh := geodesic hc p hp 1 p.length (by omega) le_rfl
    rw [Walk.getVert_length] at hh
    simpa [b,hp,iy] using hh))
  by_cases hb : G.secondSmallestDegree ≤ G.degree b
  · exact ⟨b,(info ib yb).1,hb,yb,ib,(info ib yb).2⟩
  have hh (a : V) (ne : a ≠ b) : G.secondSmallestDegree ≤ G.degree a := by
    rcases degree_pair (G := G) a b ne with h | h
    · exact h
    · exact (hb h).elim
  obtain ⟨u,ne,iu,yu⟩ := Graph189HighPredecessor.another_common iyne iyadj ib.symm yb.symm
    (cap b) (hh i ib.ne) (hh y yb.ne) (lt_of_not_ge hb)
  exact ⟨u,(info iu yu).1,hh u ne,yu,iu,(info iu yu).2⟩
omit [DecidableRel G.Adj] in
theorem nonport_full_neighbor (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    {k : ℕ} (cap : ∀ v, G.distEven v ≤ k+1) {a z : V} (ha : a ∈ A) (hz : z ∈ A)
    (az : G.Adj z a) (full : ∀ i ∈ S, G.Adj a i) (missing : ∀ i ∈ S, ¬ G.Adj z i) :
    B.card ≤ 2*k := by
  classical
  let R : Finset V := {a}
  have rc : R.card = 1 := card_singleton a
  have bnd := Graph189SeparatorCover.of_walk_separator hc z B S R
    (disjoint_left.mp sides.apart hz)
    (fun b hb => by have : b = a := mem_singleton.mp hb; exact this ▸ disjoint_left.mp sides.apart ha)
    (fun b hb => by have : b = a := mem_singleton.mp hb; exact this ▸ az)
    (fun b hb path => sides.meets hz hb path) (k := k) (cap := cap)
  rw [rc] at bnd
  apply bnd
  intro i hi
  refine ⟨a,mem_singleton_self a,?_⟩
  have zni : z ≠ i := fun eq => disjoint_left.mp sides.left_cut hz (eq ▸ hi)
  have h1 := hc.one_lt_dist_of_ne_of_not_adj zni (missing i hi)
  have h2 := hc.dist_triangle (u := z) (v := a) (w := i)
  rw [dist_eq_one_iff_adj.mpr az,dist_eq_one_iff_adj.mpr (full i hi)] at h2
  rw [dist_eq_one_iff_adj.mpr (full i hi)]
  omega
end Graph189PrivatePredecessor
end
-- Source module Graph189FullLabelExit
section
namespace Graph189FullLabelExit
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S : Finset V}
theorem at_every_label (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1)
    (big : S.card*G.secondSmallestDegree < (B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card)
    {a : V} (ha : a ∈ A) (high : G.secondSmallestDegree ≤ G.degree a)
    (full : ∀ j ∈ S, G.Adj a j) {i : V} (hi : i ∈ S) :
    ∃ b ∈ B, G.secondSmallestDegree ≤ G.degree b ∧ G.Adj i b ∧
      ∀ j ∈ S, G.Adj j b → j = i := by
  classical
  let Y := B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
  let R := insert a (S.erase i)
  have aout : a ∉ S := disjoint_left.mp sides.left_cut ha
  have ae : a ∉ S.erase i := fun h => aout (mem_erase.mp h).2
  have rc : R.card = S.card := by
    change (insert a (S.erase i)).card = S.card
    rw [card_insert_of_notMem ae]
    exact card_erase_add_one hi
  have dis : Disjoint R Y := by
    apply Finset.disjoint_left.mpr
    intro z hz hzy
    have zb := (mem_filter.mp hzy).1
    rcases mem_insert.mp hz with rfl | ze
    · exact disjoint_left.mp sides.apart ha zb
    · exact disjoint_left.mp sides.right_cut zb (mem_erase.mp ze).2
  have uncovered : ∃ y ∈ Y, ∀ j ∈ R, ¬Even (G.dist j y) := by
    by_contra! fail
    have b := Graph189PortDifference.even_cover (G := G) R Y _ dis cap fail
    rw [rc] at b
    exact (not_lt_of_ge b) big
  obtain ⟨y,hy,odd⟩ := uncovered
  have yB : y ∈ B := (mem_filter.mp hy).1
  have yh : G.secondSmallestDegree ≤ G.degree y := (mem_filter.mp hy).2
  have ao := odd a (mem_insert_self _ _)
  have cap' (v : V) : G.distEven v ≤ 1+G.secondSmallestDegree := by simpa [Nat.add_comm] using cap v
  have max5 := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u := a) (v := y)).trans
    (diameter_le_five hc cap')
  have ne5 : G.dist a y ≠ 5 := by
    intro h
    rcases five_endpoints hc cap a y h with h' | h' <;> omega
  have ayn : a ≠ y := fun e => disjoint_left.mp sides.apart ha (e ▸ yB)
  have near := hc.one_lt_dist_of_ne_of_not_adj ayn (sides.no_cross a ha y yB)
  rw [Nat.even_iff] at ao
  have far : G.dist a y = 3 := by omega
  have nonport (j : V) (hj : j ∈ S) : ¬G.Adj y j := by
    intro edge
    have c := hc.dist_triangle (u := a) (v := j) (w := y)
    rw [dist_eq_one_iff_adj.mpr (full j hj),dist_eq_one_iff_adj.mpr edge.symm] at c
    omega
  have sole (j : V) (hj : j ∈ S) (hjy : G.dist j y = 2) : j = i := by
    by_contra ne
    have o := odd j (mem_insert_of_mem (mem_erase.mpr ⟨ne,hj⟩))
    rw [hjy] at o
    exact o (by decide)
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist a y
  obtain ⟨j,hj,hmem⟩ := sides.meets ha yB p
  have split := congrArg SimpleGraph.Walk.length (Walk.take_spec p hmem)
  rw [Walk.length_append] at split
  have dl := G.dist_le (p.takeUntil j hmem)
  have dr := G.dist_le (p.dropUntil j hmem)
  have t := hc.dist_triangle (u := a) (v := j) (w := y)
  have one := dist_eq_one_iff_adj.mpr (full j hj)
  have two : G.dist j y = 2 := by omega
  have iy : G.dist i y = 2 := sole j hj two ▸ two
  obtain ⟨b,hb,hbhigh,_,ib,priv⟩ := Graph189PrivatePredecessor.high_private hc sides
    cap hi yB iy nonport sole
  exact ⟨b,hb,hbhigh,ib,priv⟩
omit [Nontrivial V] in
theorem closed_size (sides : Graph189CutSides.CutSides G A B S) {a : V} (ha : a ∈ A) :
    G.degree a + 1 ≤ A.card+S.card := by
  classical
  have sub : insert a (G.neighborFinset a) ⊆ A ∪ S := by
    intro v h
    rcases mem_insert.mp h with rfl | hv
    · exact mem_union_left _ ha
    · rcases sides.cover v with h | h | h
      · exact mem_union_left _ h
      · exact (sides.no_cross a ha v h ((G.mem_neighborFinset a v).mp hv)).elim
      · exact mem_union_right _ h
  have b := card_le_card sub
  rw [card_insert_of_notMem (G.notMem_neighborFinset_self a),G.card_neighborFinset_eq_degree,
    card_union_of_disjoint sides.left_cut] at b
  exact b
omit [Nontrivial V] in
theorem tight_full (sides : Graph189CutSides.CutSides G A B S) {k : ℕ}
    (tight : A.card+S.card = k+1) {a : V} (ha : a ∈ A) (high : k ≤ G.degree a) :
    ∀ v ∈ A ∪ S, v ≠ a → G.Adj a v := by
  classical
  let U := insert a (G.neighborFinset a)
  have us : U ⊆ A ∪ S := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact mem_union_left _ ha
    · rcases sides.cover v with h | h | h
      · exact mem_union_left _ h
      · exact (sides.no_cross a ha v h ((G.mem_neighborFinset a v).mp hv)).elim
      · exact mem_union_right _ h
  have nc : U.card = G.degree a + 1 := by
    dsimp [U]
    rw [card_insert_of_notMem (G.notMem_neighborFinset_self a),G.card_neighborFinset_eq_degree]
  have total := card_union_of_disjoint sides.left_cut
  have same : U = A ∪ S := eq_of_subset_of_card_le us (by omega)
  intro v hv ne
  have vi : v ∈ U := same ▸ hv
  exact (G.mem_neighborFinset a v).mp ((mem_insert.mp vi).resolve_left ne)
theorem tight_exit (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1)
    (ns : 2 ≤ S.card)
    (big : S.card*G.secondSmallestDegree < (B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card)
    (positive : (A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).Nonempty)
    (tight : (A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card + S.card = G.secondSmallestDegree) :
    ∃ i ∈ S, ∃ b ∈ B, G.secondSmallestDegree ≤ G.degree b ∧
      S.filter (G.Adj b) = {i} ∧
      G.secondSmallestDegree+1 ≤ S.card+(A ∩ G.neighborFinset i).card := by
  classical
  let X := A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
  change X.card + S.card = _ at tight
  obtain ⟨a,ax⟩ := positive
  obtain ⟨ha,ah⟩ := mem_filter.mp ax
  have cs := closed_size sides ha
  obtain ⟨z,hz,low⟩ : ∃ z ∈ A, ¬ G.secondSmallestDegree ≤ G.degree z := by
    by_contra! h
    have eq : X = A := by ext v; exact ⟨fun hv => (mem_filter.mp hv).1,fun hv => mem_filter.mpr ⟨hv,h v hv⟩⟩
    rw [eq] at tight
    omega
  have high_else {v : V} (ne : v ≠ z) : G.secondSmallestDegree ≤ G.degree v :=
    (degree_pair (G := G) v z ne).resolve_right low
  have eq : insert z X = A := by
    ext v
    constructor
    · intro h
      rcases mem_insert.mp h with rfl | vx
      · exact hz
      · exact (mem_filter.mp vx).1
    · intro hv
      by_cases ne : v = z
      · exact mem_insert.mpr (Or.inl ne)
      · exact mem_insert_of_mem (mem_filter.mpr ⟨hv,high_else ne⟩)
  have nx : z ∉ X := fun h => low (mem_filter.mp h).2
  have cards := congrArg Finset.card eq
  rw [card_insert_of_notMem nx] at cards
  have ac : A.card+S.card = G.secondSmallestDegree+1 := by omega
  have full {v : V} (va : v ∈ A) (vh : G.secondSmallestDegree ≤ G.degree v) (i : V) (hi : i ∈ S) : G.Adj v i :=
    tight_full sides ac va vh i (mem_union_right _ hi)
      (fun eqv => disjoint_left.mp sides.left_cut va (eqv ▸ hi))
  obtain ⟨i,hi,zi⟩ : ∃ i ∈ S, G.Adj z i := by
    by_contra! empty
    have az : G.Adj z a := (tight_full sides ac ha ah z (mem_union_left _ hz) (fun e => low (e ▸ ah))).symm
    have bc := Graph189PrivatePredecessor.nonport_full_neighbor hc sides cap ha hz az (full ha ah) empty
    have sm := Nat.mul_le_mul_right G.secondSmallestDegree ns
    have f := card_filter_le B (fun v => G.secondSmallestDegree ≤ G.degree v)
    omega
  have all (v : V) (hv : v ∈ A) : G.Adj v i := by
    by_cases e : v = z
    · exact e ▸ zi
    · exact full hv (high_else e) i hi
  obtain ⟨b,hb,hh,ib,sole⟩ := at_every_label hc sides cap big ha ah (full ha ah) hi
  have support : S.filter (G.Adj b) = {i} := by
    ext j
    constructor
    · intro h
      obtain ⟨js,edge⟩ := mem_filter.mp h
      exact mem_singleton.mpr (sole j js edge.symm)
    · intro h
      obtain rfl := mem_singleton.mp h
      exact mem_filter.mpr ⟨hi,ib.symm⟩
  have cover : A ∩ G.neighborFinset i = A := by
    apply inter_eq_left.mpr
    intro v hv
    exact (G.mem_neighborFinset i v).mpr (all v hv).symm
  exact ⟨i,hi,b,hb,hh,support,by rw [cover]; omega⟩
theorem high_lower (sides : Graph189CutSides.CutSides G A B S)
    {a : V} (ha : a ∈ A) (high : G.secondSmallestDegree ≤ G.degree a) :
    G.secondSmallestDegree ≤ (A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card + S.card := by
  classical
  let X := A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
  let L := A.filter (fun v => G.degree v < G.secondSmallestDegree)
  have few : L.card ≤ 1 := by
    apply card_le_one.mpr
    intro v hv u hu
    by_contra ne
    rcases degree_pair (G := G) v u ne with h | h
    · exact (not_lt_of_ge h) (mem_filter.mp hv).2
    · exact (not_lt_of_ge h) (mem_filter.mp hu).2
  have sub : A ⊆ X ∪ L := by
    intro v h
    by_cases vh : G.secondSmallestDegree ≤ G.degree v
    · exact mem_union_left _ (mem_filter.mpr ⟨h,vh⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h,lt_of_not_ge vh⟩)
  have size := (card_le_card sub).trans (card_union_le X L)
  have room := closed_size sides ha
  change _ ≤ X.card + S.card
  omega
theorem full_exit (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1) (ns : 2 ≤ S.card)
    (big : S.card*G.secondSmallestDegree < (B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card)
    {a : V} (ha : a ∈ A) (high : G.secondSmallestDegree ≤ G.degree a)
    (full : ∀ j ∈ S, G.Adj a j)
    {i : V} (hi : i ∈ S) (common : ∀ v ∈ A, G.secondSmallestDegree ≤ G.degree v → G.Adj v i) :
    ∃ j ∈ S, ∃ b ∈ B, G.secondSmallestDegree ≤ G.degree b ∧
      S.filter (G.Adj b) = {j} ∧
      G.secondSmallestDegree+1 ≤ S.card+(A ∩ G.neighborFinset j).card := by
  classical
  let X := A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
  have xa : a ∈ X := mem_filter.mpr ⟨ha,high⟩
  have lo := high_lower sides ha high
  change _ ≤ X.card + S.card at lo
  by_cases eq : X.card+S.card = G.secondSmallestDegree
  · exact tight_exit hc sides cap ns big ⟨a,xa⟩ eq
  have sub : X ⊆ A ∩ G.neighborFinset i := by
    intro v hv
    obtain ⟨va,vh⟩ := mem_filter.mp hv
    exact mem_inter.mpr ⟨va,(G.mem_neighborFinset i v).mpr (common v va vh).symm⟩
  obtain ⟨b,hb,bh,ib,sole⟩ := at_every_label hc sides cap big ha high full hi
  have supp : S.filter (G.Adj b) = {i} := by
    ext j
    constructor
    · intro h
      obtain ⟨js,edge⟩ := mem_filter.mp h
      exact mem_singleton.mpr (sole j js edge.symm)
    · intro h
      obtain rfl := mem_singleton.mp h
      exact mem_filter.mpr ⟨hi,ib.symm⟩
  exact ⟨i,hi,b,hb,bh,supp,by have c := card_le_card sub; omega⟩
end Graph189FullLabelExit
end
-- Source module Graph189PrivatePortRecut
section
namespace Graph189CutSides
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} {G : SimpleGraph V} {A B S : Finset V}
private theorem cut_disconnected (sides : CutSides G A B S) :
    ¬ (G.induce {u : V | u ∉ S}).Connected := by
  classical
  intro conn
  obtain ⟨x,hx⟩ := sides.left_nonempty
  obtain ⟨y,hy⟩ := sides.right_nonempty
  let rest : Set V := {v | v ∉ S}
  have xs : x ∈ rest := fun h => disjoint_left.mp sides.left_cut hx h
  have ys : y ∈ rest := fun h => disjoint_left.mp sides.right_cut hy h
  obtain ⟨p⟩ := conn (⟨x,xs⟩ : rest) (⟨y,ys⟩ : rest)
  obtain ⟨u,v,hu,hv,step,_⟩ := walk_exits (G := G.induce rest)
    (fun z : rest => z.val ∈ A) p hx (fun h => disjoint_left.mp sides.apart h hy)
  rcases sides.cover v.val with ha | hb | hs
  · exact hv ha
  · exact sides.no_cross u.val hu v.val hb step
  · exact v.property hs
private theorem two_steps {v x y : V} (vx : G.Adj v x) (xy : G.Adj x y)
    (ne : v ≠ y) (miss : ¬ G.Adj v y) : G.dist v y = 2 := by
  let walk : G.Walk v y := .cons vx (.cons xy .nil)
  have lower := walk.reachable.one_lt_dist_of_ne_of_not_adj ne miss
  have upper : G.dist v y ≤ 2 := G.dist_le walk
  omega
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
namespace CutSides
theorem private_port_recut (sides : CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {u : V | u ∉ T}).Connected)
    {k : ℕ} {v i : V} (hv : v ∈ B) (support : S.filter (G.Adj v) = {i})
    (quota : G.distEven v ≤ 1+k)
    (many : k+1 ≤ S.card+(A ∩ G.neighborFinset i).card) :
    ∃ W F T : Finset V, CutSides G W F T ∧ T.card = S.card ∧
      W = insert v (B ∩ G.neighborFinset v) ∧ W.card = G.degree v ∧ A ⊆ F ∧
      v ∈ W ∧ T.filter (G.Adj v) = {i} := by
  classical
  let N := G.neighborFinset v
  let D := univ.filter fun y => G.dist v y = 2
  let W := insert v (N.erase i)
  let T := insert i (D \ A)
  let F := univ \ (W ∪ T)
  have vi' : i ∈ S.filter (G.Adj v) := by rw [support]; simp
  obtain ⟨hi,vi⟩ := mem_filter.mp vi'
  have only {y : V} (ys : y ∈ S) (vy : G.Adj v y) : y = i := by
    have yi : y ∈ S.filter (G.Adj v) := mem_filter.mpr ⟨ys,vy⟩
    simpa only [support,mem_singleton] using yi
  have ib : i ∉ B := fun h => disjoint_left.mp sides.right_cut h hi
  have ia : i ∉ A := fun h => disjoint_left.mp sides.left_cut h hi
  have bneigh : N.erase i = B ∩ G.neighborFinset v := by
    ext y
    constructor
    · intro h
      obtain ⟨ne,hy⟩ := mem_erase.mp h
      have vy := (G.mem_neighborFinset _ _).mp hy
      refine mem_inter.mpr ⟨?_,hy⟩
      rcases sides.cover y with ha | hb | hs
      · exact (sides.no_cross y ha v hv vy.symm).elim
      · exact hb
      · exact (ne (only hs vy)).elim
    · intro h
      obtain ⟨yb,vy⟩ := mem_inter.mp h
      exact mem_erase.mpr ⟨fun e => ib (e ▸ yb),vy⟩
  have wsub : W ⊆ B := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hn
    · exact hv
    · exact (mem_inter.mp (bneigh ▸ hn)).1
  have vw : v ∈ W := mem_insert_self _ _
  have iw : i ∉ W := fun h => ib (wsub h)
  have iN : i ∈ N := (G.mem_neighborFinset _ _).mpr vi
  have vN : v ∉ N.erase i := fun h => G.loopless.irrefl v
    ((G.mem_neighborFinset _ _).mp (mem_erase.mp h).2)
  have wcard : W.card = G.degree v := by
    change (insert v (N.erase i)).card = _
    rw [card_insert_of_notMem vN,card_erase_add_one iN,G.card_neighborFinset_eq_degree]
  have dcap : D.card ≤ k := by
    have outside : v ∉ D := by simp [D]
    have sub : insert v D ⊆ univ.filter fun y => Even (G.dist v y) := by
      intro y hy
      rcases mem_insert.mp hy with rfl | h
      · exact mem_filter.mpr ⟨mem_univ _,by simp⟩
      · exact mem_filter.mpr ⟨mem_univ _,by simp [(mem_filter.mp h).2]⟩
    have count := card_le_card sub
    rw [card_insert_of_notMem outside] at count
    change _ ≤ G.distEven v at count
    omega
  have cross : A ∩ G.neighborFinset i ⊆ D ∩ A := by
    intro y hy
    obtain ⟨ya,iy⟩ := mem_inter.mp hy
    have ne : v ≠ y := fun e => disjoint_left.mp sides.apart ya (e ▸ hv)
    have miss : ¬ G.Adj v y := fun h => sides.no_cross y ya v hv h.symm
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      two_steps vi ((G.mem_neighborFinset _ _).mp iy) ne miss⟩,ya⟩
  have tsmall : T.card ≤ S.card := by
    have h := card_sdiff_add_card_inter D A
    have sub := card_le_card cross
    have tot : T.card ≤ (D \ A).card+1 := card_insert_le _ _
    omega
  have wt : Disjoint W T := by
    refine disjoint_left.mpr ?_
    intro y wy ty
    rcases mem_insert.mp ty with rfl | dy
    · exact iw wy
    · have dist : G.dist v y = 2 := (mem_filter.mp (mem_sdiff.mp dy).1).2
      rcases mem_insert.mp wy with rfl | ny
      · simp at dist
      · have e := dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp (mem_erase.mp ny).2)
        omega
  have af : A ⊆ F := by
    intro y ya
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro h
    rcases mem_union.mp h with wy | ty
    · exact disjoint_left.mp sides.apart ya (wsub wy)
    · rcases mem_insert.mp ty with rfl | dy
      · exact ia ya
      · exact (mem_sdiff.mp dy).2 ya
  have cut : CutSides G W F T := by
    refine ⟨⟨v,vw⟩,sides.left_nonempty.mono af,?_,wt,?_,?_,?_⟩
    · exact disjoint_left.mpr fun y wy fy => (mem_sdiff.mp fy).2 (mem_union_left _ wy)
    · exact disjoint_left.mpr fun y fy ty => (mem_sdiff.mp fy).2 (mem_union_right _ ty)
    · intro y
      by_cases h : y ∈ W ∪ T
      · exact (mem_union.mp h).imp_right Or.inr
      · exact Or.inr (Or.inl (mem_sdiff.mpr ⟨mem_univ _,h⟩))
    · intro x wx y fy xy
      have outside := (mem_sdiff.mp fy).2
      have nw : y ∉ W := fun h => outside (mem_union_left _ h)
      have nt : y ∉ T := fun h => outside (mem_union_right _ h)
      have yi : y ≠ i := fun e => nt (e ▸ mem_insert_self _ _)
      have vy : ¬ G.Adj v y := fun h =>
        nw (mem_insert_of_mem (mem_erase.mpr ⟨yi,(G.mem_neighborFinset _ _).mpr h⟩))
      rcases mem_insert.mp wx with rfl | nx
      · exact vy xy
      · have vx := (G.mem_neighborFinset _ _).mp (mem_erase.mp nx).2
        have ya : y ∉ A := fun h => sides.no_cross y h x
          (wsub (mem_insert_of_mem nx)) xy.symm
        exact nt (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_filter.mpr
          ⟨mem_univ _,two_steps vx xy (fun e => nw (e ▸ vw)) vy⟩,ya⟩))
  have eq : T.card = S.card := by
    by_contra h
    exact cut_disconnected cut (smaller T (by omega))
  have new_support : T.filter (G.Adj v) = {i} := by
    ext y
    constructor
    · intro h
      obtain ⟨ty,vy⟩ := mem_filter.mp h
      rcases mem_insert.mp ty with e | dy
      · exact mem_singleton.mpr e
      · have d : G.dist v y = 2 := (mem_filter.mp (mem_sdiff.mp dy).1).2
        have d' := dist_eq_one_iff_adj.mpr vy
        omega
    · intro h
      obtain rfl := mem_singleton.mp h
      exact mem_filter.mpr ⟨mem_insert_self _ _,vi⟩
  exact ⟨W,F,T,cut,eq,congrArg (insert v) bneigh,wcard,af,vw,new_support⟩
theorem high_orientation [Nontrivial V] (sides : CutSides G A B S)
    (room : 2*A.card+S.card+1 ≤ Fintype.card V) :
    (A.filter (fun y => G.secondSmallestDegree ≤ G.degree y)).card ≤
      (B.filter (fun y => G.secondSmallestDegree ≤ G.degree y)).card := by
  classical
  let Y := B.filter fun y => G.secondSmallestDegree ≤ G.degree y
  let L := B.filter fun y => G.degree y < G.secondSmallestDegree
  have few : L.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    by_contra ne
    rcases degree_pair (G := G) a b ne with h | h
    · exact (not_lt_of_ge h) (mem_filter.mp ha).2
    · exact (not_lt_of_ge h) (mem_filter.mp hb).2
  have all : univ ⊆ (A ∪ S) ∪ (Y ∪ L) := by
    intro y _
    rcases sides.cover y with ha | hb | hs
    · exact mem_union_left _ (mem_union_left _ ha)
    · by_cases hh : G.secondSmallestDegree ≤ G.degree y
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hb,hh⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hb,lt_of_not_ge hh⟩))
    · exact mem_union_left _ (mem_union_right _ hs)
  have pop := card_le_card all
  rw [card_univ] at pop
  have := card_union_le A S
  have := card_union_le Y L
  have := card_union_le (A ∪ S) (Y ∪ L)
  have := card_filter_le A (fun y => G.secondSmallestDegree ≤ G.degree y)
  change _ ≤ Y.card
  omega
end CutSides
end Graph189CutSides
end
-- Source module Graph189TwoRootRecut
section
open SimpleGraph Finset Graph189PositiveEvenCut
namespace Graph189FourCut
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V} {i v : V}
theorem private_recut (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (minimum : S.card=G.vertexConnectivity) (point : ∀x,G.distEven x≤1+G.secondSmallestDegree)
    (order : 4*G.secondSmallestDegree+S.card+1 ≤ Fintype.card V)
    (vb : v∈B) (high : G.secondSmallestDegree ≤ G.degree v) (support : S.filter (G.Adj v)={i})
    (many : G.secondSmallestDegree+1 ≤ S.card+(A∩G.neighborFinset i).card)
    (uniform : ∀ W F T : Finset V, Graph189CutSides.CutSides G W F T → T.card=G.vertexConnectivity →
      (W.filter (fun y => G.secondSmallestDegree ≤ G.degree y)).card≤
      (F.filter (fun y => G.secondSmallestDegree ≤ G.degree y)).card →
      ∀ y∈W,G.secondSmallestDegree ≤ G.degree y → 2≤(T.filter (G.Adj y)).card) : False := by
  classical
  let k := G.secondSmallestDegree
  have sm (T : Finset V) (lt : T.card < S.card) :=
    Graph189CutSides.connected_after_smaller_deletion (G:=G) T (lt.trans_eq minimum)
  obtain ⟨W,F,T,cut,sz,layout,_,_,vw,tag⟩ := sides.private_port_recut sm vb support (point v) many
  have mark : i∈S.filter (G.Adj v) := support ▸ mem_singleton_self i
  obtain ⟨si,vi⟩ := mem_filter.mp mark
  obtain ⟨a,aa,ai⟩ := (sides.contacts_of_minimum sm si).1
  let P := B.filter (G.Adj i)
  have port : P⊆evenOthers G a := by
    intro x xP
    obtain ⟨xb,ix⟩ := mem_filter.mp xP
    have dist := Graph189PortDifference.cross_two hc sides aa xb ai ix
    exact mem_even_others (fun e => disjoint_left.mp sides.apart aa (e ▸ xb)) (by rw [dist]; decide)
  have bound (u : V) : (evenOthers G u).card ≤ k := even_others_card (by simpa only [Nat.add_comm] using point u)
  have cover : W⊆P∪evenOthers G i := by
    intro x xw
    rw [layout] at xw
    rcases mem_insert.mp xw with rfl|inside
    · exact mem_union_left _ (mem_filter.mpr ⟨vb,vi.symm⟩)
    obtain ⟨xb,vx⟩ := mem_inter.mp inside
    by_cases ix : G.Adj i x
    · exact mem_union_left _ (mem_filter.mpr ⟨xb,ix⟩)
    have diff : x≠i := fun e => disjoint_left.mp sides.right_cut xb (e.symm ▸ si)
    have low := (hc i x).one_lt_dist_of_ne_of_not_adj diff.symm ix
    have upper := G.dist_le (Walk.cons vi.symm (Walk.cons ((G.mem_neighborFinset _ _).mp vx) Walk.nil))
    change G.dist i x≤2 at upper
    exact mem_union_right _ (mem_even_others diff (by rw [show G.dist i x=2 by omega]; decide))
  have lim := (card_le_card cover).trans (card_union_le _ _)
  have pmax := (card_le_card port).trans (bound a)
  have emax := bound i
  change 4*k+S.card+1 ≤ Fintype.card V at order
  have orientation := cut.high_orientation (by omega)
  have neq := uniform W F T cut (sz.trans minimum) orientation v vw high
  rw [tag,card_singleton] at neq
  omega
end Graph189FourCut
end
-- Source module Graph189ThreeCutJoint
section
open SimpleGraph Finset
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189ThreeCut
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V}
def PortQuotas (G : SimpleGraph V) [DecidableRel G.Adj] (A B S : Finset V) : Prop :=
  let k : ℤ := G.secondSmallestDegree
  let x : ℤ := (A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card
  let y : ℤ := (B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card
  3*k < y ∧ (9*k-15+x<3*y ∨ ((A.card:ℤ)<2*k ∧ 12*k<2*x+3*y+12)) ∧
    ∀ i∈S, (∀a∈A, G.secondSmallestDegree ≤ G.degree a → G.Adj a i) → 6*k+x<2*y+2
theorem ports_of_quotas (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (minimum : S.card = G.vertexConnectivity) (three : S.card=3)
    (deletion : ∀ z : V, (G.induce {v : V | v≠z}).Connected)
    (cap : ∀ v, G.distEven v ≤ 1+G.secondSmallestDegree)
    (roomOrder : 4*G.secondSmallestDegree+4 < Fintype.card V)
    (data : PortQuotas G A B S) :
    (∃ i∈S, ∀ a∈A, G.secondSmallestDegree ≤ G.degree a → G.Adj a i) ∧
    (∃ a∈A, G.secondSmallestDegree ≤ G.degree a ∧ ∀ i∈S, G.Adj a i) ∧
    ∀ a∈A, G.secondSmallestDegree ≤ G.degree a → 2≤(S.filter (G.Adj a)).card := by
  classical
  let k := G.secondSmallestDegree
  let X := A.filter (fun v => k ≤ G.degree v)
  let Y := B.filter (fun v => k ≤ G.degree v)
  change 3*(k:ℤ) < Y.card ∧ (9*(k:ℤ)-15+X.card<3*(Y.card:ℤ) ∨
      ((A.card:ℤ)<2*k ∧ 12*(k:ℤ)<2*X.card+3*Y.card+12)) ∧
    (∀i∈S, (∀a∈A,k ≤ G.degree a → G.Adj a i) → 6*(k:ℤ)+X.card<2*(Y.card:ℤ)+2) at data
  obtain ⟨largeY,notPrivate,notResidual⟩ := data
  have big : S.card*k < Y.card := by
    rw [three]
    exact_mod_cast largeY
  have nbig : (S.card+1)*k+S.card+1 < Fintype.card V := by
    rw [three]
    exact roomOrder
  have big' := big.trans_le (card_le_card (show Y⊆B from filter_subset _ _))
  have sm (T : Finset V) (lt : T.card < S.card) := Graph189CutSides.connected_after_smaller_deletion (G:=G) T (lt.trans_eq minimum)
  have cp (v : V) : G.distEven v ≤ k+1 := by simpa only [k,Nat.add_comm] using cap v
  have contacts (i : V) (hi : i∈S) := Graph189HighLabel.all_labels_in_order_range hc cut deletion sm cp big' nbig hi
  have debit (a : V) (ha : a∈A) := Graph189BoundaryDebit.even_quota hc cut sm cp (Y:=Y) (filter_subset _ _) ha
  have common : ∃ i∈S, ∀ a∈A, k ≤ G.degree a → G.Adj a i := by
    by_contra! no
    have missed (i : V) (hi : i∈S) : ∃ y∈X, ¬G.Adj y i := by
      obtain ⟨y,ya,high,absent⟩ := no i hi
      exact ⟨y,mem_filter.mpr ⟨ya,high⟩,absent⟩
    rcases Graph189CutFamilies.singleton_or_two_missing hc cut sm deletion cap big nbig with singles|few
    · have privatePorts (a : V) (aa : a∈A) (ah : k ≤ G.degree a) : (Graph189PortLabels.support G S a).card≤1 := by
        have h := singles a (mem_filter.mpr ⟨aa,ah⟩)
        have equal : ((Graph189PortLabels.support G S a).filter (fun i => ∃ y∈X, ¬G.Adj y i))=Graph189PortLabels.support G S a :=
          filter_eq_self.mpr (fun i hi => missed i (mem_filter.mp hi).1)
        rwa [equal] at h
      have q := Graph189PrivateQuota.private_from_residual hc cut cp contacts privatePorts debit
      change ((X.card:ℤ)+Y.card)*S.card ≤ ((S.card:ℤ)*k-S.card*((S.card:ℤ)-1)+X.card+1)*S.card+X.card at q
      rw [three] at q
      rcases notPrivate with old | ⟨smallA,strong⟩
      · omega
      · have density := Graph189ThreePrivateDensity.dense_private_quota hc cut sm three
          (by exact_mod_cast smallA) cp contacts privatePorts
        change 2*X.card+3*Y.card+12≤12*k at density
        omega
    · have equal : (S.filter (fun i => ∃ y∈X, ¬G.Adj y i))=S := filter_eq_self.mpr missed
      rw [equal,three] at few
      omega
  obtain ⟨i,hi,all⟩ := common
  have full : ∃ a∈A, k ≤ G.degree a ∧ ∀ j∈S, G.Adj a j := by
    by_contra! no
    let C : Finset V := {i}
    have cs : C⊆S := singleton_subset_iff.mpr hi
    have size : (S \ C).card=2 := by
      have h := card_sdiff_add_card_eq_card cs
      simpa [C,three] using h
    have privatePorts (a : V) (aa : a∈A) (ah : k ≤ G.degree a) : (Graph189PortLabels.support G S a \ C).card≤1 := by
      let T := Graph189PortLabels.support G S a
      have mem : i∈T := mem_filter.mpr ⟨hi,all a aa ah⟩
      obtain ⟨j,js,miss⟩ := no a aa ah
      have sub : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,fun eq =>
        miss (mem_filter.mp (show j∈T from eq ▸ js)).2⟩
      have h := card_lt_card sub
      change (T \ C).card≤1
      have csub : C⊆T := singleton_subset_iff.mpr mem
      have r := card_sdiff_add_card_eq_card csub
      rw [show C.card=1 from card_singleton i] at r
      omega
    obtain ⟨z,hz⟩ := Graph189QuadraticOrder.second_attained (G:=G)
    have low := Graph189CutSides.connectivity_le_degree (G:=G) z
    have enough : 2 ≤ G.secondSmallestDegree := by omega
    have residual := Graph189TwoResidual.strict_quota hc cut C cs
      (card_pos.mp (by omega)) cp (fun j hj => contacts j (mem_sdiff.mp hj).1)
      (fun a ha high j hj => (mem_singleton.mp hj).symm ▸ all a ha high) privatePorts debit
      three (card_singleton _) enough
    change 2*Y.card+2≤6*k+X.card at residual
    have contradiction := notResidual i hi all
    omega
  obtain ⟨a,aa,ah,whole⟩ := full
  refine ⟨⟨i,hi,all⟩,⟨a,aa,ah,whole⟩,?_⟩
  intro v hv vh
  have wholeSet : Graph189PortLabels.support G S a=S := filter_eq_self.mpr whole
  have near (y : V) (hy : y∈Y) : G.dist v y≤4 := by
    have upper := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u:=v) (v:=y)).trans (diameter_le_five hc cap)
    have far : G.dist v y≠5 := by
      intro eq
      exact (five_endpoints hc cp v y eq).elim (not_lt_of_ge vh) (not_lt_of_ge (mem_filter.mp hy).2)
    omega
  have h := Graph189PortDifference.one_new_label (Y:=Y) hc cut (filter_subset _ _) hv aa near
    (fun j hj => (cut.contacts_of_minimum sm hj).1) cp big
  rw [wholeSet] at h
  have sz := card_sdiff_add_card_eq_card (show Graph189PortLabels.support G S v⊆S from filter_subset _ _)
  change 2≤(Graph189PortLabels.support G S v).card
  omega
end Graph189ThreeCut
open SimpleGraph Finset
namespace Graph189ThreeCut
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem excludes_from_quotas (hc : G.Connected)
    (cap : (univ.image (distEven G)).max' (by simp) ≤ 1+G.secondSmallestDegree)
    (three : G.vertexConnectivity=3) (roomOrder : 4*G.secondSmallestDegree+4 < Fintype.card V)
    (rows : ∀ {A B S : Finset V}, Graph189CutSides.CutSides G A B S → S.card=G.vertexConnectivity →
      (A.filter (fun a => G.secondSmallestDegree ≤ G.degree a)).card≤
        (B.filter (fun b => G.secondSmallestDegree ≤ G.degree b)).card → PortQuotas G A B S) : False := by
  classical
  let k := G.secondSmallestDegree
  let H (P : Finset V) := P.filter (fun v => k ≤ G.degree v)
  have room : G.vertexConnectivity < Fintype.card V-1 := by omega
  have point (v : V) : G.distEven v≤1+G.secondSmallestDegree :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have deletion (z : V) : (G.induce {v : V | v≠z}).Connected := by
    have same : {v : V | v∉({z} : Finset V)} = {v : V | v≠z} := by ext v; simp
    rw [←same]
    apply Graph189CutSides.connected_after_smaller_deletion (G:=G) ({z} : Finset V)
    simp [three]
  have uniform (W F T : Finset V) (cut : Graph189CutSides.CutSides G W F T)
      (eq : T.card=G.vertexConnectivity) (orientation : (H W).card≤(H F).card) :=
    (ports_of_quotas hc cut eq (eq.trans three) deletion point roomOrder (rows cut eq orientation)).2.2
  obtain ⟨U,F,S,minimum,sides⟩ := Graph189GraphPopulation.minimum_sides (G:=G) room
  have select : ∃ A B : Finset V, Graph189CutSides.CutSides G A B S ∧ (H A).card≤(H B).card := by
    rcases le_total (H U).card (H F).card with h|h
    · exact ⟨U,F,sides,h⟩
    · exact ⟨F,U,sides.swap,h⟩
  obtain ⟨A,B,cut,orient⟩ := select
  have ss := minimum.trans three
  obtain ⟨common,full,_⟩ := ports_of_quotas hc cut minimum ss deletion point roomOrder (rows cut minimum orient)
  obtain ⟨i,hi,all⟩ := common
  obtain ⟨a,aa,ah,whole⟩ := full
  have giant := (rows cut minimum orient).1
  have many : S.card*G.secondSmallestDegree < (H B).card := by
    rw [ss]
    exact_mod_cast giant
  have point' (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by have h := point v; omega
  obtain ⟨j,_,b,hb,bh,support,enough⟩ := Graph189FullLabelExit.full_exit hc cut point'
    (by omega) many aa ah whole hi all
  exact Graph189FourCut.private_recut hc cut minimum point (by omega) hb bh support enough uniform
end Graph189ThreeCut
end
-- Source module Graph189LargeThree
section
open SimpleGraph Finset
namespace Graph189LargeThree
theorem population {k x y : ℤ} (hk : 22 ≤ k) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hs : 5*k-8 ≤ x+y) (hp : x*y ≤ k*x+3*k*k) :
    3*k < y ∧ 9*k-15+x<3*y ∧ (x ≤ k → 6*k+x<2*y) := by
  have yy := mul_nonneg hx (sub_nonneg.mpr hxy)
  have upper : 13*x ≤ 30*k := by
    by_contra! h
    have q := mul_nonneg (show 0≤13*x-30*k by omega) (show 0≤13*x+17*k by omega)
    nlinarith only [q,yy,hp,sq_nonneg (k-1),hk]
  have small : x ≤ k+5 := by
    by_contra! h
    have q := mul_nonneg (show 0 ≤ x-k-6 by omega) (show 0≤3*k-14-x by omega)
    have t := mul_nonneg hx (show 0 ≤ x+y-5*k+8 by omega)
    nlinarith only [q,t,hp,hk]
  omega
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem three (hc : G.Connected) (point : ∀v, G.distEven v≤1+G.secondSmallestDegree)
    (lo : 22 ≤ G.secondSmallestDegree) (floor : 5*G.secondSmallestDegree-4 ≤ Fintype.card V)
    (conn : G.vertexConnectivity=3) : ∃a b,∃p : G.Walk a b,p.IsHamiltonian := by
  classical
  exfalso
  have cap := Finset.max'_le (univ.image (distEven G)) (by simp) (1+G.secondSmallestDegree) (fun x hx => by
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx; exact point v)
  apply Graph189ThreeCut.excludes_from_quotas hc cap conn (by omega)
  intro A B S cut sm orient
  let k := G.secondSmallestDegree
  let X := A.filter (fun v => k ≤ G.degree v)
  let Y := B.filter (fun v => k ≤ G.degree v)
  have three := sm.trans conn
  have smaller (T : Finset V) (lt : T.card < S.card) :=
    Graph189CutSides.connected_after_smaller_deletion (G:=G) T (lt.trans_eq sm)
  have prod := cut.high_product hc smaller point
  change X.card*Y.card ≤ X.card*k+S.card*(k*k) at prod
  rw [three] at prod
  have prod' : (X.card:ℤ)*Y.card ≤ k*X.card+3*(k:ℤ)*k := by
    exact_mod_cast (show X.card*Y.card ≤ k*X.card+3*k*k by simpa only [Nat.mul_comm X.card k,Nat.mul_assoc] using prod)
  have total := Graph189MinimumQuotas.high_population_lower cut
  change (Fintype.card V:ℤ)-S.card-1 ≤ (X.card:ℤ)+Y.card at total
  rw [three] at total
  change 22 ≤ k at lo
  change 5*k-4 ≤ Fintype.card V at floor
  obtain ⟨big,bound,last⟩ := population (by exact_mod_cast lo) (Int.natCast_nonneg X.card)
    (show (X.card:ℤ) ≤ Y.card by exact_mod_cast orient) (by omega) prod'
  refine ⟨big,Or.inl bound,?_⟩
  intro i hi all
  obtain ⟨b,hb,bi⟩ := (cut.contacts_of_minimum smaller hi).2
  have few := Graph189PortDifference.common_label_capacity hc cut (X:=X) (filter_subset _ _)
    (fun v hv => all v (mem_filter.mp hv).1 (mem_filter.mp hv).2) hb bi
    (fun v => by simpa only [Nat.add_comm 1] using point v)
  have h := last (by exact_mod_cast few)
  change 6*(k:ℤ)+X.card<2*(Y.card:ℤ)+2
  omega
end Graph189LargeThree
end
theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro V _ _ _ G _ hc point hk n conn
  exact Graph189LargeThree.three hc point hk n conn
