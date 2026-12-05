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
-- Source module Graph189WedgeOrder
section
namespace Graph189WedgeOrder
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
theorem wedge_order_with_overlap (hc : G.Connected) {x y z : V} (hxy : G.Adj x y) (hxz : G.Adj x z)
    (_hyz : ¬G.Adj y z) {k : ℕ} (cap : ∀ v, G.distEven v ≤ k+1) :
    let N := G.neighborFinset x
    let C := G.neighborFinset y ∩ G.neighborFinset z
    let E (v : V) := univ.filter (fun w => Even (G.dist v w))
    Fintype.card V + (k+1)*((N ∪ (G.neighborFinset y ∪ G.neighborFinset z)).card) +
      (C.card-((C∩N).card+1)) + ((E y∪E z)∩E x).card ≤
        3*k+2+k*(G.degree x+G.distEven x)+G.degree y+G.degree z := by
  classical
  let E (v : V) := Finset.univ.filter (fun w => Even (G.dist v w))
  let X := G.neighborFinset x
  let Y := G.neighborFinset y
  let Z := G.neighborFinset z
  let S := Y ∪ Z
  let U := X ∪ S
  let Q := X \ S
  let C := Y ∩ Z
  let I := C ∩ X
  let A := E x \ S
  let T := univ.filter (fun w => 3 ≤ G.dist x w ∧ 3 ≤ G.dist y w ∧ 3 ≤ G.dist z w ∧ ¬Even (G.dist x w))
  have ecap (v : V) : (E v).card ≤ k+1 := cap v
  have memN (v w : V) : w ∈ G.neighborFinset v ↔ G.Adj v w := G.mem_neighborFinset v w
  have near_even (a v w : V) (ha : G.Adj a v) (hw : G.Adj v w) (hn : ¬G.Adj a w) : w ∈ E a := by
    have h := hc.dist_triangle (u:=a) (v:=v) (w:=w)
    rw [dist_eq_one_iff_adj.mpr ha, dist_eq_one_iff_adj.mpr hw] at h
    have hne : G.dist a w ≠ 1 := fun hh => hn (dist_eq_one_iff_adj.mp hh)
    exact mem_filter.mpr ⟨mem_univ _,by rw [Nat.even_iff]; omega⟩
  have scset : S \ X ⊆ E x := by
    intro v hv
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hv
    have hna : ¬G.Adj x v := fun hh => hn ((memN _ _).mpr hh)
    rcases mem_union.mp hs with hy|hz
    · exact near_even x y v hxy ((memN _ _).mp hy) hna
    · exact near_even x z v hxz ((memN _ _).mp hz) hna
  have ac : A.card + U.card ≤ G.distEven x + G.degree x := by
    have dj : Disjoint A (S \ X) := by
      rw [Finset.disjoint_left]
      exact fun _ ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
    have sub : A ∪ (S \ X) ⊆ E x := by
      intro v hv
      exact (mem_union.mp hv).elim (fun ha => (mem_sdiff.mp ha).1) (fun hb => scset hb)
    have h := card_le_card sub
    rw [card_union_of_disjoint dj] at h
    have hc1 := Finset.card_sdiff_add_card_inter S X
    have hc2 := Finset.card_union_add_card_inter X S
    rw [Finset.inter_comm S X] at hc1
    have hd : X.card = G.degree x := G.card_neighborFinset_eq_degree x
    change _ ≤ G.distEven x at h
    change _ + (X ∪ S).card ≤ _
    omega
  have qc : Q.card + G.degree y + G.degree z = U.card + C.card := by
    have h1 := Finset.card_sdiff_add_card_inter X S
    have h2 := Finset.card_union_add_card_inter X S
    have h3 := Finset.card_union_add_card_inter Y Z
    have hy : Y.card = G.degree y := G.card_neighborFinset_eq_degree y
    have hz : Z.card = G.degree z := G.card_neighborFinset_eq_degree z
    change S.card+C.card=Y.card+Z.card at h3
    change (X \ S).card+_+_=(X ∪ S).card+C.card
    omega
  have ics : I.card + 1 ≤ C.card := by
    have notI : x ∉ I := fun h => (G.loopless.irrefl x) ((memN _ _).mp (mem_inter.mp h).2)
    have sub : insert x I ⊆ C := by
      intro b hb
      rcases mem_insert.mp hb with rfl|hh
      · exact mem_inter.mpr ⟨(memN _ _).mpr hxy.symm,(memN _ _).mpr hxz.symm⟩
      · exact (mem_inter.mp hh).1
    have hh := card_le_card sub
    rwa [card_insert_of_notMem notI] at hh
  have qs : Q ⊆ E y ∩ E z := by
    intro w hw
    obtain ⟨hh,hn⟩ := mem_sdiff.mp hw
    exact mem_inter.mpr ⟨near_even y x w hxy.symm ((memN _ _).mp hh)
      (fun h => hn (mem_union_left _ ((memN _ _).mpr h))),
      near_even z x w hxz.symm ((memN _ _).mp hh)
      (fun h => hn (mem_union_right _ ((memN _ _).mpr h)))⟩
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
    obtain ⟨hx,hy,hz,ho⟩ := (mem_filter.mp hw).2
    obtain ⟨a,ha,haw⟩ := predecessor (G := G) (x := x) (z := w) (j := G.dist x w-1) (by omega)
    have he : Even (G.dist x a) := by rw [Nat.even_iff] at ho ⊢; omega
    have naux (v : V) (hf : 3 ≤ G.dist v w) (hh : G.Adj v a) : False := by
      have ht := hc.dist_triangle (u := v) (v := a) (w := w)
      rw [dist_eq_one_iff_adj.mpr hh,dist_eq_one_iff_adj.mpr haw] at ht
      omega
    have hs : a ∉ S := by
      intro h
      rcases mem_union.mp h with yy|zz
      · exact naux y hy ((memN _ _).mp yy)
      · exact naux z hz ((memN _ _).mp zz)
    exact mem_biUnion.mpr ⟨a,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,he⟩,hs⟩,
      mem_filter.mpr ⟨hw,haw,by omega⟩⟩
  have tc : T.card ≤ k*A.card := calc
    T.card ≤ (A.biUnion row).card := card_le_card tr
    _ ≤ ∑ a ∈ A, (row a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ A, k := Finset.sum_le_sum fun a _ => rcap a
    _ = _ := by simp [Nat.mul_comm]
  have all : univ ⊆ (((E y ∪ E z) ∪ E x) ∪ I) ∪ T := by
    intro v _
    by_cases ey : Even (G.dist y v)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,ey⟩))))
    by_cases ez : Even (G.dist z v)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,ez⟩))))
    by_cases ex : Even (G.dist x v)
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,ex⟩)))
    have y1 := hc.dist_triangle (u:=x) (v:=y) (w:=v)
    have y2 := hc.dist_triangle (u:=y) (v:=x) (w:=v)
    have z1 := hc.dist_triangle (u:=x) (v:=z) (w:=v)
    have z2 := hc.dist_triangle (u:=z) (v:=x) (w:=v)
    rw [dist_eq_one_iff_adj.mpr hxy] at y1
    rw [dist_eq_one_iff_adj.mpr hxy.symm] at y2
    rw [dist_eq_one_iff_adj.mpr hxz] at z1
    rw [dist_eq_one_iff_adj.mpr hxz.symm] at z2
    have ox := ex
    rw [Nat.even_iff] at ox ey ez
    by_cases hl : 3 ≤ G.dist x v
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hl,by omega,by omega,ex⟩)
    · have nx (a : V) (h : G.dist a v = 1) := (memN a v).mpr (dist_eq_one_iff_adj.mp h)
      exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨mem_inter.mpr ⟨nx y (by omega),nx z (by omega)⟩,nx x (by omega)⟩))
  have count := card_le_card all
  rw [card_univ] at count
  have h1 := Finset.card_union_add_card_inter (E y) (E z)
  have h2 := Finset.card_union_add_card_inter (E y ∪ E z) (E x)
  have h3 := Finset.card_union_le ((E y ∪ E z) ∪ E x) I
  have h4 := Finset.card_union_le (((E y ∪ E z) ∪ E x) ∪ I) T
  have h5 := card_le_card qs
  have ecx := ecap x
  have ecy := ecap y
  have ecz := ecap z
  have hh : Fintype.card V + Q.card + (C.card-(I.card+1)) + ((E y∪E z)∩E x).card ≤ 3*k+2+C.card + k*A.card := by omega
  have hm := Nat.mul_le_mul_left k ac
  rw [Nat.mul_add, Nat.add_comm (G.distEven x) (G.degree x)] at hm
  change Fintype.card V + (k+1)*U.card + (C.card-(I.card+1)) + ((E y∪E z)∩E x).card ≤ _
  rw [Nat.add_mul, Nat.one_mul]
  omega
theorem wedge_order (hc : G.Connected) {x y z : V} (hxy : G.Adj x y) (hxz : G.Adj x z)
    (_hyz : ¬G.Adj y z) {k : ℕ} (cap : ∀ v, G.distEven v ≤ k+1) :
    Fintype.card V + (k+1) * ((G.neighborFinset x ∪
        (G.neighborFinset y ∪ G.neighborFinset z)).card) ≤
        3*k+2 + k*(G.degree x + G.distEven x) + G.degree y + G.degree z := by
  have bound := wedge_order_with_overlap hc hxy hxz _hyz cap
  dsimp only at bound
  omega
end Graph189WedgeOrder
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
-- Source module Graph189CrossBoundaryProduct
section
open SimpleGraph Finset
namespace Graph189CrossBoundaryProduct
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
omit [Fintype V] in
private theorem counted_pairs (hc : G.Connected) (A B S : Finset V)
    (source : Disjoint A S) (target : Disjoint B S)
    (diam : ∀ x ∈ A, ∀ y ∈ B, G.dist x y ≤ 4)
    (through : ∀ x ∈ A, ∀ y ∈ B, ∃ i ∈ S, G.dist x y = G.dist x i + G.dist i y)
    : A.card * B.card ≤ (∑ x ∈ A, (B.filter (fun y => Even (G.dist x y))).card) + ∑ i ∈ S,
      ((A.filter (fun x => G.dist x i = 1)).card * (B.filter (fun y => G.dist i y = 2)).card +
       (A.filter (fun x => G.dist x i = 2)).card * (B.filter (fun y => G.dist i y = 1)).card) := by
  classical
  let EvenRow (x : V) := B.filter (fun y => Even (G.dist x y))
  let Cross (i : V) :=
    (A.filter (fun x => G.dist x i = 1) ×ˢ B.filter (fun y => G.dist i y = 2)) ∪
    (A.filter (fun x => G.dist x i = 2) ×ˢ B.filter (fun y => G.dist i y = 1))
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
    simp [EvenRow]
  · apply le_trans card_biUnion_le
    apply Finset.sum_le_sum
    intro i hi
    simpa only [Cross, card_product] using
      (card_union_le
        (A.filter (fun x => G.dist x i = 1) ×ˢ B.filter (fun y => G.dist i y = 2))
        (A.filter (fun x => G.dist x i = 2) ×ˢ B.filter (fun y => G.dist i y = 1)))
private theorem charged_cut [DecidableRel G.Adj] (hc : G.Connected) (A B S : Finset V)
    (separate : Disjoint A B) (source : Disjoint A S) (target : Disjoint B S)
    (diam : ∀ x ∈ A, ∀ y ∈ B, G.dist x y ≤ 4)
    (cut : ∀ x ∈ A, ∀ y ∈ B, ∀ p : G.Walk x y, ∃ i ∈ S, i ∈ p.support)
    (wa : ∀ i ∈ S, ∃ w, G.Adj w i ∧ w ∉ A ∧ ∀ v ∈ A, ¬G.Adj w v)
    (wb : ∀ i ∈ S, ∃ w, G.Adj w i ∧ w ∉ B ∧ ∀ v ∈ B, ¬G.Adj w v)
    (k : ℕ) (cap : ∀ u, G.distEven u ≤ k+1)
    (debit : ∀ x∈A, (B.filter (fun y => Even (G.dist x y))).card+S.card ≤ k+(S.filter (G.Adj x)).card) :
    A.card*B.card + A.card*S.card ≤ A.card*k + S.card*(k*k) + S.card*k := by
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
  let R (x : V) := (B.filter (fun y => Even (G.dist x y))).card
  let labels (x : V) := S.filter (G.Adj x)
  have edges : (∑ x ∈ A, (labels x).card) = ∑ i ∈ S, (A.filter (fun x => G.Adj x i)).card := by
    simp only [labels, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  have edge_budget : (∑ i ∈ S, (A.filter (fun x => G.Adj x i)).card) ≤ S.card*k := by
    calc
      _ ≤ ∑ _i ∈ S,k := Finset.sum_le_sum fun i hi => by
        simpa only [dist_comm (u:=i), dist_eq_one_iff_adj] using pairQuota i A (wa i hi)
      _ = _ := by simp
  have even_charge := Finset.sum_le_sum debit
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at even_charge
  have cover := counted_pairs hc A B S source target diam through
  have odd_charge : (∑ i ∈ S,
      ((A.filter (fun x => G.dist x i = 1)).card * (B.filter (fun y => G.dist i y = 2)).card +
      (A.filter (fun x => G.dist x i = 2)).card * (B.filter (fun y => G.dist i y = 1)).card)) ≤
      S.card*(k*k) := by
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
  rw [←edges] at edge_budget
  change (∑ x ∈ A,R x)+A.card*S.card ≤ A.card*k+(∑ x ∈ A, (labels x).card) at even_charge
  change A.card*B.card ≤ (∑ x ∈ A,R x)+_ at cover
  omega
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {A B S : Finset V} [Nontrivial V] [DecidableRel G.Adj]
theorem high_product (sides : Graph189CutSides.CutSides G A B S) (hc : G.Connected)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {u : V | u ∉ T}).Connected)
    (cap : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree) :
    (A.filter (fun x => G.secondSmallestDegree ≤ G.degree x)).card *
      (B.filter (fun x => G.secondSmallestDegree ≤ G.degree x)).card +
        (A.filter (fun x => G.secondSmallestDegree ≤ G.degree x)).card * S.card ≤
    (A.filter (fun x => G.secondSmallestDegree ≤ G.degree x)).card * G.secondSmallestDegree +
      S.card * (G.secondSmallestDegree * G.secondSmallestDegree) + S.card * G.secondSmallestDegree := by
  classical
  let H (v : V) := G.secondSmallestDegree ≤ G.degree v
  let X := A.filter H
  let Y := B.filter H
  have left : X ⊆ A := filter_subset _ _
  have right : Y ⊆ B := filter_subset _ _
  have cap' (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    simpa only [Nat.add_comm 1] using cap v
  refine charged_cut hc X Y S (sides.apart.mono left right)
    (sides.left_cut.mono_left left) (sides.right_cut.mono_left right) ?_ ?_ ?_ ?_ _ cap' ?_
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
  · exact fun x hx => Graph189BoundaryDebit.even_quota hc sides smaller cap' right (left hx)
end Graph189CrossBoundaryProduct
end
-- Source module Graph189FourCutSaturationTable
section
namespace Graph189FourCutSaturationTable
def level (k x y : ℕ) : ℕ :=
  if 2*k+1 < y then k-2 else
  if 2*k < y ∨ (k < y ∧ 9*k < x+4*y) then k-1 else k
theorem level_order {k x y : ℕ} (xy : x ≤ y) : level k x y ≤ level k y x := by
  unfold level
  split_ifs <;> omega
def Charge (k x y : ℕ) : Prop :=
  let u := level k x y
  let v := level k y x
  x*y+4*x ≤ k*x+x+4*k*v ∨
    x*y+4*x+(v-u)*(y-k-2*v) ≤ k*x+4*u+4*k*v
def Good (k x y : ℕ) : Prop :=
  4*k < y ∧ 16*k+x<4*y+44 ∧ (x ≤ k → 12*k+x<3*y+12)
instance (k x y : ℕ) : Decidable (Charge k x y) := by unfold Charge; infer_instance
instance (k x y : ℕ) : Decidable (Good k x y) := by unfold Good; infer_instance
private def start (k x : ℕ) := max x (6*k-24-x)
private def row (k x : ℕ) : Bool :=
  (List.range (4*k+x/2+1-start k x)).all fun j =>
    let y := start k x+j
    decide (x*(y+4) ≤ k*x+4*k*(k+1) → (k < x → Charge k x y) → Good k x y)
private def valid (k : ℕ) := (List.range (4*k+1)).all (row k)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem table : (List.range 3).all (fun i => valid (33+i))=true := by decide
theorem quotas {k x y : ℕ} (lo : 33 ≤ k) (hi : k≤35) (xy : x ≤ y)
    (order : 6*k ≤ x+y+24) (base : x*(y+4) ≤ k*x+4*k*(k+1))
    (charge : k < x → Charge k x y) : Good k x y := by
  have bound : x≤4*k := by
    by_contra! high
    have a := Nat.mul_le_mul_left x (show 4*k+1 ≤ y by omega)
    have b := Nat.mul_le_mul_left k (show 4*k+1 ≤ x by omega)
    nlinarith only [a,b,base,high,Nat.zero_le (k*k)]
  by_cases large : 4*k+x/2 < y
  · unfold Good
    omega
  have h := List.all_eq_true.mp table (k-33) (List.mem_range.mpr (by omega))
  rw [show 33+(k-33)=k by omega] at h
  have hx := List.all_eq_true.mp h x (List.mem_range.mpr (by omega))
  have floor : start k x ≤ y := max_le xy (by omega)
  have iy : y-start k x<4*k+x/2+1-start k x := by omega
  have hy := List.all_eq_true.mp hx (y-start k x) (List.mem_range.mpr iy)
  have e : start k x+(y-start k x)=y := by omega
  simp only [e,decide_eq_true_eq] at hy
  exact hy base charge
end Graph189FourCutSaturationTable
end
-- Source module Graph189FourDegreeTable
section
namespace Graph189FourDegreeTable
open Graph189FourCutSaturationTable
def maxDeg (k : ℕ) := if k=31 then 34 else 36
def rowCap (k : ℕ) := if k=31 then 970 else 1035
theorem single {k a b u v : ℕ} (lo : 31 ≤ k) (hi : k≤32)
    (aMax : a+2 ≤ k) (bMax : b+2 ≤ k) (both : a+b ≤ maxDeg k) (room : u+v ≤ k) :
    a+(a*v+u*b)+(2*b+(if a+4 ≤ k+1 then 2 else 1)*v) ≤ rowCap k := by
  let w : ℕ := if a+4 ≤ k+1 then 2 else 1
  change a+(a*v+u*b)+(2*b+w*v) ≤ rowCap k
  have h : a*v+u*b+w*v ≤ k*max (a+w) b := by
    have one := Nat.mul_le_mul_right v (le_max_left (a+w) b)
    have two := Nat.mul_le_mul_left u (le_max_right (a+w) b)
    have three := Nat.mul_le_mul_right (max (a+w) b) room
    nlinarith only [one,two,three]
  have range : k=31 ∨ k=32 := by omega
  rcases range with rfl|rfl <;> norm_num [maxDeg,rowCap] at both ⊢ <;>
    dsimp only [w] at * <;> split_ifs at * <;> omega
def Necessary (k x y : ℕ) := maxDeg k+2 < x → x*(y+4)+2*y ≤ k*x+4*rowCap k
instance (k x y : ℕ) : Decidable (Necessary k x y) := by unfold Necessary; infer_instance
private def floor (k x : ℕ) := max x (6*k-24-x)
private def row (k x : ℕ) : Bool :=
  (List.range (4*k+x/2+1-floor k x)).all fun j =>
    let y := floor k x+j
    decide (x*(y+4) ≤ k*x+4*k*(k+1) → (k < x → Charge k x y) → Necessary k x y → Good k x y)
private def valid (k : ℕ) := (List.range (4*k+1)).all (row k)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem table : valid 31=true ∧ valid 32=true := by decide
theorem quotas {k x y : ℕ} (lo : 31 ≤ k) (hi : k≤32) (xy : x ≤ y)
    (order : 6*k ≤ x+y+24) (base : x*(y+4) ≤ k*x+4*k*(k+1))
    (charge : k < x → Charge k x y) (extra : Necessary k x y) : Good k x y := by
  have bound : x≤4*k := by
    by_contra! high
    have a := Nat.mul_le_mul_left x (show 4*k+1 ≤ y by omega)
    have b := Nat.mul_le_mul_left k (show 4*k+1 ≤ x by omega)
    nlinarith only [a,b,base,high,Nat.zero_le (k*k)]
  by_cases large : 4*k+x/2 < y
  · unfold Good
    omega
  have h : valid k=true := by rcases (show k=31 ∨ k=32 by omega) with rfl|rfl; exact table.1; exact table.2
  have hx := List.all_eq_true.mp h x (List.mem_range.mpr (by omega))
  have start : floor k x ≤ y := max_le xy (by omega)
  have iy : y-floor k x<4*k+x/2+1-floor k x := by omega
  have hy := List.all_eq_true.mp hx (y-floor k x) (List.mem_range.mpr iy)
  have e : floor k x+(y-floor k x)=y := by omega
  simp only [e,decide_eq_true_eq] at hy
  exact hy base charge extra
end Graph189FourDegreeTable
end
-- Source module Graph189HighThirdLayer
section
namespace Graph189HighThirdLayer
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
noncomputable def highThird (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : Finset V :=
  univ.filter fun y => G.dist x y = 3 ∧ G.secondSmallestDegree ≤ G.degree y
theorem cover_of_high (hc : G.Connected)
    (cap : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    (x : V) (hx : G.secondSmallestDegree ≤ G.degree x) :
    Fintype.card V ≤ G.degree x + G.secondSmallestDegree + 2 + (highThird G x).card := by
  classical
  obtain ⟨z,hz⟩ := G.exists_minimal_degree_vertex
  have high (y : V) (hy : y ≠ z) : G.secondSmallestDegree ≤ G.degree y := by
    rcases degree_pair (G := G) y z hy with h | h
    · exact h
    · exact h.trans (hz ▸ G.minDegree_le_degree y)
  have cap' (v : V) : G.distEven v ≤ G.secondSmallestDegree + 1 := by
    simpa only [Nat.add_comm 1] using cap v
  let E := univ.filter (fun y => Even (G.dist x y))
  let A := G.neighborFinset x
  let C := highThird G x
  have cover : (univ : Finset V) ⊆ insert z (A ∪ E ∪ C) := by
    intro y _
    by_cases hz' : y = z
    · exact mem_insert.mpr (Or.inl hz')
    apply mem_insert.mpr
    right
    by_cases he : Even (G.dist x y)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,he⟩))
    by_cases hadj : G.Adj x y
    · exact mem_union_left _ (mem_union_left _ ((G.mem_neighborFinset x y).mpr hadj))
    have h5 := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u := x) (v := y)).trans
      (diameter_le_five hc cap)
    have hne5 : G.dist x y ≠ 5 := by
      intro h
      rcases five_endpoints hc cap' x y h with h | h
      · exact (not_lt_of_ge hx) h
      · exact (not_lt_of_ge (high y hz')) h
    have hne1 : G.dist x y ≠ 1 := fun h => hadj (dist_eq_one_iff_adj.mp h)
    rw [Nat.even_iff] at he
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by omega, high y hz'⟩)
  have h1 := card_le_card cover
  have h2 := Finset.card_insert_le z (A ∪ E ∪ C)
  have h3 := Finset.card_union_le (A ∪ E) C
  have h4 := Finset.card_union_le A E
  have hE : E.card ≤ 1 + G.secondSmallestDegree := cap x
  have hA : A.card = G.degree x := G.card_neighborFinset_eq_degree x
  change Fintype.card V ≤ (insert z (A ∪ E ∪ C)).card at h1
  change Fintype.card V ≤ G.degree x + G.secondSmallestDegree + 2 + C.card
  omega
theorem card_highThird_at_max (hc : G.Connected)
    (hcap : (univ.image (distEven G)).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (x : V) (hx : G.degree x = G.maxDegree) :
    Fintype.card V - G.maxDegree - G.secondSmallestDegree - 2 ≤ (highThird G x).card := by
  classical
  have cap (v : V) : G.distEven v ≤ 1 + G.secondSmallestDegree :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans hcap
  obtain ⟨a,b,hab⟩ := exists_pair_ne V
  have kd : G.secondSmallestDegree ≤ G.maxDegree := by
    rcases degree_pair (G := G) a b hab with h | h
    · exact h.trans (G.degree_le_maxDegree a)
    · exact h.trans (G.degree_le_maxDegree b)
  have h := cover_of_high hc cap x (hx ▸ kd)
  omega
end Graph189HighThirdLayer
end
-- Source module Graph189RetainedWidth
section
open SimpleGraph Finset
namespace Graph189RetainedWidth
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem union_lower {a b c : V} (hab : G.Adj b a) (hbc : G.Adj b c)
    (hne : a ≠ c) (hac : ¬G.Adj a c) :
    G.degree a + G.degree c + 2 ≤
      (G.neighborFinset b ∪ (G.neighborFinset a ∪ G.neighborFinset c)).card +
      (G.neighborFinset a ∩ G.neighborFinset c).card := by
  classical
  let S := G.neighborFinset a ∪ G.neighborFinset c
  have ha : a ∉ S := by
    intro h
    rcases Finset.mem_union.mp h with h|h
    · exact G.loopless.irrefl a ((G.mem_neighborFinset _ _).mp h)
    · exact hac ((G.mem_neighborFinset _ _).mp h).symm
  have hc : c ∉ S := by simp [S, G.mem_neighborFinset, hac]
  have ha' : a ∉ insert c S := by simp [hne, ha]
  have sub : insert a (insert c S) ⊆ G.neighborFinset b ∪ S := by
    intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact mem_union_left _ ((G.mem_neighborFinset _ _).mpr hab)
    rcases mem_insert.mp hu with rfl|hu
    · exact mem_union_left _ ((G.mem_neighborFinset _ _).mpr hbc)
    · exact mem_union_right _ hu
  have h := card_le_card sub
  rw [card_insert_of_notMem ha', card_insert_of_notMem hc] at h
  have hh := card_union_add_card_inter (G.neighborFinset a) (G.neighborFinset c)
  rw [G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hh
  change S.card + _ = _ at hh
  change _ ≤ (G.neighborFinset b ∪ S).card + _
  omega
theorem geodesic_degree_width (hc : G.Connected) {x i j y : V}
    (hxi : G.Adj x i) (hij : G.Adj i j) (hjy : G.Adj j y) (hxy : G.dist x y = 3)
    {k : ℕ} (cap : ∀ v, G.distEven v ≤ k+1) :
    2 * Fintype.card V + k*(G.degree x + G.degree y) ≤
      4*k + 2*k*k + (k+1)*((G.neighborFinset x ∩ G.neighborFinset j).card +
           (G.neighborFinset y ∩ G.neighborFinset i).card) := by
  have dx := hc.dist_triangle (u:=x) (v:=i) (w:=y)
  have dy := hc.dist_triangle (u:=x) (v:=j) (w:=y)
  rw [hxy, dist_eq_one_iff_adj.mpr hxi] at dx
  rw [hxy, dist_eq_one_iff_adj.mpr hjy] at dy
  have nxj : ¬G.Adj x j := by
    intro hh
    rw [dist_eq_one_iff_adj.mpr hh] at dy
    omega
  have nyi : ¬G.Adj y i := by
    intro hh
    rw [dist_eq_one_iff_adj.mpr hh.symm] at dx
    omega
  have hxj : x ≠ j := by rintro rfl; simp at dy
  have hyi : y ≠ i := by rintro rfl; simp at dx
  have w₁ := Graph189WedgeOrder.wedge_order hc hxi.symm hij nxj cap
  have w₂ := Graph189WedgeOrder.wedge_order hc hjy hij.symm nyi cap
  have u₁ := Nat.mul_le_mul_left (k+1) (union_lower hxi.symm hij hxj nxj)
  have u₂ := Nat.mul_le_mul_left (k+1) (union_lower hjy hij.symm hyi nyi)
  have e₁ := Nat.mul_le_mul_left k (cap i)
  have e₂ := Nat.mul_le_mul_left k (cap j)
  nlinarith only [w₁,w₂,u₁,u₂,e₁,e₂]
end Graph189RetainedWidth
end
-- Source module Graph189ColumnCancel
section
open SimpleGraph Finset
namespace Graph189ColumnCancel
variable {V : Type*} [Fintype V] [DecidableEq V]
omit [Fintype V] [DecidableEq V] in
private theorem switch (A B : Finset V) (r : V → V → Prop) [DecidableRel r] :
    (∑ a ∈ A, (B.filter (fun b => r a b)).card) =
      ∑ b ∈ B, (A.filter (fun a => r a b)).card := by
  simp only [card_eq_sum_ones, sum_filter]
  exact sum_comm
omit [Fintype V] [DecidableEq V] in
theorem cancel {G : SimpleGraph V} [DecidableRel G.Adj] (A B C : Finset V) (k w : ℕ)
    (row : ∀ a ∈ A, (C.filter (fun y => G.dist a y = 2)).card +
        (B.filter (fun b => G.dist a b ≤ 2)).card ≤ k)
    (col : ∀ b ∈ B, (C.filter (fun y => G.Adj b y)).card ≤
        (A.filter (fun a => G.dist a b ≤ 2)).card)
    (width : ∀ y ∈ C, w ≤ (A.filter (fun a => G.dist a y = 2)).card +
        (B.filter (fun b => G.Adj b y)).card) :
    w * C.card ≤ k * A.card := by
  classical
  have h := sum_le_sum width
  have r := sum_le_sum row
  have c := sum_le_sum col
  rw [sum_add_distrib] at h r
  rw [←switch A C (fun a y => G.dist a y = 2), ←switch B C G.Adj] at h
  rw [←switch A B (fun a b => G.dist a b ≤ 2)] at c
  simpa [Nat.mul_comm] using (show C.card * w ≤ A.card * k by
    simp only [sum_const, smul_eq_mul] at h r
    omega)
variable {G : SimpleGraph V} [DecidableRel G.Adj]
omit [DecidableRel G.Adj] in
private theorem pair_cap (D E : Finset V) (hDE : Disjoint D E) {u : V} {k : ℕ}
    (hd : ∀ v ∈ D, G.dist u v = 2) (he : ∀ v ∈ E, G.dist u v = 2)
    (cap : G.distEven u ≤ k+1) : D.card + E.card ≤ k := by
  classical
  let pos := (univ.filter (fun v => Even (G.dist u v))).erase u
  have hpos : pos.card ≤ k := by
    change (univ.filter (fun v => Even (G.dist u v))).card ≤ k+1 at cap
    have hself : u ∈ univ.filter (fun v => Even (G.dist u v)) := by simp
    dsimp [pos]
    rw [card_erase_of_mem hself]
    omega
  have sub : D ∪ E ⊆ pos := by
    intro v hv
    have two : G.dist u v = 2 := (mem_union.mp hv).elim (hd v) (he v)
    have ne : v ≠ u := by rintro rfl; simp at two
    exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,by rw [two]; decide⟩⟩
  have h := (card_le_card sub).trans hpos
  rwa [card_union_of_disjoint hDE] at h
theorem column (hc : G.Connected) (x b u : V) (C : Finset V) {k : ℕ}
    (root : k ≤ G.degree x) (pred₁ : G.Adj x u) (pred₂ : G.Adj u b)
    (layer : ∀ y ∈ C, G.dist x y = 3) (cap : G.distEven u ≤ k+1) :
    (C.filter (fun y => G.Adj b y)).card + (G.degree x-k) ≤
       ((G.neighborFinset x).filter (fun a => G.dist a b ≤ 2)).card := by
  classical
  let A := G.neighborFinset x
  let D := A.filter (fun a => G.dist u a = 2)
  let E := C.filter (fun y => G.Adj b y)
  have near (a : V) (ha : a ∈ A) : G.dist x a = 1 :=
    dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp ha)
  have one := dist_eq_one_iff_adj.mpr pred₁
  have ub := dist_eq_one_iff_adj.mpr pred₂
  have dd : Disjoint D E := by
    rw [Finset.disjoint_left]
    intro v hv hy
    have h₁ := near _ (mem_filter.mp hv).1
    have h₂ := layer _ (mem_filter.mp hy).1
    omega
  have cp := pair_cap (G:=G) D E dd (fun _ h => (mem_filter.mp h).2) (by
    intro y hy
    obtain ⟨hy,hby⟩ := mem_filter.mp hy
    have hxy := layer _ hy
    have low := hc.dist_triangle (u:=x) (v:=u) (w:=y)
    have up := hc.dist_triangle (u:=u) (v:=b) (w:=y)
    rw [ub,dist_eq_one_iff_adj.mpr hby] at up
    omega) cap
  have sub : A.filter (fun a => ¬G.dist u a = 2) ⊆
      A.filter (fun a => G.dist a b ≤ 2) := by
    intro a ha
    obtain ⟨ha,hne⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨ha,?_⟩
    have hux := dist_eq_one_iff_adj.mpr pred₁.symm
    have up := hc.dist_triangle (u:=u) (v:=x) (w:=a)
    have up' := hc.dist_triangle (u:=a) (v:=u) (w:=b)
    rw [show G.dist a u = G.dist u a from SimpleGraph.dist_comm] at up'
    have hxa := near a ha
    omega
  have part := A.card_filter_add_card_filter_not (fun a => G.dist u a = 2)
  have cardA : A.card = G.degree x := G.card_neighborFinset_eq_degree x
  have bound := card_le_card sub
  change D.card + _ = _ at part
  change E.card + _ ≤ (A.filter _).card
  omega
theorem row_bound_with_deficit (hc : G.Connected) (x a : V) (B C : Finset V) {k : ℕ}
    (hxa : G.Adj x a) (maxd : G.degree a ≤ G.degree x)
    (hB : ∀ b ∈ B, G.dist x b = 2) (hC : ∀ y ∈ C, G.dist x y = 3)
    (cap : G.distEven a ≤ k+1) :
    (C.filter (fun y => G.dist a y = 2)).card +
      (B.filter (fun b => G.dist a b ≤ 2)).card + (G.degree x-G.degree a) ≤ k := by
  classical
  let A := G.neighborFinset x
  let D := A.filter (fun v => G.dist a v = 2)
  let N := A.filter (fun v => ¬G.dist a v = 2)
  let T := B.filter (fun v => G.dist a v ≤ 2)
  let P := T.filter (fun v => G.dist a v = 2)
  let Q := T.filter (fun v => ¬G.dist a v = 2)
  let Y := C.filter (fun v => G.dist a v = 2)
  have near (v : V) (h : v ∈ A) : G.dist x v = 1 :=
    dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp h)
  have hax := dist_eq_one_iff_adj.mpr hxa.symm
  have bd (v : V) (h : v ∈ Q) : G.dist x v = 2 :=
    hB _ (mem_filter.mp (mem_filter.mp h).1).1
  have ad (v : V) (h : v ∈ N.erase a) : G.dist x v = 1 :=
    near _ (mem_filter.mp (mem_erase.mp h).2).1
  have disj : Disjoint (N.erase a) Q := by
    rw [Finset.disjoint_left]
    intro v hv hq
    have := ad _ hv
    have := bd _ hq
    omega
  have nx : x ∉ N.erase a ∪ Q := by
    intro h
    rcases mem_union.mp h with h|h
    · simpa using ad _ h
    · simpa using bd _ h
  have sub : insert x (N.erase a ∪ Q) ⊆ G.neighborFinset a := by
    intro v hv
    apply (G.mem_neighborFinset _ _).mpr
    rcases mem_insert.mp hv with rfl|hv
    · exact hxa.symm
    apply dist_eq_one_iff_adj.mp
    rcases mem_union.mp hv with hv|hv
    · have h₂ := (mem_filter.mp (mem_erase.mp hv).2).2
      have h₃ := hc.dist_triangle (u:=a) (v:=x) (w:=v)
      have h₄ := ad _ hv
      have hz : G.dist a v ≠ 0 := fun eq => (mem_erase.mp hv).1 (hc.dist_eq_zero_iff.mp eq).symm
      omega
    · have h₂ := (mem_filter.mp hv).2
      have h₃ := (mem_filter.mp (mem_filter.mp hv).1).2
      have h₄ := bd _ hv
      have h₅ := dist_eq_one_iff_adj.mpr hxa
      have hz : G.dist a v ≠ 0 := by
        intro eq
        have id := hc.dist_eq_zero_iff.mp eq
        subst v
        omega
      omega
  have size := card_le_card sub
  rw [card_insert_of_notMem nx, card_union_of_disjoint disj, G.card_neighborFinset_eq_degree] at size
  have haN : a ∈ N := mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hxa, by simp⟩
  have erased := card_erase_add_one haN
  have partA : D.card + N.card = A.card := A.card_filter_add_card_filter_not _
  have cA : A.card = G.degree x := G.card_neighborFinset_eq_degree x
  have qd : Q.card + (G.degree x-G.degree a) ≤ D.card := by omega
  have dp : Disjoint D P := by
    rw [Finset.disjoint_left]
    intro v hv hp
    have h₁ := near _ (mem_filter.mp hv).1
    have h₂ := hB _ (mem_filter.mp (mem_filter.mp hp).1).1
    omega
  have dy : Disjoint (D ∪ P) Y := by
    rw [Finset.disjoint_left]
    intro v hp hy
    have h₃ := hC _ (mem_filter.mp hy).1
    rcases mem_union.mp hp with hv|hv
    · have h₁ := near _ (mem_filter.mp hv).1
      omega
    · have h₂ := hB _ (mem_filter.mp (mem_filter.mp hv).1).1
      omega
  have three := pair_cap (G:=G) (D ∪ P) Y dy (by
    intro v hv
    rcases mem_union.mp hv with hv|hv
    · exact (mem_filter.mp hv).2
    · exact (mem_filter.mp hv).2) (fun _ hv => (mem_filter.mp hv).2) cap
  rw [card_union_of_disjoint dp] at three
  have partT : P.card + Q.card = T.card := T.card_filter_add_card_filter_not _
  change Y.card + T.card + (G.degree x-G.degree a) ≤ k
  omega
theorem row_bound (hc : G.Connected) (x a : V) (B C : Finset V) {k : ℕ}
    (hxa : G.Adj x a) (maxd : G.degree a ≤ G.degree x)
    (hB : ∀ b ∈ B, G.dist x b = 2) (hC : ∀ y ∈ C, G.dist x y = 3)
    (cap : G.distEven a ≤ k+1) :
    (C.filter (fun y => G.dist a y = 2)).card +
      (B.filter (fun b => G.dist a b ≤ 2)).card ≤ k := by
  have h := row_bound_with_deficit hc x a B C hxa maxd hB hC cap
  omega
theorem full_column_cancellation (hc : G.Connected) (x : V) (B C : Finset V) {k w : ℕ}
    (hmax : ∀ a, G.degree a ≤ G.degree x) (large : k ≤ G.degree x)
    (hB : ∀ b ∈ B, G.dist x b = 2)
    (pred : ∀ b ∈ B, ∃ u, G.Adj x u ∧ G.Adj u b)
    (hC : ∀ y ∈ C, G.dist x y = 3) (cap : ∀ a, G.distEven a ≤ k+1)
    (width : ∀ y ∈ C, w ≤ ((G.neighborFinset x).filter (fun a => G.dist a y = 2)).card +
        (B.filter (fun b => G.Adj b y)).card) :
    w * C.card ≤ k * G.degree x := by
  rw [←G.card_neighborFinset_eq_degree]
  apply cancel _ _ _ _ _ _ _ width
  · intro a ha
    exact row_bound hc x a B C ((G.mem_neighborFinset _ _).mp ha) (hmax a) hB hC (cap a)
  · intro b hb
    obtain ⟨u,hu,hub⟩ := pred b hb
    have H := column hc x b u C large hu hub hC (cap u)
    omega
theorem geodesic_cost (hc : G.Connected) (x i j y : V) (B : Finset V)
    (allB : ∀ b, G.dist x b = 2 → b ∈ B)
    (hxi : G.Adj x i) (_hij : G.Adj i j) (hjy : G.Adj j y) (far : G.dist x y = 3) :
    (G.neighborFinset x ∩ G.neighborFinset j).card +
      (G.neighborFinset y ∩ G.neighborFinset i).card ≤
        ((G.neighborFinset x).filter (fun a => G.dist a y = 2)).card +
          (B.filter (fun b => G.Adj b y)).card := by
  apply Nat.add_le_add
  · apply card_le_card
    intro a ha
    obtain ⟨hxa,hja⟩ := mem_inter.mp ha
    refine mem_filter.mpr ⟨hxa,?_⟩
    have lower := hc.dist_triangle (u:=x) (v:=a) (w:=y)
    have upper := hc.dist_triangle (u:=a) (v:=j) (w:=y)
    have xa := dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp hxa)
    have aj := dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp hja).symm
    have jy := dist_eq_one_iff_adj.mpr hjy
    omega
  · apply card_le_card
    intro b hb
    obtain ⟨hyb,hib⟩ := mem_inter.mp hb
    have byedge := ((G.mem_neighborFinset _ _).mp hyb).symm
    refine mem_filter.mpr ⟨allB b ?_,byedge⟩
    have lower := hc.dist_triangle (u:=x) (v:=b) (w:=y)
    have upper := hc.dist_triangle (u:=x) (v:=i) (w:=b)
    have xi := dist_eq_one_iff_adj.mpr hxi
    have ib := dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp hib)
    have bdist := dist_eq_one_iff_adj.mpr byedge
    omega
end Graph189ColumnCancel
end
-- Source module Graph189RootWidth
section
namespace Graph189RootWidth
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} {G : SimpleGraph V}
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
def width (n k d : ℕ) : ℕ := (2*n+k*d-(4*k+k*k)+k)/(k+1)
private theorem width_le {n k d t : ℕ}
    (h : 2*n+k*d ≤ 4*k+k*k+(k+1)*t) : width n k d ≤ t := by
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < k+1)).mpr
  have hsub : 2*n+k*d-(4*k+k*k) ≤ (k+1)*t := by omega
  rw [Nat.succ_mul t (k+1), Nat.mul_comm t (k+1)]
  omega
variable [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj]
theorem root_width_bound (hc : G.Connected)
    (hcap : (univ.image (distEven G)).max' (by simp) ≤ 1+G.secondSmallestDegree) :
    width (Fintype.card V) G.secondSmallestDegree G.maxDegree *
      (Fintype.card V - G.maxDegree - G.secondSmallestDegree - 2) ≤
        G.secondSmallestDegree * G.maxDegree := by
  classical
  let k := G.secondSmallestDegree
  let n := Fintype.card V
  obtain ⟨x,hx⟩ := G.exists_maximal_degree_vertex
  let B := univ.filter (fun b => G.dist x b = 2)
  let C := Graph189HighThirdLayer.highThird G x
  have hmax (a : V) : G.degree a ≤ G.degree x := hx ▸ G.degree_le_maxDegree a
  obtain ⟨p,q,hpq⟩ := exists_pair_ne V
  have large : k ≤ G.degree x := by
    rcases degree_pair (G := G) p q hpq with hp | hq
    · exact hp.trans (hmax p)
    · exact hq.trans (hmax q)
  have cap (a : V) : G.distEven a ≤ k+1 := by
    have hh := (le_max' _ _ (mem_image_of_mem (distEven G) (mem_univ a))).trans hcap
    simpa [k,Nat.add_comm] using hh
  have hB (b : V) (hb : b ∈ B) : G.dist x b = 2 := (mem_filter.mp hb).2
  have pred (b : V) (hb : b ∈ B) : ∃ i, G.Adj x i ∧ G.Adj i b := by
    obtain ⟨i,hi,hb'⟩ := predecessor (j := 1) (hB b hb)
    exact ⟨i, dist_eq_one_iff_adj.mp hi, hb'⟩
  have hC (y : V) (hy : y ∈ C) : G.dist x y = 3 := (mem_filter.mp hy).2.1
  have w (y : V) (hy : y ∈ C) :
      width n k (G.degree x) ≤ ((G.neighborFinset x).filter (fun a => G.dist a y = 2)).card +
        (B.filter (fun b => G.Adj b y)).card := by
    obtain ⟨j,hj,hjy⟩ := predecessor (j := 2) (hC y hy)
    obtain ⟨i,hi,hij⟩ := predecessor (j := 1) hj
    have hxi := dist_eq_one_iff_adj.mp hi
    have hw := Graph189RetainedWidth.geodesic_degree_width hc hxi hij hjy (hC y hy) cap
    have hky : k ≤ G.degree y := (mem_filter.mp hy).2.2
    have hdeg := Nat.mul_le_mul_left k hky
    apply le_trans _ (Graph189ColumnCancel.geodesic_cost hc x i j y B
      (fun b hb => mem_filter.mpr ⟨mem_univ b,hb⟩) hxi hij hjy (hC y hy))
    apply width_le
    dsimp only [n]
    nlinarith only [hw,hdeg]
  have pay := Graph189ColumnCancel.full_column_cancellation hc x B C hmax large hB pred hC cap w
  have layer := Graph189HighThirdLayer.card_highThird_at_max hc hcap x hx.symm
  change n - G.maxDegree - k - 2 ≤ C.card at layer
  rw [hx] at layer ⊢
  exact (Nat.mul_le_mul_left (width n k (G.degree x)) layer).trans pay
end Graph189RootWidth
end
-- Source module Graph189RootedOreCount
section
namespace Graph189RootedOreCount
open SimpleGraph Finset
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem bad_wedge_of_successors (u : V) (W : Finset V) (succ : V → V)
    (hn : W.Nonempty) (inj : Set.InjOn succ (↑W : Set V))
    (touch : ∀ w ∈ W, G.Adj u w)
    (miss : ∀ w ∈ W, succ w ≠ u ∧ ¬G.Adj u (succ w))
    (indep : ∀ a ∈ W, ∀ b ∈ W, ¬G.Adj (succ a) (succ b))
    (common : ∀ w ∈ W, ∀ v, G.Adj u v → G.Adj (succ w) v → v ∈ W) :
    ∃ w ∈ W, G.degree u + G.degree (succ w) <
      (G.neighborFinset u ∪ G.neighborFinset w ∪ G.neighborFinset (succ w)).card := by
  classical
  let U := W.image succ
  by_contra! hall
  have row (w : V) (hw : w ∈ W) :
      ((U.filter fun v => G.Adj w v)).card + 1 ≤ ((W.filter fun v => G.Adj v (succ w))).card := by
    let A := G.neighborFinset u
    let B := G.neighborFinset (succ w)
    let C := G.neighborFinset w
    let D := C \ (A ∪ B)
    have hu : D ∪ (A ∪ B) = (A ∪ C) ∪ B := by ext a; simp [D]; tauto
    have dis : Disjoint D (A ∪ B) := by
      rw [Finset.disjoint_left]
      exact fun _ h => (Finset.mem_sdiff.mp h).2
    have join := Finset.card_union_of_disjoint dis
    rw [hu] at join
    have oi := Finset.card_union_add_card_inter A B
    have ah : A.card = G.degree u := G.card_neighborFinset_eq_degree u
    have bh : B.card = G.degree (succ w) := G.card_neighborFinset_eq_degree _
    have localbound := hall w hw
    change ((A ∪ C) ∪ B).card ≤ G.degree u + G.degree (succ w) at localbound
    have bound : D.card ≤ (A ∩ B).card := by omega
    have hsub : insert u ((U.filter fun v => G.Adj w v)) ⊆ D := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · apply Finset.mem_sdiff.mpr
        refine ⟨(G.mem_neighborFinset _ _).mpr (touch w hw).symm,?_⟩
        intro hum
        rcases Finset.mem_union.mp hum with ha | hb
        · exact ((G.mem_neighborFinset _ _).mp ha).ne rfl
        · exact (miss _ hw).2 ((G.mem_neighborFinset _ _).mp hb).symm
      · obtain ⟨hvU,hvA⟩ := Finset.mem_filter.mp hv
        obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hvU
        apply Finset.mem_sdiff.mpr
        refine ⟨(G.mem_neighborFinset _ _).mpr hvA,?_⟩
        intro h
        rcases Finset.mem_union.mp h with ha | hB
        · exact (miss _ hb).2 ((G.mem_neighborFinset _ _).mp ha)
        · exact (indep _ hw _ hb) ((G.mem_neighborFinset _ _).mp hB)
    have hout : u ∉ (U.filter fun v => G.Adj w v) := by
      intro hu
      obtain ⟨b,hb,he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu).1
      exact (miss _ hb).1 he
    have small := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hout] at small
    have other : A ∩ B ⊆ (W.filter fun v => G.Adj v (succ w)) := by
      intro v hv
      obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hv
      have e₁ := (G.mem_neighborFinset _ _).mp h₁
      have e₂ := (G.mem_neighborFinset _ _).mp h₂
      exact Finset.mem_filter.mpr ⟨common _ hw v e₁ e₂,e₂.symm⟩
    exact small.trans (bound.trans (Finset.card_le_card other))
  have rows := Finset.sum_le_sum row
  have dbl : (∑ w ∈ W, (U.filter fun v => G.Adj w v).card) =
      ∑ v ∈ U, (W.filter fun w => G.Adj w v).card := by
    classical
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  have im : (∑ v ∈ U, ((W.filter fun w => G.Adj w v)).card) =
      ∑ w ∈ W, ((W.filter fun v => G.Adj v (succ w))).card := Finset.sum_image inj
  rw [im] at dbl
  rw [Finset.sum_add_distrib] at rows
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at rows
  have pos := hn.card_pos
  omega
end Graph189RootedOreCount
end
-- Source module Graph189RootedPath
section
namespace Graph189RootedPath
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {z u : V}
private theorem bound_list {v : V} (P : G.Walk z v)
    (longest : ∀ {b} (Q : G.Walk z b), Q.IsPath → Q.length ≤ P.length)
    (L : List V) (h : L.head? = some z) (hc : L.IsChain G.Adj) (hn : L.Nodup) :
    L.length ≤ P.support.length := by
  have ne : L ≠ [] := by rintro rfl; simp at h
  have he : L.head ne = z := by simpa [List.head?_eq_some_head ne] using h
  subst z
  let Q := Walk.ofSupport L ne hc
  have qs : Q.support = L := Walk.support_ofSupport _ _
  have qp : Q.IsPath := Walk.IsPath.mk' (qs.symm ▸ hn)
  have le := longest Q qp
  have ql := Q.length_support
  rw [qs] at ql
  have pl := P.length_support
  omega
private def pos (L : List V) (i : ℕ) (d : V) : V := L[i]?.getD d
private theorem pos_eq (L : List V) (i : ℕ) (hi : i < L.length) (d : V) : pos L i d = L[i] := by
  simp [pos,List.getElem?_eq_getElem hi]
private theorem take_last (L : List V) (i : ℕ) (hi : i < L.length) (d : V) :
    (L.take (i+1)).getLast? = some (pos L i d) := by
  rw [List.getLast?_take, pos_eq _ _ hi _]
  simp [List.getElem?_eq_getElem hi]
private theorem drop_head (L : List V) (i : ℕ) (hi : i < L.length) (d : V) :
    (L.drop i).head? = some (pos L i d) := by
  rw [List.head?_drop, pos_eq _ _ hi _, List.getElem?_eq_getElem hi]
private theorem bridge {A B : List V} {a b : V} (ca : A.IsChain G.Adj) (cb : B.IsChain G.Adj)
    (ha : A.getLast? = some a) (hb : B.head? = some b) (e : G.Adj a b) :
    (A ++ B).IsChain G.Adj := by
  apply ca.append cb
  simpa [ha,hb] using e
private theorem insert_chain {L : List V} (hL : L.IsChain G.Adj) (i : ℕ) (hi : i < L.length)
    (X : List V) (x y : V) (hX : X.IsChain G.Adj) (hx : X.head? = some x)
    (hy : X.getLast? = some y) (d : V) (left : G.Adj (pos L i d) x)
    (right : i+1 < L.length → G.Adj y (pos L (i+1) d)) :
    ((L.take (i+1) ++ X) ++ L.drop (i+1)).IsChain G.Adj := by
  have pre := bridge (hL.take _) hX (take_last L i hi d) hx left
  apply pre.append (hL.drop _)
  intro a ha b hb
  have last : (L.take (i+1) ++ X).getLast? = some y := by simp [List.getLast?_append,hy]
  rw [last] at ha
  have eq : a = y := by simpa using ha.symm
  subst a
  by_cases hs : i+1 < L.length
  · rw [drop_head L _ hs d] at hb
    have eq : b = pos L (i+1) d := by simpa using hb.symm
    exact eq ▸ right hs
  · have emp : L.drop (i+1) = [] := by simp [List.drop_eq_nil_iff.mpr (by omega : L.length ≤ i+1)]
    simp [emp] at hb
private theorem forbid_insert {L : List V} (head : L.head? = some z) (chain : L.IsChain G.Adj)
    (nodup : L.Nodup) (maximal : ∀ K : List V, K.head? = some z → K.IsChain G.Adj → K.Nodup → K.length ≤ L.length)
    (i : ℕ) (hi : i < L.length) (X : List V) (x y : V) (hX : X.IsChain G.Adj)
    (hx : X.head? = some x) (hy : X.getLast? = some y) (hn : X.Nodup) (dis : X.Disjoint L)
    (left : G.Adj (pos L i z) x) (right : i+1 < L.length → G.Adj y (pos L (i+1) z)) : False := by
  let A := L.take (i+1)
  let B := L.drop (i+1)
  have split : A ++ B = L := List.take_append_drop _ _
  have perm : ((A ++ X) ++ B).Perm (X ++ L) := by
    rw [← split, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  have n := perm.nodup_iff.mpr (List.nodup_append'.mpr ⟨hn,nodup,dis⟩)
  have hd : ((A ++ X) ++ B).head? = some z := by simp [A,List.head?_append,List.head?_take,head]
  have le := maximal _ hd (insert_chain chain i hi X x y hX hx hy z left right) n
  have equal := perm.length_eq
  have nx : 0 < X.length := by cases X <;> simp_all
  rw [equal] at le
  simp only [List.length_append] at le
  omega
private theorem forbid_cross {L : List V} (head : L.head? = some z) (chain : L.IsChain G.Adj)
    (nodup : L.Nodup) (maximal : ∀ K : List V, K.head? = some z → K.IsChain G.Adj → K.Nodup → K.length ≤ L.length)
    (outside : u ∉ L) (i j : ℕ) (hij : i < j) (hj : j+1 < L.length)
    (left : G.Adj (pos L i z) u) (mid : G.Adj u (pos L j z))
    (chord : G.Adj (pos L (i+1) z) (pos L (j+1) z)) : False := by
  let A := L.take (i+1)
  let B := (L.take (j+1)).drop (i+1)
  let C := L.drop (j+1)
  have ab : A ++ B = L.take (j+1) := by
    have h := List.take_append_drop (i+1) (L.take (j+1))
    simpa [A,B,List.take_take,Nat.min_eq_left (by omega : i+1 ≤ j+1)] using h
  have split : (A ++ B) ++ C = L := by rw [ab]; exact List.take_append_drop _ _
  have blen : (L.take (j+1)).length = j+1 := by simp [Nat.min_eq_left (by omega : j+1 ≤ L.length)]
  have bst : B.head? = some (pos L (i+1) z) := by
    simp [B,List.head?_drop,show i+1 < j+1 by omega,
      List.getElem?_eq_getElem (by omega : i+1 < L.length),pos_eq _ _ (by omega : i+1 < L.length) _]
  have ben : B.getLast? = some (pos L j z) := by
    dsimp only [B]
    rw [List.getLast?_drop,if_neg (by rw [blen]; omega)]
    exact take_last L _ (by omega) _
  have br := List.isChain_reverse.mpr (((chain.take (j+1)).drop (i+1)).imp fun _ _ h => h.symm)
  have c1 := bridge (chain.take (i+1)) (List.isChain_singleton u) (take_last L i (by omega) z) (by simp) left
  have c2 : ((A ++ [u]) ++ B.reverse).IsChain G.Adj := by
    apply bridge c1 br (a := u) (b := pos L j z) (by simp) (by simpa using ben) mid
  have c3 : (((A ++ [u]) ++ B.reverse) ++ C).IsChain G.Adj := by
    apply bridge c2 (chain.drop _) (a := pos L (i+1) z) (b := pos L (j+1) z) _ (drop_head L _ hj z) chord
    rw [List.getLast?_append,List.getLast?_reverse,bst]
    rfl
  have p1 : ((A ++ [u]) ++ B.reverse).Perm ([u] ++ (A ++ B)) := by
    exact (List.perm_append_comm.append_right B.reverse).trans
      ((B.reverse_perm.append_left ([u] ++ A)).trans (by simp))
  have perm : (((A ++ [u]) ++ B.reverse) ++ C).Perm (u :: L) := by
    rw [← split]; simpa [List.append_assoc] using p1.append_right C
  have n := perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨outside,nodup⟩)
  have hd : (((A ++ [u]) ++ B.reverse) ++ C).head? = some z := by simp [A,List.head?_append,List.head?_take,head]
  have le := maximal _ hd c3 n
  have equal := perm.length_eq
  rw [equal] at le
  simp only [List.length_cons] at le
  omega
theorem successors_of_rooted_longest {v : V} (P : G.Walk z v) (hp : P.IsPath)
    (longest : ∀ {b} (Q : G.Walk z b), Q.IsPath → Q.length ≤ P.length)
    (outside : u ∉ P.support) (touches : ∃ w ∈ P.support, G.Adj u w) :
    ∃ (W : Finset V) (succ : V → V), W.Nonempty ∧ Set.InjOn succ (↑W : Set V) ∧
      (∀ w ∈ W, G.Adj u w) ∧ (∀ w ∈ W, succ w ≠ u ∧ ¬G.Adj u (succ w)) ∧
      (∀ a ∈ W, ∀ b ∈ W, ¬G.Adj (succ a) (succ b)) ∧
      (∀ w ∈ W, ∀ y, G.Adj u y → G.Adj (succ w) y → y ∈ W) ∧
      (∀ w ∈ W, G.Adj w (succ w) ∧ succ w ≠ z) ∧ u ≠ z := by
  classical
  let L := P.support
  have head : L.head? = some z := by cases P <;> rfl
  have chain : L.IsChain G.Adj := P.isChain_adj_support
  have nodup : L.Nodup := hp.support_nodup
  have maximal := bound_list P longest
  let W := L.toFinset.filter (G.Adj u)
  have memW (w : V) : w ∈ W ↔ w ∈ L ∧ G.Adj u w := by simp [W]
  let idx (w : V) := L.idxOf w
  have at_idx (w : V) (hw : w ∈ L) : ∃ h : idx w < L.length, L[idx w] = w := by
    have hi := List.idxOf_lt_length_iff.mpr hw
    exact ⟨hi,List.getElem_idxOf hi⟩
  have at_w (w : V) (hw : w ∈ W) : pos L (idx w) z = w := by
    obtain ⟨hi,eq⟩ := at_idx w ((memW w).mp hw).1
    exact (pos_eq _ _ hi _).trans eq
  have next_lt (w : V) (hw : w ∈ W) : idx w + 1 < L.length := by
    by_contra hn
    obtain ⟨hi,_⟩ := at_idx w ((memW w).mp hw).1
    exact forbid_insert head chain nodup maximal (idx w) hi [u] u u (by simp) (by simp) (by simp)
      (by simp) (by simpa using outside) (by rw [at_w w hw]; exact ((memW w).mp hw).2.symm) (fun h => (hn h).elim)
  let succ (w : V) := pos L (idx w+1) z
  have succmem (w : V) (hw : w ∈ W) : succ w ∈ L := by
    change pos L (idx w+1) z ∈ L
    rw [pos_eq _ _ (next_lt w hw) _]; exact List.getElem_mem _
  have noedge (w : V) (hw : w ∈ W) : ¬G.Adj u (succ w) := by
    intro e
    have hi := next_lt w hw
    exact forbid_insert head chain nodup maximal (idx w) (by omega) [u] u u (by simp) (by simp)
      (by simp) (by simp) (by simpa using outside)
      (by rw [at_w w hw]; exact ((memW w).mp hw).2.symm) (fun _ => e)
  have same (a b : V) (ha : a ∈ W) (hb : b ∈ W) (h : idx a = idx b) : a = b :=
    (at_w a ha).symm.trans ((congrArg (fun i => pos L i z) h).trans (at_w b hb))
  have no_cross (a b : V) (ha : a ∈ W) (hb : b ∈ W) (h : idx a < idx b) : ¬G.Adj (succ a) (succ b) := by
    intro e
    apply forbid_cross head chain nodup maximal outside (idx a) (idx b) h (next_lt b hb) _ _ e
    · rw [at_w a ha]; exact ((memW a).mp ha).2.symm
    · rw [at_w b hb]; exact ((memW b).mp hb).2
  obtain ⟨w₀,hw₀,e₀⟩ := touches
  refine ⟨W,succ,⟨w₀,(memW _).mpr ⟨hw₀,e₀⟩⟩,?_,fun w hw => ((memW w).mp hw).2,
    fun w hw => ⟨fun he => outside (he ▸ succmem w hw),noedge w hw⟩,?_,?_,?_,?_⟩
  · intro a ha b hb he
    change pos L (idx a+1) z = pos L (idx b+1) z at he
    rw [pos_eq _ _ (next_lt a ha) _,pos_eq _ _ (next_lt b hb) _] at he
    have h := nodup.getElem_inj_iff.mp he
    exact same a b ha hb (by omega)
  · intro a ha b hb e
    rcases lt_trichotomy (idx a) (idx b) with h | h | h
    · exact no_cross a b ha hb h e
    · have eq := same a b ha hb h
      subst b
      exact e.ne rfl
    · exact no_cross b a hb ha h e.symm
  · intro w hw y uy sy
    apply (memW _).mpr
    refine ⟨?_,uy⟩
    by_contra hy
    have hi := next_lt w hw
    apply forbid_insert head chain nodup maximal (idx w) (by omega) [u,y] u y
      (by simpa using uy) (by simp) (by simp) (by simp [uy.ne]) _ _ (fun _ => sy.symm)
    · simpa [List.disjoint_cons_left,hy] using (show u ∉ L from outside)
    · rw [at_w w hw]; exact ((memW w).mp hw).2.symm
  · intro w hw
    have hn := next_lt w hw
    have hi : idx w < L.length := by omega
    have gadj : G.Adj (pos L (idx w) z) (pos L (idx w+1) z) := by
      rw [pos_eq _ _ hi _,pos_eq _ _ hn _]
      exact chain.getElem _ hn
    refine ⟨?_,?_⟩
    · rw [at_w w hw] at gadj
      exact gadj
    · intro he
      have h0 : 0 < L.length := by omega
      have hz : pos L 0 z = z := by
        have eq := drop_head L 0 h0 z
        simpa [head] using eq.symm
      change pos L (idx w+1) z = z at he
      rw [← hz,pos_eq _ _ hn _,pos_eq _ _ h0 _] at he
      have eq := nodup.getElem_inj_iff.mp he
      omega
  · intro h
    apply outside
    rw [h]
    exact P.start_mem_support
theorem exists_rooted_longest [Fintype V] (G : SimpleGraph V) (z : V) :
    ∃ (v : V) (P : G.Walk z v), P.IsPath ∧
      ∀ {b} (Q : G.Walk z b), Q.IsPath → Q.length ≤ P.length := by
  classical
  let Good (m : ℕ) := ∃ (v : V) (P : G.Walk z v), P.IsPath ∧ P.length = m
  have base : Good 0 := ⟨z,.nil,by simp,rfl⟩
  obtain ⟨v,P,hp,hlen⟩ := Nat.findGreatest_spec (Nat.zero_le (Fintype.card V)) base
  refine ⟨v,P,hp,?_⟩
  intro b Q hQ
  rw [hlen]
  have card := hQ.support_nodup.length_le_card
  have size := Q.length_support
  exact Nat.le_findGreatest (by omega) (show Good Q.length from ⟨b,Q,hQ,rfl⟩)
theorem exists_exterior_contact {v : V} (P : G.Walk z v) (connected : G.Connected)
    (missing : ∃ x, x ∉ P.support) : ∃ u ∉ P.support, ∃ w ∈ P.support, G.Adj u w := by
  obtain ⟨x,hx⟩ := missing
  obtain ⟨R⟩ := connected z x
  obtain ⟨d,_,hin,hout⟩ := R.exists_boundary_dart {y | y ∈ P.support} P.start_mem_support hx
  exact ⟨d.snd,hout,d.fst,hin,d.adj.symm⟩
end Graph189RootedPath
end
-- Source module Graph189WedgeCorollary
section
namespace Graph189WedgeOrder
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem local_ore_of_order (hc : G.Connected) {x y z : V}
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : ¬G.Adj y z)
    {k r : ℕ} (cap : ∀ v, G.distEven v ≤ k+1)
    (hdeg : G.degree x + G.distEven x ≤ G.degree y + G.degree z + r + 1)
    (hn : (3+r)*k+1 < Fintype.card V) :
    (G.neighborFinset x ∪ (G.neighborFinset y ∪ G.neighborFinset z)).card ≤ G.degree y + G.degree z := by
  have h := wedge_order hc hxy hxz hyz cap
  let U := (G.neighborFinset x ∪ (G.neighborFinset y ∪ G.neighborFinset z)).card
  change U ≤ G.degree y + G.degree z
  change Fintype.card V + (k+1)*U ≤ _ at h
  by_contra! bad
  have hm := Nat.mul_le_mul_left k (show G.degree y+G.degree z+1 ≤ U by omega)
  have hd := Nat.mul_le_mul_left k hdeg
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_add k (G.degree x) (G.distEven x)] at h
  rw [Nat.add_mul, Nat.mul_comm r k] at hn
  simp only [Nat.mul_add, Nat.mul_one] at hm hd
  omega
end Graph189WedgeOrder
end
-- Source module Graph189RootedTrace
section
namespace Graph189RootedTrace
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem rooted_local_ore (hc : G.Connected) (z : V)
    (ore : ∀ {u w v : V}, u ≠ z → v ≠ z → G.Adj u w → G.Adj w v → ¬G.Adj u v →
      (G.neighborFinset u ∪ G.neighborFinset w ∪ G.neighborFinset v).card ≤
        G.degree u + G.degree v) :
    ∃ v, ∃ p : G.Walk z v, p.IsHamiltonian := by
  obtain ⟨v,P,hp,longest⟩ := Graph189RootedPath.exists_rooted_longest G z
  refine ⟨v,P,hp.isHamiltonian_iff.mpr ?_⟩
  intro x
  by_contra hx
  obtain ⟨u,hu,hcP⟩ := Graph189RootedPath.exists_exterior_contact P hc ⟨x,hx⟩
  obtain ⟨W,succ,hn,hi,ht,hm,ha,hc',hs,huz⟩ :=
    Graph189RootedPath.successors_of_rooted_longest P hp longest hu hcP
  obtain ⟨w,hw,hbad⟩ := Graph189RootedOreCount.bad_wedge_of_successors u W succ hn hi ht hm ha hc'
  exact (not_lt_of_ge (ore huz (hs _ hw).2 (ht _ hw) (hs _ hw).1 (hm _ hw).2)) hbad
theorem of_order [Nontrivial V] (hc : G.Connected)
    (hcap : (univ.image (distEven G)).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (large : (3+(G.maxDegree-G.secondSmallestDegree))*G.secondSmallestDegree+1 < Fintype.card V) :
    ∃ z, G.degree z = G.minDegree ∧ ∃ v, ∃ p : G.Walk z v, p.IsHamiltonian := by
  classical
  obtain ⟨z,hz⟩ := G.exists_minimal_degree_vertex
  have high (u : V) (hu : u ≠ z) : G.secondSmallestDegree ≤ G.degree u := by
    rcases OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G := G) u z hu with h|h
    · exact h
    · exact h.trans (hz ▸ G.minDegree_le_degree u)
  have cap (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    have hb := (le_max' _ _ (mem_image_of_mem (distEven G) (mem_univ v))).trans hcap
    omega
  refine ⟨z,hz.symm,rooted_local_ore hc z ?_⟩
  intro u w v hu hv eu ev huv
  have hmax := G.degree_le_maxDegree w
  have highu := high u hu
  have highv := high v hv
  have hm := G.degree_le_maxDegree u
  have e := cap w
  have hbound : G.degree w + G.distEven w ≤
      G.degree u + G.degree v + (G.maxDegree-G.secondSmallestDegree) + 1 := by omega
  have loc := Graph189WedgeOrder.local_ore_of_order hc eu.symm ev huv cap hbound large
  simpa only [Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] using loc
end Graph189RootedTrace
end
-- Source module Graph189DegreeCeiling
section
namespace Graph189DegreeCeiling
open Finset SimpleGraph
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
theorem degree_le_three_mul_of_distance_two_cap (hc : G.Connected) {k : ℕ}
    (limited : ∀ v, (univ.filter (fun w => G.dist v w = 2)).card ≤ k) {z : V} (hz : G.degree z ≤ k) (x : V) :
    G.degree x ≤ 3*k := by
  classical
  let D (v : V) := univ.filter (fun w => G.dist v w = 2)
  have two {v a w : V} (hva : G.Adj v a) (haw : G.Adj a w)
      (hne : v ≠ w) (hn : ¬G.Adj v w) : w ∈ D v := by
    have upper := hc.dist_triangle (u := v) (v := a) (w := w)
    rw [dist_eq_one_iff_adj.mpr hva,dist_eq_one_iff_adj.mpr haw] at upper
    have h0 : G.dist v w ≠ 0 := fun e => hne (hc.dist_eq_zero_iff.mp e)
    have h1 : G.dist v w ≠ 1 := fun e => hn (dist_eq_one_iff_adj.mp e)
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  let N := G.neighborFinset x
  have degreeN : N.card = G.degree x := G.card_neighborFinset_eq_degree x
  have bound {A B C : Finset V} (sub : N ⊆ (A ∪ B) ∪ C)
      (a : A.card ≤ k) (b : B.card ≤ k) (c : C.card ≤ k) : G.degree x ≤ 3*k := by
    have h := card_le_card sub
    have h1 := card_union_le A B
    have h2 := card_union_le (A ∪ B) C
    omega
  have hnz : (G.neighborFinset z).card ≤ k := (G.card_neighborFinset_eq_degree z).le.trans hz
  by_cases eq : x = z
  · subst x
    omega
  by_cases adj : G.Adj x z
  · have one : 1 ≤ k := by
      have hsub : {x} ⊆ G.neighborFinset z := singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr adj.symm)
      have h := card_le_card hsub
      simp only [card_singleton] at h
      omega
    apply bound (A := D z) (B := G.neighborFinset z) (C := {z}) _ (limited z) hnz (by simpa using one)
    intro w hw
    have hxw := (G.mem_neighborFinset _ _).mp hw
    by_cases same : z = w
    · exact mem_union_right _ (mem_singleton.mpr same.symm)
    by_cases hzw : G.Adj z w
    · exact mem_union_left _ (mem_union_right _ ((G.mem_neighborFinset _ _).mpr hzw))
    exact mem_union_left _ (mem_union_left _ (two adj.symm hxw same hzw))
  by_cases h2 : G.dist x z = 2
  · obtain ⟨u,hu,huz⟩ := predecessor (j := 1) h2
    have hxu := dist_eq_one_iff_adj.mp hu
    apply bound (A := D u) (B := D z) (C := G.neighborFinset z) _ (limited u) (limited z) hnz
    intro w hw
    have hxw := (G.mem_neighborFinset _ _).mp hw
    by_cases hzw : G.Adj z w
    · exact mem_union_right _ ((G.mem_neighborFinset _ _).mpr hzw)
    by_cases huw : G.Adj u w
    · exact mem_union_left _ (mem_union_right _ (two huz.symm huw (fun e => by subst w; exact adj hxw) hzw))
    exact mem_union_left _ (mem_union_left _ (two hxu.symm hxw (fun e => by subst w; exact hzw huz.symm) huw))
  have d0 : G.dist x z ≠ 0 := fun e => eq (hc.dist_eq_zero_iff.mp e)
  have d1 : G.dist x z ≠ 1 := fun e => adj (dist_eq_one_iff_adj.mp e)
  have reach (gap : ℕ) (t : V) (dt : G.dist x t = 3+gap) : ∃ w, G.dist x w = 3 := by
    induction gap generalizing t with
    | zero => exact ⟨t,by omega⟩
    | succ j ih =>
      obtain ⟨a,ha,_⟩ := predecessor (j := 3+j) (z := t) (by omega)
      exact ih a ha
  obtain ⟨t,ht⟩ := reach (G.dist x z-3) z (by omega)
  obtain ⟨v,hv,hvt⟩ := predecessor (j := 2) ht
  obtain ⟨u,hu,huv⟩ := predecessor (j := 1) hv
  have hxu := dist_eq_one_iff_adj.mp hu
  apply bound (A := D u) (B := D v) (C := D t) _ (limited u) (limited v) (limited t)
  intro w hw
  have hxw := (G.mem_neighborFinset _ _).mp hw
  have dxw := dist_eq_one_iff_adj.mpr hxw
  have hwt : ¬G.Adj t w := by
    intro htw
    have hh := hc.dist_triangle (u := x) (v := w) (w := t)
    rw [dxw,dist_eq_one_iff_adj.mpr htw.symm] at hh
    omega
  by_cases hvw : G.Adj v w
  · exact mem_union_right _ (two hvt.symm hvw (fun e => by subst w; omega) hwt)
  by_cases huw : G.Adj u w
  · exact mem_union_left _ (mem_union_right _ (two huv.symm huw (fun e => by subst w; omega) hvw))
  exact mem_union_left _ (mem_union_left _ (two hxu.symm hxw (fun e => by subst w; exact hvw huv.symm) huw))
end Graph189DegreeCeiling
end
-- Source module Graph189MaximumDegree
section
namespace Graph189DegreeCeiling
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem degree_le_three_mul (hc : G.Connected) {k : ℕ}
    (cap : ∀ v, G.distEven v ≤ k+1) {z : V} (hz : G.degree z ≤ k) (x : V) :
    G.degree x ≤ 3*k := by
  classical
  let D (v : V) := univ.filter (fun w => G.dist v w = 2)
  have limited (v : V) : (D v).card ≤ k := by
    have sub : insert v (D v) ⊆ univ.filter (fun w => Even (G.dist v w)) := by
      intro w hw
      rcases mem_insert.mp hw with rfl | h
      · exact mem_filter.mpr ⟨mem_univ _,by simp⟩
      · have h2 := (mem_filter.mp h).2
        exact mem_filter.mpr ⟨mem_univ _,by simp [h2]⟩
    have notmem : v ∉ D v := by simp [D]
    have h := card_le_card sub
    rw [card_insert_of_notMem notmem] at h
    change _ ≤ G.distEven v at h
    have := cap v
    omega
  exact degree_le_three_mul_of_distance_two_cap hc limited hz x
theorem maxDegree_le_three_mul_secondSmallestDegree [Nontrivial V] (hc : G.Connected)
    (cap : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree) :
    G.maxDegree ≤ 3 * G.secondSmallestDegree := by
  classical
  let ds := G.degreeSequence
  have len : 1 < ds.length := by
    simpa [ds, degreeSequence] using Fintype.one_lt_card (α := V)
  have mem : G.secondSmallestDegree ∈ ds := by
    change ds.getD 1 0 ∈ ds
    cases he : ds with
    | nil => simp [he] at len
    | cons a tail =>
      cases he2 : tail with
      | nil => simp [he, he2] at len
      | cons b rest => simp
  have hm : G.secondSmallestDegree ∈ Finset.univ.val.map (fun v : V => G.degree v) := by
    simpa [ds, degreeSequence] using mem
  obtain ⟨z,_,hz⟩ := Multiset.mem_map.mp hm
  exact G.maxDegree_le_of_forall_degree_le _
    (degree_le_three_mul hc (fun v => by simpa [Nat.add_comm] using cap v) hz.le)
end Graph189DegreeCeiling
end
-- Source module Graph189ActualScalarWidth
section
namespace Graph189ActualScalarWidth
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
theorem bounds (hc : G.Connected)
    (cap : (univ.image (distEven G)).max' (by simp) ≤ 1+G.secondSmallestDegree)
    (hn : ¬∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian)
    (har : 4*G.secondSmallestDegree+2 ≤ Fintype.card V) :
    let k : ℤ := G.secondSmallestDegree
    let n : ℤ := Fintype.card V
    let e : ℤ := (G.maxDegree-G.secondSmallestDegree : ℕ)
    let w : ℤ := Graph189RootWidth.width (Fintype.card V) G.secondSmallestDegree G.maxDegree
    0 ≤ e ∧ e≤2*k ∧ n≤3*k+1+k*e ∧
      2*(n-2*k)+k*e≤(k+1)*w ∧ w*(n-2*k-e-2) ≤ k*(k+e) := by
  classical
  let k := G.secondSmallestDegree
  let n := Fintype.card V
  let Δ := G.maxDegree
  let e := Δ-k
  let w := Graph189RootWidth.width n k Δ
  let l := n-Δ-k-2
  have cap' (v : V) : G.distEven v ≤ 1+G.secondSmallestDegree :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have dmax : Δ≤3*k := Graph189DegreeCeiling.maxDegree_le_three_mul_secondSmallestDegree hc cap'
  have dmin : k ≤ Δ := by
    obtain ⟨a,b,ne⟩ := exists_pair_ne V
    rcases degree_pair (G:=G) a b ne with h|h
    · exact h.trans (G.degree_le_maxDegree a)
    · exact h.trans (G.degree_le_maxDegree b)
  have ore : n≤(3+e)*k+1 := by
    by_contra! h
    obtain ⟨z,_,v,path,hp⟩ := Graph189RootedTrace.of_order hc cap h
    exact hn ⟨z,v,path,hp⟩
  change 4*k+2 ≤ n at har
  have de : k+e=Δ := by dsimp [e]; omega
  have dl : l+Δ+k+2=n := by dsimp [l]; omega
  have root := Graph189RootWidth.root_width_bound hc cap
  change w*l ≤ k*Δ at root
  let a := 2*n+k*Δ-(4*k+k*k)
  have hr := Nat.div_add_mod (a+k) (k+1)
  have hm := Nat.mod_lt (a+k) (by omega : 0 < k+1)
  change (k+1)*w+(a+k)%(k+1)=a+k at hr
  have kh := Nat.mul_le_mul_left k dmin
  have big : 4*k+k*k≤2*n+k*Δ := by omega
  have round : 2*n+k*Δ≤(k+1)*w+4*k+k*k := by dsimp [a] at hr hm; omega
  rw [← de] at round root dl
  have roundZ : 2*(n:ℤ)+(k:ℤ)*(k+e)≤(k+1:ℤ)*w+4*(k:ℤ)+k*k := by exact_mod_cast round
  have rootZ : (w:ℤ)*l≤(k:ℤ)*(k+e) := by exact_mod_cast root
  have oreZ : (n:ℤ)≤(3+(e:ℤ))*(k:ℤ)+1 := by exact_mod_cast ore
  have lz : (l:ℤ)+(k+e:ℤ)+k+2=n := by exact_mod_cast dl
  have left : (n:ℤ)-2*k-e-2=l := by omega
  change 0≤(e:ℤ) ∧ (e:ℤ)≤2*k ∧ (n:ℤ)≤3*k+1+k*e ∧
    2*((n:ℤ)-2*k)+k*e≤(k+1:ℤ)*w ∧ (w:ℤ)*((n:ℤ)-2*k-e-2) ≤ k*(k+e)
  refine ⟨by positivity,?_,by nlinarith only [oreZ],by nlinarith only [roundZ],?_⟩
  · exact_mod_cast (show e≤2*k by omega)
  · rwa [left]
end Graph189ActualScalarWidth
end
-- Source module Graph189ContactColumns
section
open SimpleGraph Finset
namespace Graph189ExteriorGap
variable {V : Type*} {G : SimpleGraph V} {x y : V}
theorem two_step_metric {a b z : V} (different : a≠b) (missing : ¬G.Adj a b)
    (az : G.Adj a z) (bz : G.Adj b z) : G.dist a b = 2 := by
  have h := SimpleGraph.edist_eq_two_iff.mpr ⟨different,missing,⟨z,az,bz⟩⟩
  simp [SimpleGraph.dist,h]
end Graph189ExteriorGap
end
-- Source module Graph189ThirdLayerDegreeCeiling
section
open Finset SimpleGraph Graph189ExteriorGap
namespace Graph189ThirdLayerDegreeCeiling
variable {V : Type*} {G : SimpleGraph V}
private theorem predecessor {x z : V} {j : ℕ} (hz : G.dist x z=j+1) :
    ∃ a, G.dist x a=j ∧ G.Adj a z := by
  have hr : G.dist z x=j+1 := by rwa [dist_comm]
  obtain ⟨walk,len⟩ := (Reachable.of_dist_ne_zero (by omega : G.dist z x≠0)).exists_walk_length_eq_dist
  cases walk with
  | nil => simp at hz
  | cons e tail =>
    rename_i a
    have ht : tail.length=j := by rw [Walk.length_cons,hr] at len; omega
    have le : G.dist x a ≤ j := by rw [dist_comm]; exact ht ▸ G.dist_le tail
    have := e.diff_dist_adj (u:=x)
    exact ⟨a,by omega,e.symm⟩
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
theorem degree_at_root (x : V) {k : ℕ}
    (quota : ∀ v, (univ.filter (fun w => G.dist v w=2)).card ≤ k)
    (C : Finset V) (layer : ∀ t∈C, G.dist x t=3) (many : k < C.card) :
    G.degree x+3≤3*k := by
  classical
  let D (v : V) := univ.filter (fun w => G.dist v w=2)
  have pick (t : C) : ∃ j : (D x), G.Adj j.val t.val := by
    obtain ⟨j,dist,edge⟩ := predecessor (j:=2) (layer t.val t.property)
    exact ⟨⟨j,mem_filter.mpr ⟨mem_univ _,dist⟩⟩,edge⟩
  choose f edge using pick
  have dup : ∃ t s : C, t≠s ∧ f t=f s := by
    by_contra! distinct
    have inj : Function.Injective f := fun a b eq => by
      by_contra ne
      exact distinct a b ne eq
    have card := card_le_card_of_injective inj
    have := quota x
    change _ ≤ (D x).card at card
    change (D x).card ≤ k at this
    omega
  obtain ⟨t,s,ne,eq⟩ := dup
  let j := (f t).val
  have dj : G.dist x j=2 := (mem_filter.mp (f t).property).2
  obtain ⟨i,di,ij⟩ := predecessor (j:=1) dj
  have xi := dist_eq_one_iff_adj.mp di
  have jt : G.Adj j t.val := edge t
  have js : G.Adj j s.val := by change G.Adj (f t).val s.val; rw [eq]; exact edge s
  have dt := layer t.val t.property
  have ds := layer s.val s.property
  let N := G.neighborFinset x
  let U := (D i ∪ D j) ∪ D t.val
  have front (a : C) (ja : G.Adj j a.val) : a.val∈D i := by
    have da := layer _ a.property
    apply mem_filter.mpr
    refine ⟨mem_univ _,two_step_metric (fun eq => by rw [←eq] at da; omega) (fun e => ?_) ij ja.symm⟩
    have := e.diff_dist_adj (u:=x)
    omega
  have near : N⊆U := by
    intro w hw
    have xw := (G.mem_neighborFinset _ _).mp hw
    have dw := dist_eq_one_iff_adj.mpr xw
    by_cases jw : G.Adj j w
    · apply mem_union_right
      apply mem_filter.mpr
      refine ⟨mem_univ _,two_step_metric (fun eq => by rw [eq] at dt; omega) (fun e => ?_) jt.symm jw.symm⟩
      have := e.diff_dist_adj (u:=x)
      omega
    by_cases iw : G.Adj i w
    · apply mem_union_left
      apply mem_union_right
      exact mem_filter.mpr ⟨mem_univ _,two_step_metric (fun eq => by rw [eq] at dj; omega) jw ij.symm iw.symm⟩
    apply mem_union_left
    apply mem_union_left
    exact mem_filter.mpr ⟨mem_univ _,two_step_metric (fun eq => by rw [eq] at ij; exact jw ij.symm) iw xi.symm xw.symm⟩
  have root : x∈D j := mem_filter.mpr ⟨mem_univ _,by rwa [SimpleGraph.dist_comm]⟩
  have all : insert x (insert t.val (insert s.val N)) ⊆ U := by
    intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · exact mem_union_left _ (mem_union_right _ root)
    rcases mem_insert.mp hw with rfl|hw
    · exact mem_union_left _ (mem_union_left _ (front t jt))
    rcases mem_insert.mp hw with rfl|hw
    · exact mem_union_left _ (mem_union_left _ (front s js))
    exact near hw
  have nroot : x∉N := fun h => G.irrefl ((G.mem_neighborFinset _ _).mp h)
  have nt : t.val∉N := fun h => by have := dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp h); omega
  have ns : s.val∉N := fun h => by have := dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp h); omega
  have xt : x≠t.val := fun e => by rw [←e,SimpleGraph.dist_self] at dt; contradiction
  have xs : x≠s.val := fun e => by rw [←e,SimpleGraph.dist_self] at ds; contradiction
  have ts : t.val≠s.val := fun h => ne (Subtype.ext h)
  have pop := card_le_card all
  rw [card_insert_of_notMem (by simp [xt,xs,nroot]),card_insert_of_notMem (by simp [ts,nt]),card_insert_of_notMem ns] at pop
  have first := card_union_le (D i) (D j)
  have second := card_union_le (D i∪D j) (D t.val)
  have qi : (D i).card ≤ k := quota i
  have qj : (D j).card ≤ k := quota j
  have qt : (D t.val).card ≤ k := quota t.val
  change N.card+1+1+1 ≤ ((D i∪D j)∪D t.val).card at pop
  change N.card+3≤3*k
  omega
theorem max_degree [Nontrivial V] (hc : G.Connected)
    (cap : (univ.image (distEven G)).max' (by simp) ≤ 1+G.secondSmallestDegree)
    (large : 5*G.secondSmallestDegree+2 < Fintype.card V) :
    G.maxDegree+3≤3*G.secondSmallestDegree := by
  classical
  let k:=G.secondSmallestDegree
  obtain ⟨x,hx⟩ := G.exists_maximal_degree_vertex
  have point (v : V) : G.distEven v ≤ 1+k := (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have upper := Graph189DegreeCeiling.maxDegree_le_three_mul_secondSmallestDegree hc point
  let C := Graph189HighThirdLayer.highThird G x
  have count := Graph189HighThirdLayer.card_highThird_at_max hc cap x hx.symm
  change Fintype.card V-G.maxDegree-k-2 ≤ C.card at count
  change G.maxDegree≤3*k at upper
  change 5*k+2 < Fintype.card V at large
  rw [hx]
  apply degree_at_root x (C:=C) _ (fun t ht => (mem_filter.mp ht).2.1) (by omega : k < C.card)
  intro v
  let D := univ.filter (fun w => G.dist v w=2)
  have out : v∉D := by simp [D]
  have incl : insert v D ⊆ univ.filter (fun w => Even (G.dist v w)) := by
    intro w hw
    rcases mem_insert.mp hw with rfl|h
    · simp
    · exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp h).2]; decide⟩
  have cmp := card_le_card incl
  rw [card_insert_of_notMem out] at cmp
  change D.card+1 ≤ G.distEven v at cmp
  have := point v
  change D.card ≤ k
  omega
end Graph189ThirdLayerDegreeCeiling
end
-- Source module Graph189FourDegreeWidth
section
open SimpleGraph Finset Graph189FourDegreeTable
namespace Graph189FourDegreeWidth
private theorem narrow {k n e w : ℤ} (lo : 31 ≤ k) (hi : k≤32) (floor : 6*k-19 ≤ n)
    (ep : 0 ≤ e) (em : e+3≤2*k) (width : 2*(n-2*k)+k*e≤(k+1)*w)
    (budget : w*(n-2*k-e-2) ≤ k*(k+e)) :
    (k=31 → e≤3) ∧ (k=32 → e≤4) := by
  have wp : 0 ≤ w := by
    by_contra! neg
    have := mul_neg_of_pos_of_neg (by omega : 0 < k+1) neg
    have := mul_nonneg (by omega : 0 ≤ k) ep
    omega
  let b := 6*k-19
  have reduced := (mul_le_mul_of_nonneg_left (by dsimp [b]; omega : b-2*k-e-2 ≤ n-2*k-e-2) wp).trans budget
  have witness : 2*(b-2*k)+k*e≤(k+1)*w := by dsimp [b]; omega
  dsimp [b] at reduced witness
  have top : e≤61 := by omega
  clear width budget floor b n
  interval_cases k <;> norm_num at em reduced witness ⊢ <;> interval_cases e <;> omega
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem max_degree (hc : G.Connected) (cap : (univ.image (distEven G)).max' (by simp)≤1+G.secondSmallestDegree)
    (bad : ¬∃ a b,∃ p : G.Walk a b,p.IsHamiltonian) (lo : 31 ≤ G.secondSmallestDegree)
    (hi : G.secondSmallestDegree≤32) (floor : 6*G.secondSmallestDegree ≤ Fintype.card V+19) :
    G.maxDegree ≤ maxDeg G.secondSmallestDegree := by
  obtain ⟨ep,_,_,width,budget⟩ := Graph189ActualScalarWidth.bounds hc cap bad (by omega)
  have ceil := Graph189ThirdLayerDegreeCeiling.max_degree hc cap (by omega)
  have h := narrow (k:=(G.secondSmallestDegree:ℤ)) (n:=(Fintype.card V:ℤ))
    (by exact_mod_cast lo) (by exact_mod_cast hi) (by omega) ep
    (by change ((G.maxDegree-G.secondSmallestDegree : ℕ):ℤ)+3≤2*(G.secondSmallestDegree:ℤ); omega)
    width budget
  unfold maxDeg
  split <;> omega
end Graph189FourDegreeWidth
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
theorem high_distance_four [Nontrivial V] [DecidableRel G.Adj] (hc : G.Connected)
    (cap : ∀v,G.distEven v≤1+G.secondSmallestDegree) {x y : V}
    (hx : G.secondSmallestDegree ≤ G.degree x) (hy : G.secondSmallestDegree ≤ G.degree y) :
    G.dist x y≤4 := by
  have bd := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u:=x) (v:=y)).trans
    (diameter_le_five hc cap)
  by_contra! far
  have eq : G.dist x y=5 := by omega
  rcases five_endpoints hc (fun v => by simpa only [Nat.add_comm 1] using cap v) x y eq with l|l <;> omega
omit [Fintype V] in
theorem separator_distance (hc : G.Connected) {A B S : Finset V}
    (sides : Graph189CutSides.CutSides G A B S) {x y : V} (xa : x∈A) (yb : y∈B) :
    ∃i∈S,G.dist x y=G.dist x i+G.dist i y := by
  obtain ⟨w,len⟩ := (hc x y).exists_walk_length_eq_dist
  obtain ⟨i,si,hit⟩ := sides.meets xa yb w
  have both := congrArg Walk.length (Walk.take_spec w hit)
  rw [Walk.length_append,len] at both
  have l := G.dist_le (w.takeUntil i hit)
  have r := G.dist_le (w.dropUntil i hit)
  have h := hc.dist_triangle (u:=x) (v:=i) (w:=y)
  exact ⟨i,si,by omega⟩
end Graph189PositiveEvenCut
end
-- Source module Graph189DebitedCutProduct
section
open SimpleGraph Finset
namespace Graph189DebitedCutProduct
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Fintype V] [Nontrivial V] [DecidableRel G.Adj] in
private theorem count (hc : G.Connected) (X Y S : Finset V)
    (source : Disjoint X S) (target : Disjoint Y S)
    (diam : ∀ x∈X, ∀ y∈Y, G.dist x y≤4)
    (through : ∀ x∈X, ∀ y∈Y, ∃ i∈S, G.dist x y=G.dist x i+G.dist i y) :
    X.card*Y.card ≤ (∑ x∈X, (Y.filter fun y => Even (G.dist x y)).card) +
      ∑ i∈S, ((X.filter fun x => G.dist x i=1).card*(Y.filter fun y => G.dist i y=2).card +
        (X.filter fun x => G.dist x i=2).card*(Y.filter fun y => G.dist i y=1).card) := by
  classical
  let E (x : V) := Y.filter (fun y => Even (G.dist x y))
  let O (i : V) :=
    (X.filter (fun x => G.dist x i=1) ×ˢ Y.filter (fun y => G.dist i y=2)) ∪
    (X.filter (fun x => G.dist x i=2) ×ˢ Y.filter (fun y => G.dist i y=1))
  let L := X.biUnion (fun x => {x} ×ˢ E x)
  let R := S.biUnion O
  have covered : X ×ˢ Y ⊆ L ∪ R := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    by_cases parity : Even (G.dist x y)
    · exact mem_union_left _ (mem_biUnion.mpr ⟨x,hx,mem_product.mpr ⟨mem_singleton_self _,
        mem_filter.mpr ⟨hy,parity⟩⟩⟩)
    · obtain ⟨i,hi,route⟩ := through x hx y hy
      have left : G.dist x i≠0 := fun eq => disjoint_left.mp source hx ((hc.dist_eq_zero_iff.mp eq).symm ▸ hi)
      have right : G.dist i y≠0 := fun eq => disjoint_left.mp target hy ((hc.dist_eq_zero_iff.mp eq) ▸ hi)
      have room := diam x hx y hy
      rw [Nat.even_iff] at parity
      have split : (G.dist x i=1 ∧ G.dist i y=2) ∨ (G.dist x i=2 ∧ G.dist i y=1) := by omega
      apply mem_union_right
      refine mem_biUnion.mpr ⟨i,hi,?_⟩
      rcases split with ⟨l,r⟩|⟨l,r⟩
      · exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨hx,l⟩,mem_filter.mpr ⟨hy,r⟩⟩)
      · exact mem_union_right _ (mem_product.mpr ⟨mem_filter.mpr ⟨hx,l⟩,mem_filter.mpr ⟨hy,r⟩⟩)
  rw [←card_product]
  apply (card_le_card covered).trans ((card_union_le L R).trans (Nat.add_le_add ?_ ?_))
  · simpa [L] using (card_biUnion_le (s:=X) (t:=fun x => {x} ×ˢ E x))
  · apply card_biUnion_le.trans
    apply sum_le_sum
    intro i _
    simpa only [O,card_product] using
      card_union_le
        (X.filter (fun x => G.dist x i=1) ×ˢ Y.filter (fun y => G.dist i y=2))
        (X.filter (fun x => G.dist x i=2) ×ˢ Y.filter (fun y => G.dist i y=1))
theorem with_columns (hc : G.Connected) {A B S X Y : Finset V}
    (sides : Graph189CutSides.CutSides G A B S) (lX : X⊆A) (rY : Y⊆B)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {v : V | v∉T}).Connected)
    (cap : ∀ v, G.distEven v≤1+G.secondSmallestDegree)
    (highX : ∀ x∈X, G.secondSmallestDegree ≤ G.degree x)
    (highY : ∀ y∈Y, G.secondSmallestDegree ≤ G.degree y) :
    X.card*Y.card+X.card*S.card ≤ X.card*G.secondSmallestDegree+
      (∑ i∈S, (X.filter fun x => G.dist x i=1).card) +
      ∑ i∈S, ((X.filter fun x => G.dist x i=1).card*(Y.filter fun y => G.dist i y=2).card +
        (X.filter fun x => G.dist x i=2).card*(Y.filter fun y => G.dist i y=1).card) := by
  classical
  let k := G.secondSmallestDegree
  let supports (x : V) := (Graph189PortLabels.support G S x).card
  let E (x : V) := (Y.filter (fun y => Even (G.dist x y))).card
  have counts := count hc X Y S (sides.left_cut.mono_left lX) (sides.right_cut.mono_left rY)
    (fun x hx y hy => Graph189PositiveEvenCut.high_distance_four hc cap (highX x hx) (highY y hy))
    (fun x hx y hy => Graph189PositiveEvenCut.separator_distance hc sides (lX hx) (rY hy))
  have even (x : V) (hx : x∈X) : E x+S.card ≤ k+supports x :=
    Graph189BoundaryDebit.even_quota hc sides smaller
      (fun v => by simpa only [Nat.add_comm 1] using cap v) rY (lX hx)
  have eq : (∑ x∈X, supports x) = ∑ i∈S, (X.filter fun x => G.dist x i=1).card := by
    simp only [supports,Graph189PortLabels.support,card_eq_sum_ones,sum_filter,dist_eq_one_iff_adj]
    exact Finset.sum_comm
  have sum : (∑ x∈X, E x) + X.card*S.card ≤
      X.card*k + ∑ i∈S, (X.filter fun x => G.dist x i=1).card := by
    simpa only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,eq] using Finset.sum_le_sum even
  have add := Nat.add_le_add_right counts (X.card*S.card)
  rw [Nat.add_right_comm] at add
  exact add.trans (Nat.add_le_add_right sum _)
end Graph189DebitedCutProduct
end
-- Source module Graph189ThreeColumns
section
open SimpleGraph Finset Graph189PositiveEvenCut
namespace Graph189ThreeColumns
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S X Y : Finset V}
theorem nonport_second (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (cap : ∀ v,G.distEven v≤1+G.secondSmallestDegree)
    (xs : X⊆A) (xh : ∀ a∈X,G.secondSmallestDegree ≤ G.degree a)
    (many : G.secondSmallestDegree < X.card) {b : V} (hb : b∈B)
    (bh : G.secondSmallestDegree ≤ G.degree b) (np : ∀ i∈S,¬G.Adj i b) :
    ∃ i∈S,G.dist i b=2 := by
  classical
  by_contra missing
  have all : X⊆evenOthers G b := by
    intro a ha
    have ne : a≠b := fun e => disjoint_left.mp cut.apart (xs ha) (e ▸ hb)
    apply mem_even_others ne
    rw [dist_comm]
    by_contra odd
    have near := high_distance_four hc cap (xh a ha) bh
    obtain ⟨i,hi,_,d⟩ := Graph189CoSingleton.odd_to_nonport hc cut (xs ha) hb np near odd
    exact missing ⟨i,hi,d⟩
  have c := (card_le_card all).trans (even_others_card
    (show G.distEven b ≤ G.secondSmallestDegree+1 by have h := cap b; omega))
  omega
theorem concentration_general (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (cap : ∀ v,G.distEven v≤1+G.secondSmallestDegree)
    (xs : X⊆A) (ys : Y⊆B) (xh : ∀ a∈X,G.secondSmallestDegree ≤ G.degree a)
    (yh : ∀ b∈Y,G.secondSmallestDegree ≤ G.degree b)
    (many : G.secondSmallestDegree < X.card) {v : ℕ}
    (q : ∀ i∈S,(Y.filter (G.Adj i)).card ≤ v) :
    (∑ i∈S,(X.filter (G.Adj i)).card) ≤ X.card ∨
      Y.card ≤ G.secondSmallestDegree+(S.card-2)*v+∑ i∈S,(Y.filter (fun b => G.dist i b=2)).card := by
  classical
  let supp (a : V) := S.filter (fun i => G.Adj i a)
  let col (i : V) := Y.filter (G.Adj i)
  let layer (i : V) := Y.filter (fun b => G.dist i b=2)
  by_cases privatePorts : ∀ a∈X,(supp a).card≤1
  · left
    have double : (∑ i∈S,(X.filter (G.Adj i)).card)=∑ a∈X,(supp a).card := by
      simp only [supp,card_eq_sum_ones,sum_filter]
      exact Finset.sum_comm
    rw [double]
    simpa using Finset.sum_le_sum privatePorts
  · push Not at privatePorts
    obtain ⟨a,ha,multiple⟩ := privatePorts
    obtain ⟨i,is,j,js,ne⟩ := Finset.one_lt_card.mp multiple
    obtain ⟨hi,ia⟩ := mem_filter.mp is
    obtain ⟨hj,ja⟩ := mem_filter.mp js
    let C : Finset V := {i,j}
    let D := S \ C
    have csub : C⊆S := insert_subset hi (singleton_subset_iff.mpr hj)
    have cs : C.card=2 := by simp [C,ne]
    have ds := card_sdiff_add_card_eq_card csub
    change D.card+C.card=S.card at ds
    have d : D.card=S.card-2 := by omega
    have close : col i ∪ col j⊆evenOthers G a := by
      intro b hb
      have one (l : V) (al : G.Adj a l) (member : b∈col l) : b∈evenOthers G a := by
        obtain ⟨bt,lb⟩ := mem_filter.mp member
        have ne' : b≠a := fun e => disjoint_left.mp cut.apart (xs ha) (e ▸ ys bt)
        have d' := Graph189PortDifference.cross_two hc cut (xs ha) (ys bt) al lb
        exact mem_even_others ne' (by simp [d'])
      exact (mem_union.mp hb).elim (one i ia.symm) (one j ja.symm)
    have both := (card_le_card close).trans (even_others_card
      (show G.distEven a ≤ G.secondSmallestDegree+1 by have h := cap a; omega))
    have rest : (D.biUnion col).card≤(S.card-2)*v := by
      apply card_biUnion_le.trans
      calc
        _ ≤ ∑ _i∈D,v := Finset.sum_le_sum fun l hl => q l (mem_sdiff.mp hl).1
        _ = (S.card-2)*v := by simp [d]
    have incl : Y⊆((col i∪col j)∪D.biUnion col)∪S.biUnion layer := by
      intro b hb
      by_cases port : ∃ l∈S,G.Adj l b
      · obtain ⟨l,ls,lb⟩ := port
        have member : b∈col l := mem_filter.mpr ⟨hb,lb⟩
        apply mem_union_left
        by_cases lc : l∈C
        · have eq : l=i ∨ l=j := by simpa [C] using lc
          exact mem_union_left _ (eq.elim (fun h => mem_union_left _ (h ▸ member))
            (fun h => mem_union_right _ (h ▸ member)))
        · exact mem_union_right _ (mem_biUnion.mpr ⟨l,mem_sdiff.mpr ⟨ls,lc⟩,member⟩)
      · obtain ⟨l,ls,dist⟩ := nonport_second hc cut cap xs xh many (ys hb) (yh b hb)
          (fun l ls lb => port ⟨l,ls,lb⟩)
        exact mem_union_right _ (mem_biUnion.mpr ⟨l,ls,mem_filter.mpr ⟨hb,dist⟩⟩)
    have total := (card_le_card incl).trans (card_union_le _ _)
    have ports := card_union_le (col i∪col j) (D.biUnion col)
    have layers : (S.biUnion layer).card≤∑ i∈S,(layer i).card := card_biUnion_le
    right
    change Y.card ≤ G.secondSmallestDegree+(S.card-2)*v+∑ i∈S,(layer i).card
    omega
end Graph189ThreeColumns
end
-- Source module Graph189AsymmetricCharge
section
open SimpleGraph Finset
namespace Graph189AsymmetricCharge
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S X Y : Finset V}
theorem alternatives_general (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {v : V | v∉T}).Connected)
    (cap : ∀ v,G.distEven v≤1+G.secondSmallestDegree)
    (xs : X⊆A) (ys : Y⊆B) (xh : ∀ a∈X,G.secondSmallestDegree ≤ G.degree a)
    (yh : ∀ b∈Y,G.secondSmallestDegree ≤ G.degree b) (many : G.secondSmallestDegree < X.card)
    {u v : ℕ} (rank : u ≤ v)
    (sa : ∀ i∈S,(X.filter (G.Adj i)).card ≤ u)
    (sb : ∀ i∈S,(Y.filter (G.Adj i)).card ≤ v) :
    let k := G.secondSmallestDegree
    X.card*Y.card+S.card*X.card ≤ k*X.card+X.card+S.card*k*v ∨
      X.card*Y.card+S.card*X.card+(v-u)*(Y.card-k-(S.card-2)*v) ≤ k*X.card+S.card*u+S.card*k*v := by
  classical
  let k := G.secondSmallestDegree
  let A1 (i : V) := X.filter (G.Adj i)
  let A2 (i : V) := X.filter (fun a => G.dist i a=2)
  let B1 (i : V) := Y.filter (G.Adj i)
  let B2 (i : V) := Y.filter (fun b => G.dist i b=2)
  let odd (i : V) := (A1 i).card*(B2 i).card+(A2 i).card*(B1 i).card
  have firstA (i : V) : X.filter (fun a => G.dist a i=1)=A1 i := by
    ext a
    simp only [A1,mem_filter,dist_eq_one_iff_adj]
    exact and_congr_right (fun _ => G.adj_comm a i)
  have secondA (i : V) : X.filter (fun a => G.dist a i=2)=A2 i := by
    ext a
    simp only [A2,mem_filter,dist_comm (u:=a) (v:=i)]
  have firstB (i : V) : Y.filter (fun b => G.dist i b=1)=B1 i := by
    simp only [B1,dist_eq_one_iff_adj]
  have raw := Graph189DebitedCutProduct.with_columns hc cut xs ys smaller cap xh yh
  simp only [firstA,secondA,firstB] at raw
  change X.card*Y.card+X.card*S.card ≤ X.card*k+(∑ i∈S,(A1 i).card)+∑ i∈S,odd i at raw
  have base : X.card*Y.card+S.card*X.card ≤ k*X.card+(∑ i∈S,(A1 i).card)+∑ i∈S,odd i := by
    simpa only [Nat.mul_comm X.card S.card,Nat.mul_comm X.card k] using raw
  have row (i : V) (hi : i∈S) : odd i+(v-u)*(B2 i).card ≤ k*v := by
    have both := Graph189PrivateQuota.two_layer_budget G
      (show G.distEven i ≤ k+1 by have h := cap i; change _≤1+k at h; omega) (A2 i) (B2 i)
      (cut.apart.mono ((filter_subset _ _).trans xs) ((filter_subset _ _).trans ys))
      (fun a ha => (mem_filter.mp ha).2) (fun b hb => (mem_filter.mp hb).2)
    have l := Nat.mul_le_mul_right (B2 i).card (sa i hi)
    have r := Nat.mul_le_mul_left (A2 i).card (sb i hi)
    have t := Nat.mul_le_mul_right v both
    have e : (v-u)+u=v := Nat.sub_add_cancel rank
    have ee := congrArg (fun z => z*(B2 i).card) e
    change (A1 i).card*(B2 i).card+(A2 i).card*(B1 i).card+(v-u)*(B2 i).card ≤ k*v
    change (A1 i).card*(B2 i).card ≤ u*(B2 i).card at l
    change (A2 i).card*(B1 i).card≤(A2 i).card*v at r
    nlinarith only [l,r,t,ee]
  have pack := Finset.sum_le_sum row
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,smul_eq_mul] at pack
  have leftCap : (∑ i∈S,(A1 i).card) ≤ S.card*u := by simpa [A1] using Finset.sum_le_sum sa
  have split := Graph189ThreeColumns.concentration_general hc cut cap xs ys xh yh many sb
  change (∑ i∈S,(A1 i).card) ≤ X.card ∨ Y.card ≤ k+(S.card-2)*v+(∑ i∈S,(B2 i).card) at split
  change X.card*Y.card+S.card*X.card ≤ k*X.card+X.card+S.card*k*v ∨
      X.card*Y.card+S.card*X.card+(v-u)*(Y.card-k-(S.card-2)*v) ≤ k*X.card+S.card*u+S.card*k*v
  have e : k*(S.card*v)=S.card*k*v := by ring
  rw [e] at pack
  rcases split with privatePorts | layer
  · left
    omega
  · right
    have count : Y.card-k-(S.card-2)*v≤∑ i∈S,(B2 i).card := by omega
    have extra := Nat.mul_le_mul_left (v-u) count
    omega
end Graph189AsymmetricCharge
end
-- Source module Graph189AlmostFullColumn
section
open SimpleGraph Finset Graph189PositiveEvenCut
namespace Graph189AlmostFullColumn
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S X Y : Finset V}
theorem opposite_population (connected : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {v : V | v∉T}).Connected)
    {k t : ℕ} (cap : ∀ v, G.distEven v ≤ k+1)
    (xs : X⊆A) (ys : Y⊆B) {i : V} (hi : i∈S)
    (near : k≤(X.filter (G.Adj i)).card+t) (small : 2*t < S.card) :
    Y.card ≤ k+(Y.filter (G.Adj i)).card+t := by
  classical
  let U := X.filter (G.Adj i)
  let F := Y.filter (G.Adj i)
  obtain ⟨b,hb,bi⟩ := (cut.contacts_of_minimum smaller hi).2
  let E := evenOthers G b \ U
  let T := S \ Graph189PortLabels.support G S b
  let K := E∪T
  have us : U⊆A := (filter_subset _ _).trans xs
  have ub (u : V) (hu : u∈U) : u≠b := fun eq => Finset.disjoint_left.mp cut.apart (us hu) (eq ▸ hb)
  have u2 (u : V) (hu : u∈U) : G.dist b u=2 :=
    Graph189PortDifference.cross_two connected cut.swap hb (us hu) bi (mem_filter.mp hu).2
  have uEven : U⊆evenOthers G b :=
    fun u hu => mem_even_others (ub u hu) (by simp [u2 u hu])
  have used := card_sdiff_add_card_eq_card uEven
  have emax := even_others_card (cap b)
  change E.card+U.card=_ at used
  change k ≤ U.card+t at near
  have ec : E.card ≤ t := by omega
  have debit := Graph189BoundaryDebit.even_quota connected cut.swap smaller cap us hb
  have hfilter : U.filter (fun u => Even (G.dist b u))=U :=
    filter_eq_self.mpr fun u hu => by simp [u2 u hu]
  rw [hfilter] at debit
  have ts := card_sdiff_add_card_eq_card (show Graph189PortLabels.support G S b⊆S from filter_subset _ _)
  change T.card+_=S.card at ts
  have tc : T.card ≤ t := by omega
  have ksmall : K.card < S.card := by
    have ku : K.card ≤ E.card+T.card := card_union_le _ _
    omega
  have bK : b∉K := by
    intro mem
    rcases mem_union.mp mem with e | missing
    · exact (mem_erase.mp (mem_sdiff.mp e).1).1 rfl
    · exact disjoint_left.mp cut.right_cut hb (mem_sdiff.mp missing).1
  have adjacent {v : V} (vb : v∈B) (vE : v∉E) (vb' : v≠b) : G.Adj b v := by
    by_contra nonadj
    have vK : v∉K := fun h => (mem_union.mp h).elim vE
      (fun hT => disjoint_left.mp cut.right_cut vb (mem_sdiff.mp hT).1)
    let D := {w : V | w∉K}
    obtain ⟨p⟩ := smaller K ksmall (⟨v,vK⟩ : D) (⟨b,bK⟩ : D)
    let far (w : D) := w.val∈B ∧ w.val≠b ∧ ¬G.Adj b w.val
    obtain ⟨w,u,hw,hu,edge,_⟩ := Graph189CutSides.walk_exits (G:=G.induce D) far p
      ⟨vb,vb',nonadj⟩ (fun h => h.2.1 rfl)
    have wu : G.Adj w.val u.val := edge
    have bu : G.Adj b u.val := by
      rcases cut.cover u.val with ua | ub | ui
      · exact (cut.no_cross _ ua _ hw.1 wu.symm).elim
      · by_contra missing
        have un : u.val≠b := fun eq => hw.2.2 (eq ▸ wu.symm)
        exact hu ⟨ub,un,missing⟩
      · by_contra missing
        apply u.property
        exact mem_union_right _ (mem_sdiff.mpr ⟨ui,fun support => missing (mem_filter.mp support).2⟩)
    have w2 := Graph189PrivateQuota.exact_two connected bu wu.symm hw.2.1.symm hw.2.2
    apply w.property
    exact mem_union_left _ (mem_sdiff.mpr
      ⟨mem_even_others hw.2.1 (by simp [w2]),fun h => disjoint_left.mp cut.apart (us h) hw.1⟩)
  have incl : Y⊆F∪E∪evenOthers G i := by
    intro v hv
    by_cases port : G.Adj i v
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hv,port⟩))
    by_cases ve : v∈E
    · exact mem_union_left _ (mem_union_right _ ve)
    have vb' : v≠b := fun eq => port (eq ▸ bi.symm)
    have vi : v≠i := fun eq => disjoint_left.mp cut.right_cut (ys hv) (eq ▸ hi)
    have d := Graph189PrivateQuota.exact_two connected bi.symm (adjacent (ys hv) ve vb') vi.symm port
    exact mem_union_right _ (mem_even_others vi (by simp [d]))
  have full := (card_le_card incl).trans (card_union_le _ _)
  have two : (F∪E).card ≤ F.card+E.card := card_union_le _ _
  have remain := even_others_card (cap i)
  change Y.card ≤ k+F.card+t
  omega
end Graph189AlmostFullColumn
end
-- Source module Graph189ClosedSide
section
open SimpleGraph Finset Graph189PositiveEvenCut
namespace Graph189ClosedSide
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S U Y : Finset V}
theorem neighborhood (cut : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {v : V | v∉T}).Connected)
    {b : V} (hb : b∈B) {k t : ℕ} (cap : G.distEven b ≤ k+1)
    (us : U⊆A) (uEven : U⊆evenOthers G b) (used : k ≤ U.card+t)
    (contacts : t<(Graph189PortLabels.support G S b).card)
    (connected : G.Connected) :
    ∃ E : Finset V, E.card ≤ t ∧ ∀ v∈B,v∉E → v≠b → G.Adj b v := by
  classical
  let E := evenOthers G b \ U
  let T := S \ Graph189PortLabels.support G S b
  let K := E∪T
  have counts := card_sdiff_add_card_eq_card uEven
  change E.card+U.card=_ at counts
  have emax := even_others_card cap
  have ec : E.card ≤ t := by omega
  have ts := card_sdiff_add_card_eq_card (show Graph189PortLabels.support G S b⊆S from filter_subset _ _)
  change T.card+(Graph189PortLabels.support G S b).card=S.card at ts
  have ksmall : K.card < S.card := by
    have ku : K.card ≤ E.card+T.card := card_union_le _ _
    omega
  have bK : b∉K := by
    intro mem
    rcases mem_union.mp mem with e | missing
    · exact (mem_erase.mp (mem_sdiff.mp e).1).1 rfl
    · exact disjoint_left.mp cut.right_cut hb (mem_sdiff.mp missing).1
  have adjacent {v : V} (vb : v∈B) (vE : v∉E) (vb' : v≠b) : G.Adj b v := by
    by_contra nonadj
    have vK : v∉K := fun h => (mem_union.mp h).elim vE
      (fun hT => disjoint_left.mp cut.right_cut vb (mem_sdiff.mp hT).1)
    let D := {w : V | w∉K}
    obtain ⟨p⟩ := smaller K ksmall (⟨v,vK⟩ : D) (⟨b,bK⟩ : D)
    let far (w : D) := w.val∈B ∧ w.val≠b ∧ ¬G.Adj b w.val
    obtain ⟨w,u,hw,hu,edge,_⟩ := Graph189CutSides.walk_exits (G:=G.induce D) far p
      ⟨vb,vb',nonadj⟩ (fun h => h.2.1 rfl)
    have wu : G.Adj w.val u.val := edge
    have bu : G.Adj b u.val := by
      rcases cut.cover u.val with ua | ub | ui
      · exact (cut.no_cross _ ua _ hw.1 wu.symm).elim
      · by_contra missing
        have un : u.val≠b := fun eq => hw.2.2 (eq ▸ wu.symm)
        exact hu ⟨ub,un,missing⟩
      · by_contra missing
        apply u.property
        exact mem_union_right _ (mem_sdiff.mpr ⟨ui,fun support => missing (mem_filter.mp support).2⟩)
    have w2 := Graph189PrivateQuota.exact_two connected bu wu.symm hw.2.1.symm hw.2.2
    apply w.property
    exact mem_union_left _ (mem_sdiff.mpr
      ⟨mem_even_others hw.2.1 (by simp [w2]),fun h => disjoint_left.mp cut.apart (us h) hw.1⟩)
  exact ⟨E,ec,fun _ vb ve ne => adjacent vb ve ne⟩
theorem second_column (cut : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {v : V | v∉T}).Connected)
    {b : V} (hb : b∈B) {k t : ℕ} (cap : G.distEven b ≤ k+1)
    (us : U⊆A) (uEven : U⊆evenOthers G b) (used : k ≤ U.card+t)
    (contacts : t<(Graph189PortLabels.support G S b).card) (connected : G.Connected)
    (ys : Y⊆B) {j : V} (hj : j∈S) (bj : G.Adj b j) :
    Y.card≤(Y.filter (G.Adj j)).card+(Y.filter (fun v => G.dist j v=2)).card+t := by
  classical
  obtain ⟨E,emax,near⟩ := neighborhood cut smaller hb cap us uEven used contacts connected
  let F := Y.filter (G.Adj j)
  let D := Y.filter (fun v => G.dist j v=2)
  have incl : Y⊆F∪D∪E := by
    intro v hv
    by_cases port : G.Adj j v
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hv,port⟩))
    by_cases e : v∈E
    · exact mem_union_right _ e
    have vb : v≠b := fun eq => port (eq ▸ bj.symm)
    have vj : v≠j := fun eq => disjoint_left.mp cut.right_cut (ys hv) (eq ▸ hj)
    have d := Graph189PrivateQuota.exact_two connected bj.symm (near v (ys hv) e vb) vj.symm port
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hv,d⟩))
  have nf := (card_le_card incl).trans (card_union_le _ _)
  have nc := card_union_le F D
  change Y.card ≤ F.card+D.card+t
  omega
end Graph189ClosedSide
end
-- Source module Graph189SaturatedOpposite
section
open SimpleGraph Finset Graph189PositiveEvenCut
namespace Graph189SaturatedOpposite
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S X Y : Finset V}
theorem population (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {v : V | v∉T}).Connected)
    (cap : ∀ v,G.distEven v≤1+G.secondSmallestDegree)
    (xs : X⊆A) (ys : Y⊆B) (xh : ∀ a∈X,G.secondSmallestDegree ≤ G.degree a)
    (yh : ∀ b∈Y,G.secondSmallestDegree ≤ G.degree b) (many : G.secondSmallestDegree < X.card)
    {i : V} (hi : i∈S) (sat : G.secondSmallestDegree≤(Y.filter (G.Adj i)).card) :
    Y.card+S.card*X.card ≤ G.secondSmallestDegree+S.card*(2*G.secondSmallestDegree) := by
  classical
  let k := G.secondSmallestDegree
  let U := Y.filter (G.Adj i)
  let A1 (j : V) := X.filter (G.Adj j)
  let A2 (j : V) := X.filter (fun v => G.dist j v=2)
  let B2 (j : V) := Y.filter (fun v => G.dist j v=2)
  have cp (v : V) : G.distEven v ≤ k+1 := by have h := cap v; change _≤1+k at h; omega
  obtain ⟨a,aa,ai⟩ := (cut.contacts_of_minimum smaller hi).1
  have us : U⊆B := (filter_subset _ _).trans ys
  have u2 (u : V) (hu : u∈U) : G.dist a u=2 :=
    Graph189PortDifference.cross_two hc cut aa (us hu) ai (mem_filter.mp hu).2
  have uEven : U⊆evenOthers G a :=
    fun u hu => mem_even_others (fun h => disjoint_left.mp cut.apart aa (h ▸ us hu)) (by simp [u2 u hu])
  change k ≤ U.card at sat
  have em := even_others_card (cp a)
  have eq : U=evenOthers G a := eq_of_subset_of_card_le uEven (em.trans sat)
  have support := Graph189BoundaryDebit.even_quota hc cut smaller cp us aa
  have hfilter : U.filter (fun u => Even (G.dist a u))=U :=
    filter_eq_self.mpr fun u hu => by simp [u2 u hu]
  rw [hfilter] at support
  have full : Graph189PortLabels.support G S a=S :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have all (j : V) (hj : j∈S) : G.Adj a j :=
    (mem_filter.mp (show j∈Graph189PortLabels.support G S a from by rw [full]; exact hj)).2
  have spos : 0<(Graph189PortLabels.support G S a).card := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,ai⟩⟩
  have cover : Y⊆U∪S.biUnion B2 := by
    intro v hv
    by_cases some : ∃ j∈S,G.Adj j v
    · obtain ⟨j,hj,jv⟩ := some
      have ne : v≠a := fun h => disjoint_left.mp cut.apart aa (h ▸ ys hv)
      have d := Graph189PortDifference.cross_two hc cut aa (ys hv) (all j hj) jv
      exact mem_union_left _ (eq ▸ mem_even_others ne (by simp [d]))
    · obtain ⟨j,hj,d⟩ := Graph189ThreeColumns.nonport_second hc cut cap xs xh many (ys hv) (yh v hv)
          (fun j hj jv => some ⟨j,hj,jv⟩)
      exact mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hv,d⟩⟩)
  have row (j : V) (hj : j∈S) : (B2 j).card+X.card≤2*k := by
    obtain ⟨b,bb,bj⟩ := (cut.contacts_of_minimum smaller hj).2
    have a1 := Graph189PortDifference.common_label_capacity hc cut (X:=A1 j)
      ((filter_subset _ _).trans xs) (fun v hv => (mem_filter.mp hv).2.symm) bb bj cp
    have known := Graph189ClosedSide.second_column cut.swap smaller aa (cp a) us uEven
      (t:=0) (by omega) spos hc xs hj (all j hj)
    change X.card≤(A1 j).card+(A2 j).card+0 at known
    have quota := Graph189PrivateQuota.two_layer_budget G (cp j) (A2 j) (B2 j)
      (cut.apart.mono ((filter_subset _ _).trans xs) ((filter_subset _ _).trans ys))
      (fun v hv => (mem_filter.mp hv).2) (fun v hv => (mem_filter.mp hv).2)
    omega
  have rows := Finset.sum_le_sum row
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at rows
  have reach := (card_le_card cover).trans (card_union_le _ _)
  have layers : (S.biUnion B2).card≤∑ j∈S,(B2 j).card := card_biUnion_le
  have uk := (card_le_card uEven).trans em
  change Y.card+S.card*X.card ≤ k+S.card*(2*k)
  omega
end Graph189SaturatedOpposite
end
-- Source module Graph189CutColumnCaps
section
open Finset SimpleGraph
namespace Graph189CutColumnCaps
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S X Y : Finset V}
theorem below_threshold (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {v : V | v∉T}).Connected)
    {k t : ℕ} (cap : ∀ v, G.distEven v ≤ k+1) (xs : X⊆A) (ys : Y⊆B)
    (room : 2*t < S.card) (many : 2*k+t < Y.card) {i : V} (hi : i∈S) :
    (X.filter (G.Adj i)).card+t < k := by
  classical
  by_contra! near
  have close := Graph189AlmostFullColumn.opposite_population hc cut smaller cap xs ys hi near room
  obtain ⟨a,aa,ai⟩ := (cut.contacts_of_minimum smaller hi).1
  have bound := Graph189PortDifference.common_label_capacity hc cut.swap
    (X:=Y.filter (G.Adj i)) ((filter_subset _ _).trans ys)
    (fun b hb => (mem_filter.mp hb).2.symm) aa ai cap
  omega
end Graph189CutColumnCaps
end
-- Source module Graph189FourCutSaturationFacts
section
open SimpleGraph Finset Graph189FourCutSaturationTable
namespace Graph189FourCutSaturationFacts
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S X Y : Finset V}
theorem first_column (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (smaller : ∀ T : Finset V, T.card < S.card → (G.induce {v : V | v∉T}).Connected)
    (four : S.card=4) (cap : ∀ v,G.distEven v≤1+G.secondSmallestDegree)
    (xs : X⊆A) (ys : Y⊆B) (xh : ∀ a∈X,G.secondSmallestDegree ≤ G.degree a)
    (yh : ∀ b∈Y,G.secondSmallestDegree ≤ G.degree b) {i : V} (hi : i∈S) :
    (X.filter (G.Adj i)).card ≤ level G.secondSmallestDegree X.card Y.card := by
  classical
  let k := G.secondSmallestDegree
  have cp (v : V) : G.distEven v ≤ k+1 := by simpa only [k,Nat.add_comm] using cap v
  change _ ≤ level k X.card Y.card
  unfold level
  split
  next high =>
    have h := Graph189CutColumnCaps.below_threshold hc cut smaller cp xs ys
      (t:=1) (by omega) high hi
    omega
  next low =>
    split
    next middle =>
      rcases middle with large|⟨many,aboveCutoff⟩
      · have h := Graph189CutColumnCaps.below_threshold hc cut smaller cp xs ys
          (t:=0) (by omega) (by omega) hi
        omega
      · by_contra! full
        have h := Graph189SaturatedOpposite.population hc cut.swap smaller cap ys xs yh xh many hi
          (show G.secondSmallestDegree≤(X.filter (G.Adj i)).card by change k ≤ _; omega)
        change X.card+S.card*Y.card ≤ k+S.card*(2*k) at h
        rw [four] at h
        omega
    next other =>
      obtain ⟨b,bb,bi⟩ := (cut.contacts_of_minimum smaller hi).2
      exact Graph189PortDifference.common_label_capacity hc cut
        (X:=(X.filter (G.Adj i))) ((filter_subset _ _).trans xs)
        (fun v hv => (mem_filter.mp hv).2.symm) bb bi cp
theorem population_data (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (minimum : S.card=G.vertexConnectivity) (four : S.card=4)
    (cap : ∀ v, G.distEven v≤1+G.secondSmallestDegree)
    (orient : (A.filter (fun a => G.secondSmallestDegree ≤ G.degree a)).card≤
      (B.filter (fun b => G.secondSmallestDegree ≤ G.degree b)).card) :
    let k := G.secondSmallestDegree
    let x := (A.filter (fun a => k ≤ G.degree a)).card
    let y := (B.filter (fun b => k ≤ G.degree b)).card
    (Fintype.card V ≤ x+y+5) ∧ x*(y+4) ≤ k*x+4*k*(k+1) ∧
      (k < x → Charge k x y) := by
  classical
  let k := G.secondSmallestDegree
  let X := A.filter (fun a => k ≤ G.degree a)
  let Y := B.filter (fun b => k ≤ G.degree b)
  have xs : X⊆A := filter_subset _ _
  have ys : Y⊆B := filter_subset _ _
  have xh (a : V) (ha : a∈X) : k ≤ G.degree a := (mem_filter.mp ha).2
  have yh (b : V) (hb : b∈Y) : k ≤ G.degree b := (mem_filter.mp hb).2
  have smaller (T : Finset V) (lt : T.card < S.card) :=
    Graph189CutSides.connected_after_smaller_deletion (G:=G) T (lt.trans_eq minimum)
  have cross := Graph189CrossBoundaryProduct.high_product cut hc smaller cap
  change X.card*Y.card+X.card*S.card ≤ X.card*k+S.card*(k*k)+S.card*k at cross
  rw [four] at cross
  have base : X.card*(Y.card+4) ≤ k*X.card+4*k*(k+1) := by nlinarith only [cross]
  have pop := Graph189MinimumQuotas.high_population_lower cut
  change (Fintype.card V:ℤ)-S.card-1≤(X.card:ℤ)+Y.card at pop
  rw [four] at pop
  have sa (i : V) (iS : i∈S) := first_column hc cut smaller four cap xs ys xh yh iS
  have sb (i : V) (iS : i∈S) := first_column hc cut.swap smaller four cap ys xs yh xh iS
  have lower : Fintype.card V ≤ X.card+Y.card+5 := by omega
  refine ⟨lower,base,fun many => ?_⟩
  have h := Graph189AsymmetricCharge.alternatives_general hc cut smaller cap xs ys xh yh many
    (level_order (k:=k) orient) sa sb
  simpa [four,Charge,k] using h
theorem quotas (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (minimum : S.card=G.vertexConnectivity) (four : S.card=4)
    (cap : ∀ v, G.distEven v≤1+G.secondSmallestDegree)
    (lo : 33 ≤ G.secondSmallestDegree) (hi : G.secondSmallestDegree≤35)
    (order : 6*G.secondSmallestDegree ≤ Fintype.card V+19)
    (orient : (A.filter (fun a => G.secondSmallestDegree ≤ G.degree a)).card≤
      (B.filter (fun b => G.secondSmallestDegree ≤ G.degree b)).card) :
    let k := G.secondSmallestDegree
    let x := (A.filter (fun a => k ≤ G.degree a)).card
    let y := (B.filter (fun b => k ≤ G.degree b)).card
    Good k x y := by
  obtain ⟨pop,base,charge⟩ := population_data hc cut minimum four cap orient
  exact Graph189FourCutSaturationTable.quotas lo hi orient (by omega) base charge
end Graph189FourCutSaturationFacts
end
-- Source module Graph189TwofoldCover
section
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189TwofoldCover
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {A B S Y : Finset V}
omit [Fintype V] in
theorem odd_noncontact (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    {x y : V} (hx : x ∈ A) (hy : y ∈ B) (bound : G.dist x y ≤ 4)
    (odd : ¬ Even (G.dist x y)) (nonport : ∀ j ∈ S, ¬ G.Adj j y) :
    ∃ j ∈ S, G.Adj x j ∧ G.dist j y = 2 := by
  have nx : G.dist x y ≠ 1 := fun eq => sides.no_cross x hx y hy (dist_eq_one_iff_adj.mp eq)
  have d3 : G.dist x y = 3 := by rw [Nat.even_iff] at odd; omega
  obtain ⟨p,hp⟩ := (hc x y).exists_walk_length_eq_dist
  obtain ⟨j,hj,hm⟩ := sides.meets hx hy p
  have lengths := congrArg SimpleGraph.Walk.length (Walk.take_spec p hm)
  rw [SimpleGraph.Walk.length_append] at lengths
  have left := G.dist_le (p.takeUntil j hm)
  have right := G.dist_le (p.dropUntil j hm)
  have tri := hc.dist_triangle (u:=x) (v:=j) (w:=y)
  have xj : G.dist x j ≠ 0 := fun eq =>
    Finset.disjoint_left.mp sides.left_cut hx ((hc.dist_eq_zero_iff.mp eq).symm ▸ hj)
  have jy : G.dist j y ≠ 0 := fun eq =>
    Finset.disjoint_left.mp sides.right_cut hy ((hc.dist_eq_zero_iff.mp eq) ▸ hj)
  have jy' : G.dist j y ≠ 1 := fun eq => nonport j hj (dist_eq_one_iff_adj.mp eq)
  exact ⟨j,hj,dist_eq_one_iff_adj.mp (by omega),by omega⟩
variable [Nontrivial V] [DecidableRel G.Adj]
omit [Fintype V] [DecidableEq V] [Nontrivial V] in
theorem private_predecessor (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    {i y : V} (hy : y ∈ B) (hi : i ∈ S) (two : G.dist i y = 2)
    (nonport : ∀ j ∈ S, ¬G.Adj j y)
    (unique : ∀ j ∈ S, G.dist j y = 2 → i = j) :
    ∃ v ∈ B, S.filter (G.Adj v) = {i} := by
  classical
  have ed : G.edist i y = 2 := by rw [←(hc i y).coe_dist_eq_edist,two]; rfl
  obtain ⟨v,hv⟩ := (edist_eq_two_iff.mp ed).2.2
  obtain ⟨iv,yv⟩ := G.mem_commonNeighbors.mp hv
  have vb : v ∈ B := by
    rcases sides.cover v with va | vb | vs
    · exact (sides.no_cross v va y hy yv.symm).elim
    · exact vb
    · exact (nonport v vs yv.symm).elim
  refine ⟨v,vb,?_⟩
  ext j
  constructor
  · intro h
    obtain ⟨js,vj⟩ := mem_filter.mp h
    have ne : j ≠ y := fun eq => Finset.disjoint_left.mp sides.right_cut hy (eq ▸ js)
    have lo := (hc j y).one_lt_dist_of_ne_of_not_adj ne (nonport j js)
    have up := hc.dist_triangle (u:=j) (v:=v) (w:=y)
    rw [dist_eq_one_iff_adj.mpr vj.symm,dist_eq_one_iff_adj.mpr yv.symm] at up
    exact mem_singleton.mpr (unique j js (by omega)).symm
  · rintro h
    obtain rfl := mem_singleton.mp h
    exact mem_filter.mpr ⟨hi,iv.symm⟩
end Graph189TwofoldCover
end
-- Source module Graph189SoleNearestData
section
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189SoleNearestSides
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S : Finset V}
structure Witness (G : SimpleGraph V) [DecidableRel G.Adj] (A S : Finset V) (x i : V) : Prop where
  side : x∈A
  anchor : i∈S
  high : G.secondSmallestDegree ≤ G.degree x
  nonport : ∀ j∈S, ¬G.Adj j x
  two : G.dist i x=2
  unique : ∀ j∈S, G.dist j x=2 → i=j
theorem debit (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (sc : S.card ≤ G.vertexConnectivity) (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1)
    {x i : V} (w : Witness G A S x i) :
    (B.filter (G.Adj i)).card+S.card ≤ G.secondSmallestDegree+1 ∧
    ((B.filter (fun y => G.secondSmallestDegree ≤ G.degree y)).filter (fun y => ¬G.Adj i y)).card+S.card ≤ G.secondSmallestDegree := by
  classical
  let k := G.secondSmallestDegree
  let N := B.filter (G.Adj i)
  let Y := B.filter (fun y => G.secondSmallestDegree ≤ G.degree y)
  let R := Y.filter (fun y => ¬G.Adj i y)
  have smaller (T : Finset V) (h : T.card < S.card) := Graph189CutSides.connected_after_smaller_deletion
    (G:=G) T (h.trans_le sc)
  obtain ⟨v,va,pv⟩ := Graph189TwofoldCover.private_predecessor hc sides.swap w.side w.anchor
    w.two w.nonport w.unique
  have vp : i∈S.filter (G.Adj v) := by rw [pv]; exact mem_singleton_self i
  have vi : G.Adj v i := (mem_filter.mp vp).2
  have nsub : N⊆B := filter_subset _ _
  have nEven : N.filter (fun y => Even (G.dist v y))=N := filter_eq_self.mpr (by
    intro y hy
    obtain ⟨yb,iy⟩ := mem_filter.mp hy
    rw [Graph189PortDifference.cross_two hc sides va yb vi iy]
    decide)
  have left := Graph189BoundaryDebit.even_quota hc sides smaller cap nsub va
  rw [nEven,show Graph189PortLabels.support G S v={i} from pv,card_singleton] at left
  have empty : Graph189PortLabels.support G S x=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨js,e⟩ := mem_filter.mp hj
    exact w.nonport j js e.symm
  have rsub : R⊆B := (filter_subset _ _).trans (filter_subset _ _)
  have rEven : R.filter (fun y => Even (G.dist x y))=R := filter_eq_self.mpr (by
    intro y hy
    obtain ⟨ys,no⟩ := mem_filter.mp hy
    obtain ⟨yb,high⟩ := mem_filter.mp ys
    have near : G.dist y x≤4 := by
      have bound := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u:=y) (v:=x)).trans
        (diameter_le_five hc (fun v => by simpa only [Nat.add_comm] using cap v))
      have not5 : G.dist y x≠5 := by
        intro d
        rcases five_endpoints hc cap y x d with bad|bad
        · exact (not_lt_of_ge high) bad
        · exact (not_lt_of_ge w.high) bad
      omega
    rw [G.dist_comm (u:=x) (v:=y)]
    by_contra odd
    obtain ⟨j,js,e,d⟩ := Graph189TwofoldCover.odd_noncontact hc sides.swap yb w.side near odd w.nonport
    exact no (by simpa only [w.unique j js d] using e.symm))
  have right := Graph189BoundaryDebit.even_quota hc sides smaller cap rsub w.side
  rw [rEven,empty,card_empty,Nat.add_zero] at right
  exact ⟨left,right⟩
end Graph189SoleNearestSides
end
-- Source module Graph189FourDegreeColumns
section
open Finset SimpleGraph
namespace Graph189FourDegreeColumns
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S X Y : Finset V}
theorem first_sum (cut : Graph189CutSides.CutSides G A B S) (xs : X⊆A) (ys : Y⊆B) (i : V) :
    (X.filter (G.Adj i)).card+(Y.filter (G.Adj i)).card ≤ G.maxDegree := by
  have d := cut.apart.mono ((filter_subset (G.Adj i) X).trans xs) ((filter_subset (G.Adj i) Y).trans ys)
  have inc : X.filter (G.Adj i) ∪ Y.filter (G.Adj i)⊆G.neighborFinset i := by
    intro x hx
    rcases mem_union.mp hx with h|h <;> exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2
  have h := card_le_card inc
  rw [card_union_of_disjoint d,G.card_neighborFinset_eq_degree] at h
  exact h.trans (G.degree_le_maxDegree i)
theorem first_bound (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (smaller : ∀T : Finset V,T.card < S.card → (G.induce {v : V | v∉T}).Connected)
    (four : S.card=4) (cp : ∀v,G.distEven v ≤ G.secondSmallestDegree+1)
    (xs : X⊆A) (ys : Y⊆B) (big : G.maxDegree+2 < Y.card) {i : V} (hi : i∈S) :
    (X.filter (G.Adj i)).card+2 ≤ G.secondSmallestDegree := by
  by_contra! fail
  have h := Graph189AlmostFullColumn.opposite_population hc cut smaller cp xs ys hi
    (t:=1) (by omega) (by omega)
  have degree := first_sum cut xs ys i
  omega
theorem weighted_cover (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (minimum : S.card ≤ G.vertexConnectivity) (cap : ∀v,G.distEven v≤1+G.secondSmallestDegree)
    (xs : X⊆A) (ys : Y⊆B) (xh : ∀a∈X,G.secondSmallestDegree ≤ G.degree a)
    (yh : ∀b∈Y,G.secondSmallestDegree ≤ G.degree b) (many : G.secondSmallestDegree < X.card) :
    2*Y.card≤∑ i∈S,(2*(Y.filter (G.Adj i)).card+
      (if (X.filter (G.Adj i)).card+S.card ≤ G.secondSmallestDegree+1 then 2 else 1)*
        (Y.filter (fun b => G.dist i b=2)).card) := by
  classical
  let w (i : V) : ℕ := if (X.filter (G.Adj i)).card+S.card ≤ G.secondSmallestDegree+1 then 2 else 1
  let fee (i b : V) : ℕ := (if G.Adj i b then 2 else 0)+(if G.dist i b=2 then w i else 0)
  have positive (i : V) : 1 ≤ w i := by simp only [w]; split <;> decide
  have row (b : V) (hb : b∈Y) : 2≤∑ i∈S,fee i b := by
    have unit (i : V) (hi : i∈S) := single_le_sum (fun j (_ : j∈S) => Nat.zero_le (fee j b)) hi
    by_cases port : ∃i∈S,G.Adj i b
    · obtain ⟨i,si,ib⟩ := port
      apply le_trans _ (unit i si)
      simp only [fee,if_pos ib]
      omega
    have np (i : V) (si : i∈S) (ib : G.Adj i b) := port ⟨i,si,ib⟩
    obtain ⟨i,si,di⟩ := Graph189ThreeColumns.nonport_second hc cut cap xs xh many (ys hb) (yh b hb) np
    by_cases unique : ∀ j∈S,G.dist j b=2 → i=j
    · have wit : Graph189SoleNearestSides.Witness G B S b i := ⟨ys hb,si,yh b hb,np,di,unique⟩
      have debit := (Graph189SoleNearestSides.debit hc cut.swap minimum
        (fun x => by simpa only [Nat.add_comm] using cap x) wit).1
      have sub := card_le_card (filter_subset_filter (G.Adj i) xs)
      have wi : w i=2 := if_pos (by omega)
      apply le_trans _ (unit i si)
      simp only [fee,if_pos di,wi]
      omega
    push Not at unique
    obtain ⟨j,sj,dj,diff⟩ := unique
    have sub : ({i,j}:Finset V)⊆S := insert_subset si (singleton_subset_iff.mpr sj)
    have h := sum_le_sum_of_subset_of_nonneg sub (fun a _ _ => Nat.zero_le (fee a b))
    apply le_trans _ h
    simp [diff,fee,di,dj]
    have pi := positive i
    have pj := positive j
    omega
  have total := sum_le_sum row
  simp only [sum_const,smul_eq_mul] at total
  rw [Finset.sum_comm] at total
  have col (i : V) : (∑ b∈Y,fee i b)=2*(Y.filter (G.Adj i)).card+
        w i*(Y.filter (fun b => G.dist i b=2)).card := by
    simp only [fee,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,Nat.mul_comm]
  simp_rw [col] at total
  simpa only [Nat.mul_comm Y.card 2] using total
end Graph189FourDegreeColumns
end
-- Source module Graph189FourDegreeFacts
section
open Finset SimpleGraph Graph189FourDegreeTable
namespace Graph189FourDegreeFacts
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A B S : Finset V}
theorem quotas (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (minimum : S.card=G.vertexConnectivity) (four : S.card=4)
    (cap : ∀v,G.distEven v≤1+G.secondSmallestDegree)
    (lo : 31 ≤ G.secondSmallestDegree) (hi : G.secondSmallestDegree≤32)
    (mx : G.maxDegree ≤ maxDeg G.secondSmallestDegree)
    (order : 6*G.secondSmallestDegree ≤ Fintype.card V+19)
    (orient : (A.filter (fun a => G.secondSmallestDegree ≤ G.degree a)).card≤
      (B.filter (fun b => G.secondSmallestDegree ≤ G.degree b)).card) :
    let k := G.secondSmallestDegree
    let x := (A.filter (fun a => k ≤ G.degree a)).card
    let y := (B.filter (fun b => k ≤ G.degree b)).card
    Graph189FourCutSaturationTable.Good k x y := by
  classical
  let k := G.secondSmallestDegree
  let X := A.filter (fun a => k ≤ G.degree a)
  let Y := B.filter (fun b => k ≤ G.degree b)
  have xs : X⊆A := filter_subset _ _
  have ys : Y⊆B := filter_subset _ _
  have xh (a : V) (ha : a∈X) : k ≤ G.degree a := (mem_filter.mp ha).2
  have yh (b : V) (hb : b∈Y) : k ≤ G.degree b := (mem_filter.mp hb).2
  obtain ⟨pop,base,charge⟩ := Graph189FourCutSaturationFacts.population_data hc cut minimum four cap orient
  change Fintype.card V ≤ X.card+Y.card+5 at pop
  change X.card ≤ Y.card at orient
  apply Graph189FourDegreeTable.quotas lo hi orient (by change 6*G.secondSmallestDegree ≤ X.card+Y.card+24; omega) base charge
  intro many
  change maxDeg k+2 < X.card at many
  change G.maxDegree ≤ maxDeg k at mx
  have cp (v : V) : G.distEven v ≤ k+1 := by simpa only [k,Nat.add_comm] using cap v
  have smaller (T : Finset V) (lt : T.card < S.card) := Graph189CutSides.connected_after_smaller_deletion
    (G:=G) T (lt.trans_eq minimum)
  have kx : k < X.card := by dsimp [maxDeg] at many; change k≤32 at hi; split_ifs at many <;> omega
  let a (i : V) := (X.filter (G.Adj i)).card
  let b (i : V) := (Y.filter (G.Adj i)).card
  let u (i : V) := (X.filter (fun x => G.dist i x=2)).card
  let v (i : V) := (Y.filter (fun y => G.dist i y=2)).card
  let f (i : V) := a i+(a i*v i+u i*b i)+(2*b i+(if a i+4 ≤ k+1 then 2 else 1)*v i)
  have combined (i : V) (si : i∈S) : f i ≤ rowCap k :=
    single lo hi
      (Graph189FourDegreeColumns.first_bound hc cut smaller four cp xs ys (by omega) si)
      (Graph189FourDegreeColumns.first_bound hc cut.swap smaller four cp ys xs (by omega) si)
      ((Graph189FourDegreeColumns.first_sum cut xs ys i).trans mx)
      (Graph189PrivateQuota.two_layer_budget G (cp i) _ _
        (cut.apart.mono ((filter_subset _ _).trans xs) ((filter_subset _ _).trans ys))
        (fun _ h => (mem_filter.mp h).2) (fun _ h => (mem_filter.mp h).2))
  have sum := sum_le_sum combined
  simp only [f,sum_add_distrib,sum_const,smul_eq_mul,four] at sum
  have coverage := Graph189FourDegreeColumns.weighted_cover hc cut minimum.le cap xs ys xh yh kx
  rw [four] at coverage
  have raw := Graph189DebitedCutProduct.with_columns hc cut xs ys smaller cap xh yh
  have aeq (i : V) : (X.filter fun x => G.dist x i=1).card=a i := by simp [a,dist_eq_one_iff_adj,G.adj_comm]
  have ueq (i : V) : (X.filter fun x => G.dist x i=2).card=u i := by simp [u,G.dist_comm]
  have beq (i : V) : (Y.filter fun y => G.dist i y=1).card=b i := by simp [b,dist_eq_one_iff_adj]
  simp only [aeq,ueq,beq,four] at raw
  change X.card*Y.card+X.card*4 ≤ X.card*k+(∑ i∈S,a i)+∑ i∈S,(a i*v i+u i*b i) at raw
  change 2*Y.card≤∑ i∈S,(2*b i+(if a i+4 ≤ k+1 then 2 else 1)*v i) at coverage
  simp only [sum_add_distrib] at raw coverage
  change X.card*(Y.card+4)+2*Y.card ≤ k*X.card+4*rowCap k
  rw [Nat.mul_add,Nat.mul_comm k X.card]
  omega
end Graph189FourDegreeFacts
end
-- Source module Graph189FourCutCommon
section
open Finset SimpleGraph
namespace Graph189FourCut
def Range (k n : ℕ) : Prop :=
  ((26 : ℤ) ≤ k ∧ 6 * (k : ℤ) ≤ (n : ℤ) + 10) ∨
  ((33 : ℤ) ≤ k ∧ 6 * (k : ℤ) ≤ (n : ℤ) + 19)
def ExtendedRange (k n Δ : ℕ) : Prop := Range k n ∨
  (31 ≤ k ∧ k≤32 ∧ 6*k ≤ n+19 ∧ Δ ≤ Graph189FourDegreeTable.maxDeg k)
theorem extended_floor {k n Δ : ℕ} (h : ExtendedRange k n Δ) : 26 ≤ k ∧ 6*k ≤ n+19 := by
  rcases h with (⟨_,_⟩|⟨_,_⟩)|⟨_,_,_,_⟩ <;> omega
private theorem large_population {k x y d : ℤ} (hk : 0 < k) (hd : 0 ≤ d)
    (margin : 3*d < 2*k) (total : 6*k-d ≤ x+y) (orient : x ≤ y)
    (product : x*y ≤ x*k+4*k*k) : 4*k < y := by
  by_contra! hy
  have yk : 0 ≤ y-k := by omega
  have right : 0 ≤ y-(3*k-d) := by omega
  have first := mul_nonneg (show 0 ≤ x-(6*k-d-y) by omega) yk
  have second := mul_nonneg (show 0 ≤ 4*k-y by omega) right
  have strict := mul_pos hk (show 0 < 2*k-3*d by omega)
  nlinarith
private theorem population_bounds {k n x y : ℤ}
    (region : (26 ≤ k ∧ 6*k ≤ n+10) ∨ (36 ≤ k ∧ 6*k ≤ n+19))
    (nonneg : 0 ≤ x) (total : n-5 ≤ x+y) (orient : x ≤ y)
    (product : x*y ≤ x*k+4*k*k)
    (charged : x*y+4*x ≤ x*k+4*k*k+4*k) :
    4*k < y ∧ 16*k-44+x < 4*y ∧ (x ≤ k → 12*k-12+x < 3*y) := by
  have hk : 0 < k := by rcases region with ⟨_,_⟩|⟨_,_⟩ <;> omega
  have big : 4*k < y := by
    rcases region with ⟨_,_⟩|⟨_,_⟩
    · exact large_population (d:=15) hk (by decide) (by omega) (by omega) orient product
    · by_cases boundary : k = 36
      · subst k
        by_contra! upper
        have first := mul_nonneg (show 0 ≤ x-(192-y) by omega) (show 0 ≤ y-32 by omega)
        have second := mul_nonneg (show 0 ≤ 144-y by omega) (show 0 ≤ y-80 by omega)
        nlinarith
      · exact large_population (d:=24) hk (by decide) (by omega) (by omega) orient product
  have extra := mul_nonneg nonneg (show 0 ≤ y-(4*k+1) by omega)
  have small : 3*x < 4*k := by
    by_contra! fail
    have m := mul_nonneg (show 0 ≤ 3*x-4*k by omega) (le_of_lt hk)
    nlinarith
  refine ⟨big, ?_, ?_⟩
  · rcases region with ⟨_,_⟩|⟨_,_⟩
    · omega
    · by_cases eq : k = 37
      · subst k
        have : x ≤ 48 := by nlinarith
        omega
      · omega
  · intro xk
    rcases region with ⟨_,_⟩|⟨_,_⟩ <;> omega
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S : Finset V}
theorem two_common_extended (hc : G.Connected) (cut : Graph189CutSides.CutSides G A B S)
    (deletion : ∀ z : V, (G.induce {v : V | v ≠ z}).Connected)
    (minimum : S.card = G.vertexConnectivity) (four : S.card = 4)
    (cap : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    (orient : (A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card ≤
      (B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card)
    (region : ExtendedRange G.secondSmallestDegree (Fintype.card V) G.maxDegree) :
    S.card*G.secondSmallestDegree < (B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)).card ∧
    (S.card+1)*G.secondSmallestDegree+S.card+1 < Fintype.card V ∧
    2 ≤ (S.filter (fun i => ∀ a ∈ A, G.secondSmallestDegree ≤ G.degree a → G.Adj a i)).card := by
  classical
  let k := G.secondSmallestDegree
  let X := A.filter (fun v => k ≤ G.degree v)
  let Y := B.filter (fun v => k ≤ G.degree v)
  let C := S.filter (fun i => ∀ a ∈ A, k ≤ G.degree a → G.Adj a i)
  have cs : C ⊆ S := filter_subset _ _
  have sm (T : Finset V) (lt : T.card < S.card) :=
    Graph189CutSides.connected_after_smaller_deletion (G:=G) T (lt.trans_eq minimum)
  have cp (v : V) : G.distEven v ≤ k+1 := by simpa only [k,Nat.add_comm] using cap v
  have total := Graph189MinimumQuotas.high_population_lower cut
  have prod := cut.high_product hc sm cap
  have debited := Graph189CrossBoundaryProduct.high_product cut hc sm cap
  change X.card*Y.card+X.card*S.card ≤ X.card*k+S.card*(k*k)+S.card*k at debited
  change X.card*Y.card ≤ X.card*k+S.card*(k*k) at prod
  change (Fintype.card V : ℤ)-S.card-1 ≤ (X.card:ℤ)+Y.card at total
  rw [four] at prod total debited
  have prodZ : (X.card:ℤ)*Y.card ≤ X.card*k+4*((k:ℤ)*k) := by exact_mod_cast prod
  have debitZ : (X.card:ℤ)*Y.card+X.card*4 ≤ X.card*k+4*((k:ℤ)*k)+4*k := by exact_mod_cast debited
  have bounds : 4*(k:ℤ) < Y.card ∧ 16*(k:ℤ)-44+X.card<4*Y.card ∧
      ((X.card:ℤ) ≤ k → 12*(k:ℤ)-12+X.card<3*Y.card) := by
    rcases region with historical|⟨lo,hi,order,mx⟩
    · by_cases old : ((26:ℤ) ≤ k ∧ 6*(k:ℤ)≤(Fintype.card V:ℤ)+10) ∨
          ((36:ℤ) ≤ k ∧ 6*(k:ℤ)≤(Fintype.card V:ℤ)+19)
      · exact population_bounds old (by positivity) (by omega) (by exact_mod_cast orient)
          (by nlinarith) (by nlinarith)
      · change ((26:ℤ) ≤ k ∧ 6*(k:ℤ)≤(Fintype.card V:ℤ)+10) ∨
            ((33:ℤ) ≤ k ∧ 6*(k:ℤ)≤(Fintype.card V:ℤ)+19) at historical
        have special := Graph189FourCutSaturationFacts.quotas hc cut minimum four cap
          (by change 33 ≤ k; omega) (by change k≤35; omega)
          (by change 6*k ≤ Fintype.card V+19; omega) orient
        change 4*k < Y.card ∧ 16*k+X.card<4*Y.card+44 ∧ (X.card ≤ k → 12*k+X.card<3*Y.card+12) at special
        omega
    · have special := Graph189FourDegreeFacts.quotas hc cut minimum four cap lo hi mx order orient
      change 4*k < Y.card ∧ 16*k+X.card<4*Y.card+44 ∧ (X.card ≤ k → 12*k+X.card<3*Y.card+12) at special
      omega
  obtain ⟨large,noPrivate,noResidual⟩ := bounds
  have big : S.card*k < Y.card := by rw [four]; exact_mod_cast large
  have room : (S.card+1)*k+S.card+1 < Fintype.card V := by
    rw [four]
    have h := extended_floor region
    dsimp only [k]
    omega
  refine ⟨big,room,?_⟩
  change 2 ≤ C.card
  have contact (i : V) (hi : i ∈ S) := Graph189HighLabel.all_labels_in_order_range hc cut deletion sm cp
    (big.trans_le (card_le_card (show Y ⊆ B from filter_subset _ _))) room hi
  have debit (a : V) (ha : a ∈ A) := Graph189BoundaryDebit.even_quota hc cut sm cp (Y:=Y) (filter_subset _ _) ha
  have common (a : V) (ha : a ∈ A) (ah : k ≤ G.degree a) (j : V) (jc : j ∈ C) :=
    (mem_filter.mp jc).2 a ha ah
  have missing {j : V} (js : j ∈ S) : j ∉ C ↔ ∃ y ∈ X, ¬G.Adj y j := by
    constructor
    · intro miss
      by_contra! all
      exact miss (mem_filter.mpr ⟨js,fun a ha ah => all a (mem_filter.mpr ⟨ha,ah⟩)⟩)
    · rintro ⟨a,ha,miss⟩ jc
      exact miss (common a (mem_filter.mp ha).1 (mem_filter.mp ha).2 j jc)
  have part := card_sdiff_add_card_eq_card cs
  rcases Graph189CutFamilies.singleton_or_two_missing hc cut sm deletion cap big room with singles|few
  · have privatePorts (a : V) (ha : a ∈ A) (ah : k ≤ G.degree a) :
        (Graph189PortLabels.support G S a \ C).card ≤ 1 := by
      have eq : (Graph189PortLabels.support G S a \ C) =
          (Graph189PortLabels.support G S a).filter (fun i => ∃ y ∈ X, ¬G.Adj y i) := by
        ext i
        constructor
        · intro h
          obtain ⟨hi,nc⟩ := mem_sdiff.mp h
          exact mem_filter.mpr ⟨hi,(missing (mem_filter.mp hi).1).mp nc⟩
        · intro h
          obtain ⟨hi,miss⟩ := mem_filter.mp h
          exact mem_sdiff.mpr ⟨hi,(missing (mem_filter.mp hi).1).mpr miss⟩
      rw [eq]
      exact singles a (mem_filter.mpr ⟨ha,ah⟩)
    by_contra! thin
    by_cases empty : C = ∅
    · have one (a : V) (ha : a ∈ A) (ah : k ≤ G.degree a) := privatePorts a ha ah
      simp only [empty,sdiff_empty] at one
      have q := Graph189PrivateQuota.private_from_residual hc cut cp contact one debit
      change ((X.card:ℤ)+Y.card)*S.card ≤ ((S.card:ℤ)*k-S.card*((S.card:ℤ)-1)+X.card+1)*S.card+X.card at q
      rw [four] at q
      omega
    · have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
      have cc : C.card=1 := by omega
      have dd : (S \ C).card=3 := by omega
      obtain ⟨i,ic⟩ := card_pos.mp pos
      obtain ⟨b,hb,bi⟩ := (cut.contacts_of_minimum sm (cs ic)).2
      have xk := Graph189PortDifference.common_label_capacity hc cut (X:=X) (filter_subset _ _)
        (fun a ha => common a (mem_filter.mp ha).1 (mem_filter.mp ha).2 i ic) hb bi cp
      have contradiction := noResidual (by exact_mod_cast xk)
      have q := Graph189PrivateQuota.residual_singleton_quota hc cut C cs (card_pos.mp (by omega)) cp
        (fun j hj => contact j (mem_sdiff.mp hj).1) common privatePorts debit
      change ((X.card:ℤ)+Y.card)*((S \ C).card:ℤ) ≤ ((S.card:ℤ)*k-((S \ C).card:ℤ)*(((S \ C).card:ℤ)-1)+X.card+C.card+1)*((S \ C).card:ℤ)+X.card at q
      rw [four,cc,dd] at q
      omega
  · have eq : (S \ C) = S.filter (fun i => ∃ y ∈ X, ¬G.Adj y i) := by
      ext i
      constructor
      · intro h
        obtain ⟨hi,nc⟩ := mem_sdiff.mp h
        exact mem_filter.mpr ⟨hi,(missing hi).mp nc⟩
      · intro h
        obtain ⟨hi,miss⟩ := mem_filter.mp h
        exact mem_sdiff.mpr ⟨hi,(missing hi).mpr miss⟩
    change (S.filter (fun i => ∃ y ∈ X, ¬G.Adj y i)).card ≤ 2 at few
    rw [← eq] at few
    omega
end Graph189FourCut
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
-- Source module Graph189ResidualDoubleCharge
section
namespace Graph189ResidualDoubleCharge
open Finset
variable {I V : Type*}
open scoped Classical in
theorem budget (C D : Finset I) (Y : Finset V)
    (rep near : I → V → Prop) {k : ℕ}
    (pay : ∀ y ∈ Y, (∃ i ∈ D, rep i y) ∨
      2 ≤ (C.filter (fun i => near i y)).card + (D.filter (fun i => near i y)).card)
    (rcap : ∀ i ∈ D, (Y.filter (rep i)).card ≤ k)
    (ccap : ∀ i ∈ C, (Y.filter (near i)).card ≤ k) :
    2*Y.card ≤ (2*D.card+C.card)*k + ∑ i ∈ D, (Y.filter (near i)).card := by
  classical
  have swap (R : Finset I) (p : I → V → Prop) :
      (∑ y ∈ Y, (R.filter fun i => p i y).card) =
      ∑ i ∈ R, (Y.filter fun y => p i y).card := by
    simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
    exact Finset.sum_comm
  have point (y : V) (hy : y ∈ Y) :
      2 ≤ 2*(D.filter (fun i => rep i y)).card+
        ((C.filter (fun i => near i y)).card+(D.filter (fun i => near i y)).card) := by
    rcases pay y hy with ⟨i,hi,hit⟩ | bound
    · have pos : 0 < (D.filter (fun j => rep j y)).card :=
        card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,hit⟩⟩
      omega
    · omega
  have total := Finset.sum_le_sum point
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.sum_add_distrib,← Finset.mul_sum,
    swap D rep,swap C near,swap D near] at total
  have r := Finset.sum_le_sum rcap
  have c := Finset.sum_le_sum ccap
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at r c
  nlinarith only [total,r,c]
end Graph189ResidualDoubleCharge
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
-- Source module Graph189ResidualPrivatePort
section
namespace Graph189ResidualPrivatePort
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S : Finset V}
omit [Nontrivial V] [DecidableRel G.Adj] in
theorem even_row {k : ℕ} (Y : Finset V) {a : V} (out : a ∉ Y)
    (cap : G.distEven a ≤ k+1) : (Y.filter fun y => Even (G.dist a y)).card ≤ k := by
  classical
  let E := univ.filter fun y => Even (G.dist a y)
  have self : a ∈ E := by simp [E]
  have sub : (Y.filter fun y => Even (G.dist a y)) ⊆ E.erase a := by
    intro y hy
    obtain ⟨ym,h⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨fun e => out (e ▸ ym),mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have h := card_le_card sub
  have e := card_erase_add_one self
  change E.card ≤ k+1 at cap
  omega
theorem double_cover (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (C : Finset V) (cs : C ⊆ S) (two : 2 ≤ (S \ C).card)
    (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1)
    (contacts : ∀ i ∈ S \ C, ∃ a ∈ A, G.secondSmallestDegree ≤ G.degree a ∧ G.Adj a i)
    (common : ∀ a ∈ A, G.secondSmallestDegree ≤ G.degree a → ∀ i ∈ C, G.Adj a i)
    (single : ∀ a ∈ A, G.secondSmallestDegree ≤ G.degree a →
      (Graph189PortLabels.support G S a \ C).card ≤ 1)
    (absent : ¬ ∃ i ∈ C, ∃ b ∈ B, G.secondSmallestDegree ≤ G.degree b ∧
      S.filter (G.Adj b) = {i}) :
    let Y := B.filter (fun y => G.secondSmallestDegree ≤ G.degree y)
    2*Y.card ≤ (2*(S \ C).card+C.card)*G.secondSmallestDegree +
      ∑ i ∈ S \ C, (Y.filter (fun y => G.dist i y = 2)).card := by
  classical
  let k := G.secondSmallestDegree
  let D := S \ C
  let Y := B.filter fun y => k ≤ G.degree y
  have ys : Y ⊆ B := filter_subset _ _
  have ds : D ⊆ S := sdiff_subset
  have has : D.Nonempty := card_pos.mp (by change 0 < (S \ C).card; omega)
  have get (i : V) : ∃ a, i ∈ D → a ∈ A ∧ k ≤ G.degree a ∧ G.Adj a i := by
    by_cases hi : i ∈ D
    · obtain ⟨a,ha,hk,ai⟩ := contacts i hi
      exact ⟨a,fun _ => ⟨ha,hk,ai⟩⟩
    · exact ⟨Classical.arbitrary V,fun h => (hi h).elim⟩
  choose f hf using get
  have label {i j : V} (hi : i ∈ D) (hj : j ∈ S) (edge : G.Adj (f i) j) :
      j ∈ C ∨ j = i := by
    by_cases jc : j ∈ C
    · exact Or.inl jc
    obtain ⟨ha,hh,ai⟩ := hf i hi
    exact Or.inr (card_le_one_iff.mp (single (f i) ha hh)
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hj,edge⟩,jc⟩)
      (mem_sdiff.mpr ⟨mem_filter.mpr ⟨ds hi,ai⟩,(mem_sdiff.mp hi).2⟩))
  have diam {i y : V} (hi : i ∈ D) (hy : y ∈ Y) : G.dist (f i) y ≤ 4 := by
    have cf (x : V) : G.distEven x ≤ 1+k := by simpa only [Nat.add_comm 1] using cap x
    have h := (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc) (u := f i) (v := y)).trans
      (diameter_le_five hc cf)
    by_contra! h'
    have five := five_endpoints hc cap (f i) y (by omega)
    exact five.elim (not_lt_of_ge (hf i hi).2.1) (not_lt_of_ge (mem_filter.mp hy).2)
  let near (i y : V) := G.dist i y = 2
  let rep (i y : V) := Even (G.dist (f i) y)
  have pay (y : V) (hy : y ∈ Y) : (∃ i ∈ D, rep i y) ∨
      2 ≤ (C.filter (fun i => near i y)).card+(D.filter (fun i => near i y)).card := by
    by_cases hit : ∃ i ∈ D, rep i y
    · exact Or.inl hit
    right
    by_contra! small
    let N := S.filter (fun i => near i y)
    have split : (D.filter (fun i => near i y)) ∪ (C.filter (fun i => near i y)) = N := by
      ext j
      simp only [N,D,mem_union,mem_filter,mem_sdiff]
      exact ⟨fun h => h.elim (fun z => ⟨z.1.1,z.2⟩) (fun z => ⟨cs z.1,z.2⟩),
        fun h => by by_cases w : j ∈ C
                    · exact Or.inr ⟨w,h.2⟩
                    · exact Or.inl ⟨⟨h.1,w⟩,h.2⟩⟩
    have dis : Disjoint (D.filter (fun i => near i y)) (C.filter (fun i => near i y)) := by
      apply Finset.disjoint_left.mpr
      intro j jd jc
      exact (mem_sdiff.mp (mem_filter.mp jd).1).2 (mem_filter.mp jc).1
    have size := congrArg Finset.card split
    rw [card_union_of_disjoint dis] at size
    have few : N.card ≤ 1 := by omega
    have np (j : V) (hj : j ∈ S) : ¬ G.Adj y j := by
      intro yj
      have seen {i : V} (hi : i ∈ D) (touch : G.Adj (f i) j) : False := by
        have de := Graph189PortDifference.cross_two hc sides (hf i hi).1 (ys hy) touch yj.symm
        exact hit ⟨i,hi,by simp [rep,de]⟩
      by_cases jc : j ∈ C
      · obtain ⟨i,hi⟩ := has
        exact seen hi (common (f i) (hf i hi).1 (hf i hi).2.1 j jc)
      · have ji : j ∈ D := mem_sdiff.mpr ⟨hj,jc⟩
        exact seen ji (hf j ji).2.2
    have none (j : V) (jc : j ∈ C) : ¬ near j y := by
      intro jn
      have only (a : V) (ha : a ∈ S) (ay : G.dist a y = 2) : a = j :=
        card_le_one_iff.mp few (mem_filter.mpr ⟨ha,ay⟩) (mem_filter.mpr ⟨cs jc,jn⟩)
      obtain ⟨b,hb,bh,_,jb,unique⟩ := Graph189PrivatePredecessor.high_private hc sides cap
        (cs jc) (ys hy) jn np only
      apply absent
      refine ⟨j,jc,b,hb,bh,?_⟩
      ext a
      constructor
      · intro hm
        obtain ⟨as,ba⟩ := mem_filter.mp hm
        exact mem_singleton.mpr (unique a as ba.symm)
      · intro hm
        obtain rfl := mem_singleton.mp hm
        exact mem_filter.mpr ⟨cs jc,jb.symm⟩
    have missed : ∃ i ∈ D, ¬ near i y := by
      by_contra! all
      have sub : D ⊆ N := fun i hi => mem_filter.mpr ⟨ds hi,all i hi⟩
      have h := (card_le_card sub).trans few
      change (S \ C).card ≤ 1 at h
      omega
    obtain ⟨i,hi,ny⟩ := missed
    have odd : ¬ Even (G.dist (f i) y) := fun h => hit ⟨i,hi,h⟩
    obtain ⟨j,hj,aj,jy⟩ := Graph189CoSingleton.odd_to_nonport hc sides (hf i hi).1 (ys hy)
      (fun a ha h => np a ha h.symm) (diam hi hy) odd
    rcases label hi hj aj with jc | rfl
    · exact none j jc jy
    · exact ny jy
  have rcap (i : V) (hi : i ∈ D) : (Y.filter (rep i)).card ≤ k :=
    even_row Y (fun hy => disjoint_left.mp sides.apart (hf i hi).1 (ys hy)) (cap _)
  have ccap (i : V) (hi : i ∈ C) : (Y.filter (near i)).card ≤ k := by
    have sub : Y.filter (near i) ⊆ Y.filter (fun y => Even (G.dist i y)) := by
      intro y hy
      obtain ⟨hy,n⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hy,by change G.dist i y = 2 at n; simp [n]⟩
    exact (card_le_card sub).trans (even_row Y (fun hy => disjoint_left.mp sides.right_cut
      (ys hy) (cs hi)) (cap _))
  have result := Graph189ResidualDoubleCharge.budget C D Y rep near (k := k)
    (fun y hy => by convert! pay y hy using 4 <;> congr)
    (fun i hi => by convert! rcap i hi using 3)
    (fun i hi => by convert! ccap i hi using 3)
  convert! result using 4
  congr
end Graph189ResidualPrivatePort
end
-- Source module Graph189ResidualPrivateExists
section
namespace Graph189ResidualPrivatePort
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S : Finset V}
theorem absent_bound (hc : G.Connected) (sides : Graph189CutSides.CutSides G A B S)
    (C : Finset V) (cs : C ⊆ S) (two : 2 ≤ (S \ C).card)
    (cap : ∀ v, G.distEven v ≤ G.secondSmallestDegree+1)
    (contacts : ∀ i ∈ S \ C, ∃ a ∈ A, G.secondSmallestDegree ≤ G.degree a ∧ G.Adj a i)
    (common : ∀ a ∈ A, G.secondSmallestDegree ≤ G.degree a → ∀ i ∈ C, G.Adj a i)
    (single : ∀ a ∈ A, G.secondSmallestDegree ≤ G.degree a →
      (Graph189PortLabels.support G S a \ C).card ≤ 1)
    (absent : ¬ ∃ i ∈ C, ∃ b ∈ B, G.secondSmallestDegree ≤ G.degree b ∧
      S.filter (G.Adj b) = {i}) :
    let X := A.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
    let Y := B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
    2*Y.card ≤ (2*(S \ C).card+C.card)*G.secondSmallestDegree+X.card+
      (S \ C).card*(C.card+1) := by
  classical
  let Y := B.filter (fun v => G.secondSmallestDegree ≤ G.degree v)
  let Z (i : V) := Y.filter (fun v => G.dist i v = 2)
  have debit := Graph189PrivateQuota.residual_even_windows hc sides C cap contacts single Z
    (fun _ _ _ hy => (mem_filter.mp (mem_filter.mp hy).1).1)
    (fun _ _ _ hy => (mem_filter.mp hy).2)
  have covered := double_cover hc sides C cs two cap contacts common single absent
  change 2*Y.card ≤ _ + ∑ i ∈ S \ C, (Z i).card at covered
  have total := Nat.add_le_add_left debit ((2*(S \ C).card+C.card)*G.secondSmallestDegree)
  exact covered.trans (by simpa only [Nat.add_assoc] using total)
end Graph189ResidualPrivatePort
end
-- Source module Graph189PrivatePortBand
section
namespace Graph189CutSides
open SimpleGraph Finset
namespace CutSides
variable {V : Type*} [Fintype V] [Nontrivial V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S : Finset V}
omit [Nontrivial V] in
theorem common_label_contacts {i : V}
    (common : ∀ y ∈ A, G.secondSmallestDegree ≤ G.degree y → G.Adj y i)
    (pop : G.secondSmallestDegree + 1 ≤ S.card+
      (A.filter (fun y => G.secondSmallestDegree ≤ G.degree y)).card) :
    G.secondSmallestDegree + 1 ≤ S.card+(A ∩ G.neighborFinset i).card := by
  have incl : A.filter (fun y => G.secondSmallestDegree ≤ G.degree y) ⊆
      A ∩ G.neighborFinset i := by
    intro y hy
    obtain ⟨ha,hh⟩ := mem_filter.mp hy
    exact mem_inter.mpr ⟨ha,(G.mem_neighborFinset _ _).mpr (common y ha hh).symm⟩
  exact pop.trans (Nat.add_le_add_left (card_le_card incl) _)
end CutSides
end Graph189CutSides
end
-- Source module Graph189ResidualTerminal
section
namespace Graph189ResidualPrivatePort
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {A B S : Finset V}
theorem missing_label_population (sides : Graph189CutSides.CutSides G A B S)
    {a i : V} (ha : a ∈ A) (hh : G.secondSmallestDegree ≤ G.degree a)
    (hi : i ∈ S) (miss : ¬ G.Adj a i) :
    G.secondSmallestDegree+1 ≤ S.card+(A.filter (fun y => G.secondSmallestDegree ≤ G.degree y)).card := by
  classical
  let X := A.filter (fun y => G.secondSmallestDegree ≤ G.degree y)
  let L := A.filter (fun y => ¬ G.secondSmallestDegree ≤ G.degree y)
  have lows : L.card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    by_contra neq
    exact (degree_pair (G := G) u v neq).elim (mem_filter.mp hu).2 (mem_filter.mp hv).2
  have parts : X.card+L.card=A.card :=
    A.card_filter_add_card_filter_not (fun y => G.secondSmallestDegree ≤ G.degree y)
  have sub : G.neighborFinset a ⊆ A.erase a ∪ S.erase i := by
    intro y hy
    have ay := (G.mem_neighborFinset _ _).mp hy
    rcases sides.cover y with ya | yb | ys
    · exact mem_union_left _ (mem_erase.mpr ⟨ay.ne.symm,ya⟩)
    · exact (sides.no_cross a ha y yb ay).elim
    · exact mem_union_right _ (mem_erase.mpr ⟨fun e => miss (e ▸ ay),ys⟩)
  have degree := (card_le_card sub).trans (card_union_le _ _)
  rw [G.card_neighborFinset_eq_degree] at degree
  have := card_erase_add_one ha
  have := card_erase_add_one hi
  change _ ≤ S.card+X.card
  omega
end Graph189ResidualPrivatePort
end
-- Source module Graph189MissingLabels
section
open SimpleGraph Finset
namespace Graph189MissingLabels
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {X S C : Finset V}
omit [DecidableRel G.Adj] in
theorem two_residual (xs : X.Nonempty) (each : ∀ i ∈ S, ∃ x ∈ X, G.Adj x i)
    (common : ∀ x ∈ X, ∀ i ∈ C, G.Adj x i)
    (notFull : ∀ x ∈ X, ¬∀ i ∈ S, G.Adj x i) : 2 ≤ (S \ C).card := by
  classical
  by_contra! small
  obtain ⟨x,hx⟩ := xs
  have missing := notFull x hx
  push Not at missing
  obtain ⟨i,hi,xi⟩ := missing
  have ic : i ∉ C := fun ci => xi (common x hx i ci)
  obtain ⟨y,hy,yi⟩ := each i hi
  have missing' := notFull y hy
  push Not at missing'
  obtain ⟨j,hj,yj⟩ := missing'
  have jc : j ∉ C := fun cj => yj (common y hy j cj)
  have eq : i = j := card_le_one_iff.mp (by omega : (S \ C).card ≤ 1)
    (mem_sdiff.mpr ⟨hi,ic⟩) (mem_sdiff.mpr ⟨hj,jc⟩)
  exact yj (eq ▸ yi)
theorem at_most_one {x : V} (common : ∀ i ∈ C, G.Adj x i)
    (notFull : ¬∀ i ∈ S, G.Adj x i) (small : (S \ C).card ≤ 2) :
    (Graph189PortLabels.support G S x \ C).card ≤ 1 := by
  classical
  push Not at notFull
  obtain ⟨i,hi,miss⟩ := notFull
  have ic : i ∉ C := fun h => miss (common i h)
  have sub : Graph189PortLabels.support G S x \ C ⊆ (S \ C).erase i := by
    intro j hj
    obtain ⟨js,nc⟩ := mem_sdiff.mp hj
    obtain ⟨sj,ed⟩ := mem_filter.mp js
    exact mem_erase.mpr ⟨fun eq => miss (eq ▸ ed),mem_sdiff.mpr ⟨sj,nc⟩⟩
  have h := card_le_card sub
  rw [card_erase_of_mem (mem_sdiff.mpr ⟨hi,ic⟩)] at h
  omega
end Graph189MissingLabels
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
-- Source module Graph189FourConnectivityJoint
section
open Finset SimpleGraph
namespace Graph189FourCut
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem exclude_extended (hc : G.Connected) (cap : ∀ v, G.distEven v ≤ 1+G.secondSmallestDegree)
    (deletion : ∀ z : V, (G.induce {v : V | v ≠ z}).Connected)
    (four : G.vertexConnectivity=4)
    (region : ExtendedRange G.secondSmallestDegree (Fintype.card V) G.maxDegree) : False := by
  classical
  let k := G.secondSmallestDegree
  let H (P : Finset V) := P.filter (fun v => k ≤ G.degree v)
  let core (P T : Finset V) := T.filter (fun i => ∀ a ∈ P, k ≤ G.degree a → G.Adj a i)
  have floor := extended_floor region
  have bigOrder : 4*k+5 ≤ Fintype.card V := by
    dsimp only [k]; omega
  have hk26 : 26 ≤ k := by
    dsimp only [k]; omega
  have room : G.vertexConnectivity < Fintype.card V-1 := by omega
  have uniform {W F T : Finset V} (cut : Graph189CutSides.CutSides G W F T)
      (eq : T.card = G.vertexConnectivity) (small : (H W).card ≤ (H F).card) :
      2 ≤ (core W T).card :=
    (two_common_extended hc cut deletion eq (eq.trans four) cap small region).2.2
  have allTwo (W F T : Finset V) (cut : Graph189CutSides.CutSides G W F T)
      (eq : T.card = G.vertexConnectivity) (small : (H W).card ≤ (H F).card)
      (y : V) (yw : y ∈ W) (yh : k ≤ G.degree y) : 2 ≤ (T.filter (G.Adj y)).card := by
    have sub : core W T ⊆ T.filter (G.Adj y) := by
      intro i hi
      obtain ⟨it,common⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨it,common y yw yh⟩
    have sz := uniform cut eq small
    have b := card_le_card sub
    omega
  obtain ⟨U,F,S,minimum,sides⟩ := Graph189GraphPopulation.minimum_sides (G:=G) room
  have select : ∃ A B : Finset V, Graph189CutSides.CutSides G A B S ∧ (H A).card ≤ (H B).card := by
    rcases le_total (H U).card (H F).card with h | h
    · exact ⟨U,F,sides,h⟩
    · exact ⟨F,U,sides.swap,h⟩
  obtain ⟨A,B,cut,orient⟩ := select
  let C := core A S
  have cs : C ⊆ S := filter_subset _ _
  have c2 : 2 ≤ C.card := uniform cut minimum orient
  have ns : S.card=4 := minimum.trans four
  have ss : 2 ≤ S.card := by omega
  have small (T : Finset V) (lt : T.card < S.card) :=
    Graph189CutSides.connected_after_smaller_deletion (G:=G) T (lt.trans_eq minimum)
  have common (a : V) (aa : a ∈ A) (ah : k ≤ G.degree a) (j : V) (jc : j ∈ C) :=
    (mem_filter.mp jc).2 a aa ah
  obtain ⟨big,order,_⟩ := two_common_extended hc cut deletion minimum ns cap orient region
  have cap' (v : V) : G.distEven v ≤ k+1 := by simpa [k,Nat.add_comm] using cap v
  have contact {j : V} (js : j∈S) : ∃ a∈A, k ≤ G.degree a ∧ G.Adj a j :=
    Graph189HighLabel.all_labels_in_order_range hc cut deletion small cap'
      (big.trans_le (card_le_card (filter_subset _ _))) order js
  obtain ⟨i,ic⟩ := card_pos.mp (show 0 < C.card by omega)
  by_cases full : ∃ a ∈ A, k ≤ G.degree a ∧ ∀ j ∈ S, G.Adj a j
  · obtain ⟨a,aa,ah,whole⟩ := full
    obtain ⟨j,_,b,hb,bh,support,many⟩ := Graph189FullLabelExit.full_exit hc cut cap' ss big aa ah whole
      (cs ic) (fun v va vh => common v va vh i ic)
    exact private_recut hc cut minimum cap (by omega) hb bh support many allTwo
  push Not at full
  have each (j : V) (js : j∈S) : ∃ x∈H A, G.Adj x j := by
    obtain ⟨x,xa,xh,edge⟩ := contact js
    exact ⟨x,mem_filter.mpr ⟨xa,xh⟩,edge⟩
  obtain ⟨a,ax,_⟩ := each i (cs ic)
  have notFull (x : V) (hx : x ∈ H A) : ¬∀ j ∈ S, G.Adj x j := by
    obtain ⟨j,js,lack⟩ := full x (mem_filter.mp hx).1 (mem_filter.mp hx).2
    exact fun all => lack (all j js)
  have two := Graph189MissingLabels.two_residual (show (H A).Nonempty from ⟨a,ax⟩) each
    (fun x hx => common x (mem_filter.mp hx).1 (mem_filter.mp hx).2) notFull
  have part := card_sdiff_add_card_eq_card cs
  have dd : (S \ C).card=2 := by omega
  have cc : C.card=2 := by omega
  have singles (x : V) (xa : x∈A) (xh : k ≤ G.degree x) :
      (Graph189PortLabels.support G S x \ C).card≤1 :=
    Graph189MissingLabels.at_most_one (common x xa xh) (notFull x (mem_filter.mpr ⟨xa,xh⟩)) (by omega)
  have privatePort : ∃ j∈C, ∃ v∈B, k ≤ G.degree v ∧ S.filter (G.Adj v)={j} := by
    by_contra absent
    have bound := Graph189ResidualPrivatePort.absent_bound hc cut C cs two cap'
      (fun j hj => contact (mem_sdiff.mp hj).1) common singles absent
    change 2*(H B).card ≤ (2*(S \ C).card+C.card)*k+(H A).card+(S \ C).card*(C.card+1) at bound
    obtain ⟨v,vb,vi⟩ := (cut.contacts_of_minimum small (cs ic)).2
    have xb := Graph189PortDifference.common_label_capacity hc cut (X:=H A) (filter_subset _ _)
      (fun a ha => common a (mem_filter.mp ha).1 (mem_filter.mp ha).2 i ic) vb vi cap'
    have hk : 6 ≤ k := by dsimp only [k]; omega
    change S.card*k<(H B).card at big
    rw [ns] at big
    rw [dd,cc] at bound
    omega
  obtain ⟨j,jc,v,vb,vh,support⟩ := privatePort
  obtain ⟨t,ts,missing⟩ := full a (mem_filter.mp ax).1 (mem_filter.mp ax).2
  have cnt := Graph189ResidualPrivatePort.missing_label_population cut
    (mem_filter.mp ax).1 (mem_filter.mp ax).2 ts missing
  have many := Graph189CutSides.CutSides.common_label_contacts
    (fun x xa xh => common x xa xh j jc) cnt
  exact private_recut hc cut minimum cap (by omega) vb vh support many allTwo
end Graph189FourCut
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
end
-- Source module Graph189SecondLayerBudget
section
namespace Graph189SecondLayerBudget
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
private theorem layer_two_card (v : V) (T : Finset V) {k : ℕ}
    (two : ∀ t ∈ T, G.dist v t = 2) (cap : G.distEven v ≤ k+1) : T.card ≤ k := by
  classical
  let E := univ.filter (fun u => Even (G.dist v u))
  have self : v ∈ E := by simp [E]
  have sub : T ⊆ E.erase v := by
    intro t ht
    have h := two t ht
    have ne : t ≠ v := by rintro rfl; simp at h
    exact mem_erase.mpr ⟨ne, mem_filter.mpr ⟨mem_univ _, by rw [h]; decide⟩⟩
  change E.card ≤ k+1 at cap
  have := card_le_card sub
  rw [card_erase_of_mem self] at this
  omega
theorem column_limit (hc : G.Connected) (x b : V) (C : Finset V) {k : ℕ}
    (large : k ≤ G.degree x) (hb : G.dist x b=2) {i : V}
    (xi : G.Adj x i) (ib : G.Adj i b) (layer : ∀y∈C,G.dist x y=3)
    (cap : ∀a,G.distEven a ≤ k+1) :
    (C.filter (fun y => G.Adj b y)).card≤2*k-(G.degree x-k)-1 := by
  classical
  let A := G.neighborFinset x
  let P := A.filter (G.Adj b)
  let Q := A.filter (fun a => G.dist b a=2)
  by_cases active : (C.filter (fun y => G.Adj b y)).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp active]
    simp
  obtain ⟨y,hy⟩ := active
  obtain ⟨hy,by'⟩ := mem_filter.mp hy
  have boundP := layer_two_card y P (by
    intro a ha
    obtain ⟨aa,ba⟩ := mem_filter.mp ha
    have d := layer y hy
    have low := hc.dist_triangle (u:=x) (v:=a) (w:=y)
    have up := hc.dist_triangle (u:=a) (v:=b) (w:=y)
    rw [dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp aa)] at low
    rw [dist_eq_one_iff_adj.mpr ba.symm,dist_eq_one_iff_adj.mpr by'] at up
    rw [dist_comm]; omega) (cap y)
  have root : x∉Q := by
    intro h
    exact G.irrefl ((G.mem_neighborFinset _ _).mp (mem_filter.mp h).1)
  have boundQ := layer_two_card b (insert x Q) (by
    intro a ha
    rcases mem_insert.mp ha with rfl|h
    · rwa [dist_comm]
    exact (mem_filter.mp h).2) (cap b)
  rw [card_insert_of_notMem root] at boundQ
  have inc : A.filter (fun a => G.dist a b≤2)⊆P∪Q := by
    intro a ha
    obtain ⟨aa,le⟩ := mem_filter.mp ha
    have one := dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp aa)
    have neq : G.dist a b≠0 := by
      intro zero
      have eq := hc.dist_eq_zero_iff.mp zero
      rw [eq] at one
      omega
    by_cases near : G.dist a b=1
    · exact mem_union_left _ (mem_filter.mpr ⟨aa,(dist_eq_one_iff_adj.mp near).symm⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨aa,by rw [dist_comm]; omega⟩)
  have h := (card_le_card inc).trans (card_union_le P Q)
  have count := Graph189ColumnCancel.column hc x b i C large xi ib layer (cap i)
  change _+(G.degree x-k)≤(A.filter (fun a => G.dist a b≤2)).card at count
  omega
theorem bounds (hc : G.Connected) (x : V) (B C : Finset V) {k w : ℕ}
    (large : k ≤ G.degree x) (hB : ∀ b ∈ B, G.dist x b = 2)
    (pred : ∀ b ∈ B, ∃ i, G.Adj x i ∧ G.Adj i b)
    (hC : ∀ y ∈ C, G.dist x y = 3) (cap : ∀ a, G.distEven a ≤ k+1)
    (width : ∀ y ∈ C, w ≤ ((G.neighborFinset x).filter (fun a => G.dist a y = 2)).card +
      (B.filter (fun b => G.Adj b y)).card) : (w-k)*C.card ≤ k*k ∧
      (w-k)*C.card ≤ k*(2*k-(G.degree x-k)-1) := by
  classical
  let A := G.neighborFinset x
  have hb := layer_two_card x B hB (cap x)
  have row (y : V) (hy : y ∈ C) : w-k ≤ (B.filter (fun b => G.Adj b y)).card := by
    have h := layer_two_card y (A.filter (fun a => G.dist a y = 2)) (by
      intro a ha
      rw [dist_comm]
      exact (mem_filter.mp ha).2) (cap y)
    have := width y hy
    change w ≤ (A.filter _).card + _ at this
    omega
  have col (b : V) (bb : b ∈ B) : (C.filter (fun y => G.Adj b y)).card ≤ k := by
    obtain ⟨i,hxi,hib⟩ := pred b bb
    have h := Graph189ColumnCancel.column hc x b i C large hxi hib hC (cap i)
    have size := card_le_card (filter_subset (fun a => G.dist a b ≤ 2) (G.neighborFinset x))
    rw [G.card_neighborFinset_eq_degree] at size
    omega
  have rows := sum_le_sum row
  have cols := sum_le_sum col
  have transpose : (∑ y ∈ C, (B.filter (fun b => G.Adj b y)).card) =
      ∑ b ∈ B, (C.filter (fun y => G.Adj b y)).card := by
    simp only [card_eq_sum_ones, sum_filter]
    exact sum_comm
  rw [transpose] at rows
  simp only [sum_const, smul_eq_mul] at rows cols
  rw [Nat.mul_comm (w-k)]
  refine ⟨(rows.trans cols).trans (Nat.mul_le_mul_right k hb),?_⟩
  have more (b : V) (bb : b∈B) : (C.filter (fun y => G.Adj b y)).card≤2*k-(G.degree x-k)-1 := by
    obtain ⟨i,xi,ib⟩ := pred b bb
    exact column_limit hc x b C large (hB b bb) xi ib hC cap
  have cols' := sum_le_sum more
  simp only [sum_const,smul_eq_mul] at cols'
  exact (rows.trans cols').trans (Nat.mul_le_mul_right _ hb)
end Graph189SecondLayerBudget
end
-- Source module Graph189MatchingGroups
section
open Finset
namespace Graph189MatchingGroups
theorem exists_maximal_pairs {B A : Type*} [DecidableEq B] [DecidableEq A]
    (left : Finset B) (right : Finset A) (linked : B → A → Prop) :
    ∃ M : Finset (B × A),
      (∀ p ∈ M, p.1 ∈ left ∧ p.2 ∈ right ∧ linked p.1 p.2) ∧
      Set.InjOn Prod.fst (M : Set (B × A)) ∧
      Set.InjOn Prod.snd (M : Set (B × A)) ∧
      ∀ b ∈ left, ∀ a ∈ right, linked b a →
        (∃ p ∈ M, p.1 = b) ∨ (∃ p ∈ M, p.2 = a) := by
  classical
  let edges := (left ×ˢ right).filter (fun p => linked p.1 p.2)
  let candidates := edges.powerset.filter (fun (M : Finset (B × A)) =>
    Set.InjOn Prod.fst (M : Set (B × A)) ∧ Set.InjOn Prod.snd (M : Set (B × A)))
  have hzero : (∅ : Finset (B × A)) ∈ candidates := by simp [candidates, Set.InjOn]
  obtain ⟨M,hM,hmax⟩ := exists_max_image candidates Finset.card ⟨∅,hzero⟩
  obtain ⟨hsub, hinjB, hinjA⟩ := mem_filter.mp hM
  have he : M ⊆ edges := mem_powerset.mp hsub
  refine ⟨M, ?_, hinjB, hinjA, ?_⟩
  · intro p hp
    obtain ⟨hprod, hlink⟩ := mem_filter.mp (he hp)
    exact ⟨(mem_product.mp hprod).1, (mem_product.mp hprod).2, hlink⟩
  · intro b hb a ha hlink
    by_cases hmissB : ∃ p ∈ M, p.1 = b
    · exact Or.inl hmissB
    by_cases hmissA : ∃ p ∈ M, p.2 = a
    · exact Or.inr hmissA
    exfalso
    let p : B × A := (b,a)
    have hp : p ∈ edges := mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,hlink⟩
    have hnot : p ∉ M := fun hm => hmissB ⟨p,hm,rfl⟩
    have hIns : insert p M ∈ candidates := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hp he), ?_, ?_⟩
      · intro q hq r hr heq
        change q ∈ insert p M at hq
        change r ∈ insert p M at hr
        rcases mem_insert.mp hq with rfl | hq <;> rcases mem_insert.mp hr with rfl | hr
        · rfl
        · exact (hmissB ⟨r,hr,heq.symm⟩).elim
        · exact (hmissB ⟨q,hq,heq⟩).elim
        · exact hinjB hq hr heq
      · intro q hq r hr heq
        change q ∈ insert p M at hq
        change r ∈ insert p M at hr
        rcases mem_insert.mp hq with rfl | hq <;> rcases mem_insert.mp hr with rfl | hr
        · rfl
        · exact (hmissA ⟨r,hr,heq.symm⟩).elim
        · exact (hmissA ⟨q,hq,heq⟩).elim
        · exact hinjA hq hr heq
    have h := hmax (insert p M) hIns
    rw [card_insert_of_notMem hnot] at h
    omega
theorem exists_matching_groups {B A T : Type*}
    [DecidableEq B] [DecidableEq A] [DecidableEq T] [Nonempty (B × A)] [Nonempty T]
    (left : Finset B) (targets : Finset T) (column : T → A) (linked : B → A → Prop)
    (accessible : ∀ x ∈ targets, ∃ b ∈ left, linked b (column x)) :
    ∃ (M : Finset (B × A)) (group : T → B × A) (rep : B × A → T),
      (∀ p ∈ M, p.1 ∈ left ∧ p.2 ∈ targets.image column ∧ linked p.1 p.2) ∧
      Set.InjOn Prod.fst (M : Set (B × A)) ∧
      Set.InjOn Prod.snd (M : Set (B × A)) ∧
      (∀ x ∈ targets, group x ∈ M ∧ linked (group x).1 (column x)) ∧
      ∀ p ∈ M, rep p ∈ targets ∧ column (rep p) = p.2 ∧ group (rep p) = p := by
  classical
  obtain ⟨M, hM, hfst, hsnd, hmax⟩ := exists_maximal_pairs left (targets.image column) linked
  have eligible (x : T) (hx : x ∈ targets) : ∃ p ∈ M,
      linked p.1 (column x) ∧ (∀ q ∈ M, q.2 = column x → p = q) := by
    by_cases hcol : ∃ q ∈ M, q.2 = column x
    · obtain ⟨q,hq,heq⟩ := hcol
      refine ⟨q,hq,heq ▸ (hM q hq).2.2,?_⟩
      intro p hp hep
      exact hsnd hq hp (heq.trans hep.symm)
    · obtain ⟨b,hb,hlink⟩ := accessible x hx
      rcases hmax b hb (column x) (mem_image_of_mem column hx) hlink with h | h
      · obtain ⟨p,hp,heq⟩ := h
        exact ⟨p,hp,heq.symm ▸ hlink,fun q hq hqeq => (hcol ⟨q,hq,hqeq⟩).elim⟩
      · exact (hcol h).elim
  let group (x : T) : B × A := if hx : x ∈ targets then (eligible x hx).choose else Classical.arbitrary _
  have hg (x : T) (hx : x ∈ targets) : group x ∈ M ∧ linked (group x).1 (column x) ∧
      ∀ q ∈ M, q.2 = column x → group x = q := by simpa only [group,dif_pos hx] using (eligible x hx).choose_spec
  have hre (p : B × A) (hp : p ∈ M) : ∃ x ∈ targets, column x = p.2 :=
    mem_image.mp (hM p hp).2.1
  let rep (p : B × A) : T := if hp : p ∈ M then (hre p hp).choose else Classical.arbitrary _
  refine ⟨M,group,rep,hM,hfst,hsnd,fun x hx => ⟨(hg x hx).1,(hg x hx).2.1⟩,?_⟩
  intro p hp
  have ht : rep p ∈ targets ∧ column (rep p) = p.2 := by
    simpa only [rep,dif_pos hp] using (hre p hp).choose_spec
  exact ⟨ht.1,ht.2,(hg (rep p) ht.1).2.2 p hp ht.2.symm⟩
end Graph189MatchingGroups
end
-- Source module Graph189MatchedCharging
section
open Finset
open scoped BigOperators
namespace Graph189MatchedCharging
theorem card_targets_le {I V : Type*} [DecidableEq I] [DecidableEq V]
    (M : Finset I) (targets : Finset V) (group : V → I)
    (quota fixed : I → Finset V) (witness : I → I → V) (credit : I → ℕ) {k : ℕ}
    (cover : ∀ x ∈ targets, group x ∈ M)
    (cap : ∀ p ∈ M, (quota p).card ≤ k + 1)
    (fixed_card : ∀ p ∈ M, (fixed p).card + credit p = 3)
    (hfixed : ∀ p ∈ M, fixed p ⊆ quota p)
    (hrow : ∀ p ∈ M, ∀ x ∈ targets, group x = p → x ∈ quota p ∧ x ∉ fixed p)
    (hwit : ∀ p ∈ M, ∀ q ∈ M, q ≠ p →
      witness p q ∈ quota p ∧ witness p q ∉ fixed p ∧
      (witness p q ∈ targets → group (witness p q) ≠ p))
    (hinj : ∀ p ∈ M, Set.InjOn (witness p) (↑(M.erase p) : Set I)) :
    targets.card + M.card * (M.card + 1) ≤ M.card * k + ∑ p ∈ M, credit p := by
  classical
  let row := fun p => targets.filter (fun x => group x = p)
  let extras := fun p => (M.erase p).image (witness p)
  have row_bound (p : I) (hp : p ∈ M) : (row p).card + (M.card+1) ≤ k + credit p := by
    have d0 : Disjoint (row p) (fixed p) := by
      rw [Finset.disjoint_left]
      intro x hx hf
      obtain ⟨ht,hg⟩ := mem_filter.mp hx
      exact (hrow p hp x ht hg).2 hf
    have d1 : Disjoint (row p ∪ fixed p) (extras p) := by
      rw [Finset.disjoint_left]
      intro x hx he
      obtain ⟨q,hq,rfl⟩ := mem_image.mp he
      obtain ⟨hne,hqm⟩ := mem_erase.mp hq
      have hqval := hwit p hp q hqm hne
      rcases mem_union.mp hx with hr | hf
      · obtain ⟨ht,hg⟩ := mem_filter.mp hr
        exact hqval.2.2 ht hg
      · exact hqval.2.1 hf
    have sub : (row p ∪ fixed p) ∪ extras p ⊆ quota p := by
      intro x hx
      rcases mem_union.mp hx with hf | he
      · rcases mem_union.mp hf with hr | hf
        · obtain ⟨ht,hg⟩ := mem_filter.mp hr
          exact (hrow p hp x ht hg).1
        · exact hfixed p hp hf
      · obtain ⟨q,hq,rfl⟩ := mem_image.mp he
        obtain ⟨hne,hqm⟩ := mem_erase.mp hq
        exact (hwit p hp q hqm hne).1
    have h := (card_le_card sub).trans (cap p hp)
    rw [card_union_of_disjoint d1,card_union_of_disjoint d0] at h
    have he : (extras p).card + 1 = M.card := by
      change ((M.erase p).image (witness p)).card + 1 = M.card
      rw [card_image_of_injOn (hinj p hp),card_erase_add_one hp]
    have hf := fixed_card p hp
    omega
  have hsum := Finset.sum_le_sum (s:=M) fun p hp => row_bound p hp
  have hfib : ∑ p ∈ M, (row p).card = targets.card := by
    have hf := Finset.sum_card_fiberwise_eq_card_filter targets M group
    have hfilter : targets.filter (fun x => group x ∈ M) = targets := filter_eq_self.mpr cover
    simpa only [hfilter] using hf
  calc
    targets.card + M.card * (M.card + 1) = ∑ p ∈ M, ((row p).card + (M.card + 1)) := by
      rw [Finset.sum_add_distrib,hfib,Finset.sum_const,Nat.nsmul_eq_mul]
    _ ≤ ∑ p ∈ M, (k + credit p) := hsum
    _ = M.card * k + ∑ p ∈ M, credit p := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul]
theorem union_add_credits_le {V : Type*} [DecidableEq V]
    (E0 E1 E2 Q D1 D2 : Finset V)
    (hq : Q ⊆ E1 ∩ E2) (h1 : D1 ⊆ E0 ∩ E1) (h2 : D2 ⊆ E0 ∩ E2)
    (hd : Disjoint Q (D1 ∩ D2)) :
    ((E1 ∪ E2) ∪ E0).card + Q.card + D1.card + D2.card ≤ E0.card + E1.card + E2.card := by
  classical
  have hBoth : Q ∪ (D1 ∩ D2) ⊆ E1 ∩ E2 := by
    intro v hv
    rcases mem_union.mp hv with hqv | hDv
    · exact hq hqv
    · obtain ⟨hDv1,hDv2⟩ := mem_inter.mp hDv
      exact mem_inter.mpr ⟨(mem_inter.mp (h1 hDv1)).2,(mem_inter.mp (h2 hDv2)).2⟩
  have hEither : D1 ∪ D2 ⊆ (E1 ∪ E2) ∩ E0 := by
    intro v hv
    rcases mem_union.mp hv with hd1 | hd2
    · obtain ⟨hh0,hh1⟩ := mem_inter.mp (h1 hd1)
      exact mem_inter.mpr ⟨mem_union_left _ hh1,hh0⟩
    · obtain ⟨hh0,hh2⟩ := mem_inter.mp (h2 hd2)
      exact mem_inter.mpr ⟨mem_union_right _ hh2,hh0⟩
  have hB := Finset.card_le_card hBoth
  rw [card_union_of_disjoint hd] at hB
  have hE := Finset.card_le_card hEither
  have h01 := card_union_add_card_inter E1 E2
  have h02 := card_union_add_card_inter (E1 ∪ E2) E0
  have hD := card_union_add_card_inter D1 D2
  omega
end Graph189MatchedCharging
end
-- Source module Graph189MatchedRows
section
open Finset SimpleGraph
open scoped BigOperators
namespace Graph189MatchedRows
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
noncomputable def evenSet (v : V) : Finset V := Finset.univ.filter (fun w => Even (G.dist v w))
def credit (y z : V) (p : V × V) : ℕ :=
  (if G.Adj p.1 y then 1 else 0) + (if G.Adj p.1 z then 1 else 0)
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem nonadj_of_layers {x u v : V} (hu : G.dist x u = 1) (hv : G.dist x v = 3) :
    ¬G.Adj u v := by
  intro h
  have hh := h.diff_dist_adj (u:=x)
  omega
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem evenSet_of_two_edges (hc : G.Connected) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : ¬G.Adj a c) : c ∈ evenSet G a := by
  have h := hc.dist_triangle (u:=a) (v:=b) (w:=c)
  rw [dist_eq_one_iff_adj.mpr hab,dist_eq_one_iff_adj.mpr hbc] at h
  have hne : G.dist a c ≠ 1 := fun hh => hac (dist_eq_one_iff_adj.mp hh)
  exact Finset.mem_filter.mpr ⟨mem_univ _,by rw [Nat.even_iff]; omega⟩
theorem matched_rows_le (hc : G.Connected) {x y z : V} (hxy : G.Adj x y)
    (hxz : G.Adj x z) (hyz : y ≠ z) {k : ℕ} (cap : ∀ v, G.distEven v ≤ k+1)
    (targets : Finset V) (column : V → V) (M : Finset (V × V))
    (group : V → V × V) (rep : V × V → V)
    (htarget : ∀ v ∈ targets, G.dist x v = 3 ∧ G.Adj (column v) v)
    (hM : ∀ p ∈ M, G.dist x p.1 = 1 ∧ G.dist x p.2 = 2 ∧ G.Adj p.1 p.2 ∧
      ¬G.Adj y p.2 ∧ ¬G.Adj z p.2)
    (hfst : Set.InjOn Prod.fst (M : Set (V × V)))
    (hsnd : Set.InjOn Prod.snd (M : Set (V × V)))
    (hgroup : ∀ v ∈ targets, group v ∈ M ∧ G.Adj (group v).1 (column v))
    (hrep : ∀ p ∈ M, rep p ∈ targets ∧ column (rep p) = p.2 ∧ group (rep p) = p) :
    targets.card + M.card * (M.card + 1) ≤ M.card * k + ∑ p ∈ M, credit G y z p := by
  classical
  let fixed (p : V × V) := insert p.1 (({y,z} : Finset V).filter fun v => ¬G.Adj p.1 v)
  let witness (p q : V × V) := if G.Adj p.1 q.2 then rep q
    else if G.Adj p.1 q.1 then q.2 else q.1
  have ep (p : V × V) (hp : p ∈ M) : p.1 ≠ y ∧ p.1 ≠ z := by
    have hh := hM p hp
    exact ⟨fun he => hh.2.2.2.1 (he ▸ hh.2.2.1),fun he => hh.2.2.2.2 (he ▸ hh.2.2.1)⟩
  have dy : G.dist x y = 1 := dist_eq_one_iff_adj.mpr hxy
  have dz : G.dist x z = 1 := dist_eq_one_iff_adj.mpr hxz
  have fixed_layer (p : V × V) (hp : p ∈ M) (a : V) (ha : a ∈ fixed p) : G.dist x a = 1 := by
    rcases mem_insert.mp ha with h | h
    · rw [h]; exact (hM p hp).1
    · have hv := (mem_filter.mp h).1
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl
      · exact dy
      · exact dz
  have rep_layer (p : V × V) (hp : p ∈ M) : G.dist x (rep p) = 3 :=
    (htarget _ (hrep p hp).1).1
  refine Graph189MatchedCharging.card_targets_le M targets group
    (fun p => evenSet G p.1) fixed witness (credit G y z)
    (fun v hv => (hgroup v hv).1) (fun p _ => cap p.1) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hey,hez⟩ := ep p hp
    have h₁ : p.1 ∉ ({y,z} : Finset V) := by simp [hey,hez]
    change (insert p.1 (({y,z} : Finset V).filter fun v => ¬G.Adj p.1 v)).card + _ = 3
    rw [card_insert_of_notMem (fun h => h₁ ((mem_filter.mp h).1))]
    by_cases hy : G.Adj p.1 y <;> by_cases hz : G.Adj p.1 z <;>
      simp [Finset.filter_insert,Finset.filter_singleton, credit, *]
  · intro p hp a ha
    rcases mem_insert.mp ha with rfl | hh
    · simp [evenSet]
    · obtain ⟨hset,hnadj⟩ := mem_filter.mp hh
      simp only [mem_insert,mem_singleton] at hset
      have hpx : G.Adj p.1 x := (dist_eq_one_iff_adj.mp (hM p hp).1).symm
      rcases hset with rfl | rfl
      · exact evenSet_of_two_edges G hc hpx hxy hnadj
      · exact evenSet_of_two_edges G hc hpx hxz hnadj
  · intro p hp v hv hgp
    obtain ⟨hvd,hav⟩ := htarget v hv
    have hpa := (hgroup v hv).2
    rw [hgp] at hpa
    exact ⟨evenSet_of_two_edges G hc hpa hav (nonadj_of_layers G (hM p hp).1 hvd),
      fun hf => by have hh := fixed_layer p hp v hf; omega⟩
  · intro p hp q hq hne
    by_cases hpa : G.Adj p.1 q.2
    · have hav : G.Adj q.2 (rep q) := by
        simpa [(hrep q hq).2.1] using (htarget _ (hrep q hq).1).2
      simp only [witness,if_pos hpa]
      exact ⟨evenSet_of_two_edges G hc hpa hav (nonadj_of_layers G (hM p hp).1 (rep_layer q hq)),
        fun hf => by have hh := fixed_layer p hp _ hf; have hd := rep_layer q hq; omega,
        fun _ => by simpa [(hrep q hq).2.2] using hne⟩
    by_cases hpb : G.Adj p.1 q.1
    · simp only [witness,if_neg hpa,if_pos hpb]
      exact ⟨evenSet_of_two_edges G hc hpb (hM q hq).2.2.1 hpa,
        fun hf => by have hh := fixed_layer p hp _ hf; have hd := (hM q hq).2.1; omega,
        fun ht => by have hd₁ := (hM q hq).2.1; have hd₂ := (htarget _ ht).1; omega⟩
    · simp only [witness,if_neg hpa,if_neg hpb]
      have hpx : G.Adj p.1 x := (dist_eq_one_iff_adj.mp (hM p hp).1).symm
      have hxq : G.Adj x q.1 := dist_eq_one_iff_adj.mp (hM q hq).1
      refine ⟨evenSet_of_two_edges G hc hpx hxq hpb,?_,?_⟩
      · intro hf
        rcases mem_insert.mp hf with he | he
        · exact hne (hfst hq hp he)
        · have hset := (mem_filter.mp he).1
          simp [(ep q hq).1,(ep q hq).2] at hset
      · intro ht
        have hd₁ := (hM q hq).1
        have hd₂ := (htarget _ ht).1
        omega
  · intro p _ q hq r hr heq
    change q ∈ M.erase p at hq
    change r ∈ M.erase p at hr
    have hqm := (mem_erase.mp hq).2
    have hrm := (mem_erase.mp hr).2
    have auxiliary (q : V × V) (hq : q ∈ M) :
        (witness p q = rep q ∧ G.dist x (witness p q) = 3) ∨
        (witness p q = q.2 ∧ G.dist x (witness p q) = 2) ∨
        (witness p q = q.1 ∧ G.dist x (witness p q) = 1) := by
      by_cases hpa : G.Adj p.1 q.2
      · exact Or.inl (by simp [witness,hpa,rep_layer q hq])
      by_cases hpb : G.Adj p.1 q.1
      · exact Or.inr (Or.inl (by simp [witness,hpa,hpb,(hM q hq).2.1]))
      · exact Or.inr (Or.inr (by simp [witness,hpa,hpb,(hM q hq).1]))
    rcases auxiliary q hqm with ⟨hqv,hqd⟩ | ⟨hqv,hqd⟩ | ⟨hqv,hqd⟩ <;>
      rcases auxiliary r hrm with ⟨hrv,hrd⟩ | ⟨hrv,hrd⟩ | ⟨hrv,hrd⟩ <;>
      try (rw [heq,hrd] at hqd; omega)
    all_goals have heq' := hqv.symm.trans (heq.trans hrv)
    · exact (hrep q hqm).2.2.symm.trans ((congrArg group heq').trans (hrep r hrm).2.2)
    · exact hsnd hqm hrm heq'
    · exact hfst hqm hrm heq'
end Graph189MatchedRows
end
-- Source module Graph189MatchedWedge
section
open Finset SimpleGraph
open scoped BigOperators
namespace Graph189MatchedWedge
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
theorem wedge_order_matched (hc : G.Connected) {x y z : V} (hxy : G.Adj x y)
    (hxz : G.Adj x z) (hyz : y ≠ z) {k : ℕ} (cap : ∀ v, G.distEven v ≤ k+1)
    (far : ∀ a b : V,
      (5 ≤ G.dist x a ∧ 5 ≤ G.dist y a ∧ 5 ≤ G.dist z a) →
      (5 ≤ G.dist x b ∧ 5 ≤ G.dist y b ∧ 5 ≤ G.dist z b) → a = b) :
    ∃ t ε : ℕ, ε ≤ 1 ∧
      t + ε + (G.neighborFinset x ∪ (G.neighborFinset y ∪ G.neighborFinset z)).card ≤
        G.degree x + G.distEven x ∧
      Fintype.card V + (G.neighborFinset x ∪ (G.neighborFinset y ∪ G.neighborFinset z)).card +
        t*(t+1) ≤ 3*k+2 + G.degree y + G.degree z + t*k + ε := by
  classical
  let _ : Nonempty V := ⟨x⟩
  let E := Graph189MatchedRows.evenSet G
  let X := G.neighborFinset x
  let Y := G.neighborFinset y
  let Z := G.neighborFinset z
  let S := Y ∪ Z
  let U := X ∪ S
  let Q := X \ S
  let C := Y ∩ Z
  let I := C ∩ X
  let A := E x \ S
  let T := univ.filter (fun w => 3 ≤ G.dist x w ∧ G.dist y w = G.dist x w ∧
    G.dist z w = G.dist x w ∧ ¬Even (G.dist x w))
  let targets := T.filter (fun w => G.dist x w = 3)
  let rem := T \ targets
  have ecap (v : V) : (E v).card ≤ k+1 := cap v
  have memN (v w : V) : w ∈ G.neighborFinset v ↔ G.Adj v w := G.mem_neighborFinset v w
  have near_even (a v w : V) (ha : G.Adj a v) (hw : G.Adj v w) (hn : ¬G.Adj a w) : w ∈ E a :=
    Graph189MatchedRows.evenSet_of_two_edges G hc ha hw hn
  have scset : S \ X ⊆ E x := by
    intro v hv
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hv
    have hna : ¬G.Adj x v := fun hh => hn ((memN _ _).mpr hh)
    rcases mem_union.mp hs with hy|hz
    · exact near_even x y v hxy ((memN _ _).mp hy) hna
    · exact near_even x z v hxz ((memN _ _).mp hz) hna
  have ac : A.card + U.card ≤ G.distEven x + G.degree x := by
    have dj : Disjoint A (S \ X) := by
      rw [Finset.disjoint_left]
      exact fun _ ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
    have sub : A ∪ (S \ X) ⊆ E x := by
      intro v hv
      exact (mem_union.mp hv).elim (fun ha => (mem_sdiff.mp ha).1) (fun hb => scset hb)
    have h := card_le_card sub
    rw [card_union_of_disjoint dj] at h
    have hc1 := Finset.card_sdiff_add_card_inter S X
    have hc2 := Finset.card_union_add_card_inter X S
    rw [Finset.inter_comm S X] at hc1
    have hd : X.card = G.degree x := G.card_neighborFinset_eq_degree x
    change _ ≤ G.distEven x at h
    change _ + (X ∪ S).card ≤ _
    omega
  have qc : Q.card + G.degree y + G.degree z = U.card + C.card := by
    have h1 := Finset.card_sdiff_add_card_inter X S
    have h2 := Finset.card_union_add_card_inter X S
    have h3 := Finset.card_union_add_card_inter Y Z
    have hy : Y.card = G.degree y := G.card_neighborFinset_eq_degree y
    have hz : Z.card = G.degree z := G.card_neighborFinset_eq_degree z
    change S.card+C.card=Y.card+Z.card at h3
    change (X \ S).card+_+_=(X ∪ S).card+C.card
    omega
  have ics : I.card + 1 ≤ C.card := by
    have notI : x ∉ I := fun h => (G.loopless.irrefl x) ((memN _ _).mp (mem_inter.mp h).2)
    have sub : insert x I ⊆ C := by
      intro b hb
      rcases mem_insert.mp hb with rfl|hh
      · exact mem_inter.mpr ⟨(memN _ _).mpr hxy.symm,(memN _ _).mpr hxz.symm⟩
      · exact (mem_inter.mp hh).1
    have hh := card_le_card sub
    rwa [card_insert_of_notMem notI] at hh
  have qs : Q ⊆ E y ∩ E z := by
    intro w hw
    obtain ⟨hh,hn⟩ := mem_sdiff.mp hw
    exact mem_inter.mpr ⟨near_even y x w hxy.symm ((memN _ _).mp hh)
      (fun h => hn (mem_union_left _ ((memN _ _).mpr h))),
      near_even z x w hxz.symm ((memN _ _).mp hh)
      (fun h => hn (mem_union_right _ ((memN _ _).mpr h)))⟩
  have all : univ ⊆ (((E y ∪ E z) ∪ E x) ∪ I) ∪ T := by
    intro v _
    by_cases ey : Even (G.dist y v)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ ((show v ∈ E y from mem_filter.mpr ⟨mem_univ _,ey⟩)))))
    by_cases ez : Even (G.dist z v)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ ((show v ∈ E z from mem_filter.mpr ⟨mem_univ _,ez⟩)))))
    by_cases ex : Even (G.dist x v)
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ ((show v ∈ E x from mem_filter.mpr ⟨mem_univ _,ex⟩))))
    have y1 := hc.dist_triangle (u:=x) (v:=y) (w:=v)
    have y2 := hc.dist_triangle (u:=y) (v:=x) (w:=v)
    have z1 := hc.dist_triangle (u:=x) (v:=z) (w:=v)
    have z2 := hc.dist_triangle (u:=z) (v:=x) (w:=v)
    rw [dist_eq_one_iff_adj.mpr hxy] at y1
    rw [dist_eq_one_iff_adj.mpr hxy.symm] at y2
    rw [dist_eq_one_iff_adj.mpr hxz] at z1
    rw [dist_eq_one_iff_adj.mpr hxz.symm] at z2
    have ox := ex
    rw [Nat.even_iff] at ox ey ez
    by_cases hl : 3 ≤ G.dist x v
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hl,by omega,by omega,ex⟩)
    · have nx (a : V) (h : G.dist a v = 1) := (memN a v).mpr (dist_eq_one_iff_adj.mp h)
      exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨mem_inter.mpr ⟨nx y (by omega),nx z (by omega)⟩,nx x (by omega)⟩))
  have hrem_props (a : V) (ha : a ∈ rem) : 5 ≤ G.dist x a ∧ 5 ≤ G.dist y a ∧ 5 ≤ G.dist z a := by
    obtain ⟨hT,hn⟩ := mem_sdiff.mp ha
    obtain ⟨hthree,hey,hez,hodd⟩ := (mem_filter.mp hT).2
    have hneq : G.dist x a ≠ 3 := fun h => hn (mem_filter.mpr ⟨hT,h⟩)
    rw [Nat.even_iff] at hodd
    omega
  have hrem : rem.card ≤ 1 := card_le_one.mpr fun a ha b hb =>
    far a b (hrem_props a ha) (hrem_props b hb)
  have has_column (v : V) (hv : v ∈ targets) : ∃ a, G.dist x a = 2 ∧ G.Adj a v :=
    predecessor (G := G) ((mem_filter.mp hv).2 : G.dist x v = 2+1)
  let column (v : V) := if hv : v ∈ targets then (has_column v hv).choose else x
  have column_props (v : V) (hv : v ∈ targets) : G.dist x (column v) = 2 ∧ G.Adj (column v) v := by
    simpa only [column,dif_pos hv] using (has_column v hv).choose_spec
  have avoid (a v : V) (hv : v ∈ T) (hav : G.Adj a v) : ¬G.Adj y a ∧ ¬G.Adj z a := by
    obtain ⟨hthree,hey,hez,_⟩ := (mem_filter.mp hv).2
    constructor
    · intro hya
      have h := hc.dist_triangle (u:=y) (v:=a) (w:=v)
      rw [dist_eq_one_iff_adj.mpr hya,dist_eq_one_iff_adj.mpr hav] at h
      omega
    · intro hza
      have h := hc.dist_triangle (u:=z) (v:=a) (w:=v)
      rw [dist_eq_one_iff_adj.mpr hza,dist_eq_one_iff_adj.mpr hav] at h
      omega
  have accessible (v : V) (hv : v ∈ targets) : ∃ b ∈ X, G.Adj b (column v) := by
    obtain ⟨b,hb,hba⟩ := predecessor (G:=G) ((column_props v hv).1 : G.dist x (column v) = 1+1)
    exact ⟨b,(memN x b).mpr (dist_eq_one_iff_adj.mp hb),hba⟩
  obtain ⟨M,group,rep,hm,hfst,hsnd,hgroup,hrep⟩ :=
    Graph189MatchingGroups.exists_matching_groups X targets column G.Adj accessible
  have match_props (p : V × V) (hp : p ∈ M) : G.dist x p.1 = 1 ∧ G.dist x p.2 = 2 ∧
      G.Adj p.1 p.2 ∧ ¬G.Adj y p.2 ∧ ¬G.Adj z p.2 := by
    obtain ⟨hb,ha,hba⟩ := hm p hp
    obtain ⟨v,hv,he⟩ : ∃ v ∈ targets, column v = p.2 := mem_image.mp ha
    have hc' := column_props v hv
    have havoid := avoid _ _ (mem_filter.mp hv).1 hc'.2
    rw [he] at hc' havoid
    exact ⟨dist_eq_one_iff_adj.mpr ((memN _ _).mp hb),hc'.1,hba,havoid⟩
  have row_bound := Graph189MatchedRows.matched_rows_le G hc hxy hxz hyz cap targets column M group rep
    (fun v hv => ⟨(mem_filter.mp hv).2,(column_props v hv).2⟩) match_props hfst hsnd hgroup hrep
  let M1 := M.filter (fun p => G.Adj p.1 y)
  let M2 := M.filter (fun p => G.Adj p.1 z)
  let D1 := M1.image Prod.snd
  let D2 := M2.image Prod.snd
  have col_in_A (p : V × V) (hp : p ∈ M) : p.2 ∈ A := by
    obtain ⟨_,hda,_,hny,hnz⟩ := match_props p hp
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp [hda]⟩,
      fun hs => (mem_union.mp hs).elim (fun hh => hny ((memN _ _).mp hh)) (fun hh => hnz ((memN _ _).mp hh))⟩
  have D1sub : D1 ⊆ E x ∩ E y := by
    intro v hv
    obtain ⟨p,hm1,rfl⟩ := mem_image.mp hv
    obtain ⟨hp,hby⟩ := mem_filter.mp hm1
    have hp' := match_props p hp
    exact mem_inter.mpr ⟨(mem_sdiff.mp (col_in_A p hp)).1,near_even _ _ _ hby.symm hp'.2.2.1 hp'.2.2.2.1⟩
  have D2sub : D2 ⊆ E x ∩ E z := by
    intro v hv
    obtain ⟨p,hm2,rfl⟩ := mem_image.mp hv
    obtain ⟨hp,hbz⟩ := mem_filter.mp hm2
    have hp' := match_props p hp
    exact mem_inter.mpr ⟨(mem_sdiff.mp (col_in_A p hp)).1,near_even _ _ _ hbz.symm hp'.2.2.1 hp'.2.2.2.2⟩
  have QD : Disjoint Q (D1 ∩ D2) := by
    rw [Finset.disjoint_left]
    intro v hq hD
    obtain ⟨p,hp,he⟩ := mem_image.mp (mem_inter.mp hD).1
    have hl : G.dist x v = 1 := dist_eq_one_iff_adj.mpr ((memN _ _).mp (mem_sdiff.mp hq).1)
    have hl' := (match_props p (mem_filter.mp hp).1).2.1
    rw [he] at hl'
    omega
  have hcredits : ∑ p ∈ M, Graph189MatchedRows.credit G y z p = D1.card + D2.card := by
    have inj1 : Set.InjOn Prod.snd (M1 : Set (V × V)) := by
      intro a ha b hb he
      exact hsnd (mem_filter.mp (show a ∈ M1 from ha)).1 (mem_filter.mp (show b ∈ M1 from hb)).1 he
    have inj2 : Set.InjOn Prod.snd (M2 : Set (V × V)) := by
      intro a ha b hb he
      exact hsnd (mem_filter.mp (show a ∈ M2 from ha)).1 (mem_filter.mp (show b ∈ M2 from hb)).1 he
    change _ = (M1.image Prod.snd).card + (M2.image Prod.snd).card
    rw [card_image_of_injOn inj1,card_image_of_injOn inj2]
    simp only [M1,M2,Graph189MatchedRows.credit,Finset.card_filter,Finset.sum_add_distrib]
  have dupl := Graph189MatchedCharging.union_add_credits_le (E x) (E y) (E z) Q D1 D2 qs D1sub D2sub QD
  let cols := M.image Prod.snd
  have cols_size : cols.card = M.card := card_image_of_injOn hsnd
  have cols_sub : cols ⊆ A := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    exact col_in_A p hp
  have capacity : M.card + rem.card ≤ A.card := by
    by_cases hR : rem.Nonempty
    · obtain ⟨v,hv⟩ := hR
      have hT := (mem_sdiff.mp hv).1
      have hvd := (hrem_props v hv).1
      obtain ⟨a,ha,hav⟩ := predecessor (G:=G) (x:=x) (z:=v) (j:=G.dist x v-1) (by omega)
      have hd := (mem_filter.mp hT).2.2.2.2
      have hea : Even (G.dist x a) := by rw [Nat.even_iff] at hd ⊢; omega
      obtain ⟨hny,hnz⟩ := avoid a v hT hav
      have hA : a ∈ A := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hea⟩,
        fun hs => (mem_union.mp hs).elim (fun hh => hny ((memN _ _).mp hh)) (fun hh => hnz ((memN _ _).mp hh))⟩
      have hnot : a ∉ cols := by
        intro hh
        obtain ⟨p,hp,he⟩ := mem_image.mp hh
        have hcol := (match_props p hp).2.1
        rw [he] at hcol
        omega
      have h := card_le_card (insert_subset hA cols_sub)
      rw [card_insert_of_notMem hnot,cols_size] at h
      omega
    · have h := card_le_card cols_sub
      rw [cols_size] at h
      rw [not_nonempty_iff_eq_empty.mp hR]
      simpa using h
  refine ⟨M.card,rem.card,hrem,?_,?_⟩
  · change M.card + rem.card + U.card ≤ G.degree x + G.distEven x
    omega
  have count := card_le_card all
  rw [card_univ] at count
  have hI := Finset.card_union_le ((E y ∪ E z) ∪ E x) I
  have hT := Finset.card_union_le (((E y ∪ E z) ∪ E x) ∪ I) T
  have hsplit : rem.card + targets.card = T.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  rw [hcredits] at row_bound
  have hcx := ecap x
  have hcy := ecap y
  have hcz := ecap z
  change Fintype.card V + U.card + M.card*(M.card+1) ≤ _
  omega
end Graph189MatchedWedge
end
-- Source module Graph189MatchedMetric
section
open SimpleGraph Finset
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189MatchedWedge
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
theorem wedge_order_graph189 (hc : G.Connected) {x y z : V} (hxy : G.Adj x y)
    (hxz : G.Adj x z) (hyz : y ≠ z)
    (cap : ∀ v, G.distEven v ≤ 1+G.secondSmallestDegree) :
    let k := G.secondSmallestDegree
    ∃ t ε : ℕ, ε ≤ 1 ∧
      t + ε + (G.neighborFinset x ∪ (G.neighborFinset y ∪ G.neighborFinset z)).card ≤
        G.degree x + G.distEven x ∧
      Fintype.card V + (G.neighborFinset x ∪ (G.neighborFinset y ∪ G.neighborFinset z)).card +
        t*(t+1) ≤ 3*k+2 + G.degree y + G.degree z + t*k + ε := by
  dsimp only
  have cap' (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by simpa only [Nat.add_comm 1] using cap v
  refine wedge_order_matched hc hxy hxz hyz cap' ?_
  have hdiam := diameter_le_five hc cap
  have hle (a b : V) : G.dist a b ≤ 5 :=
    (G.dist_le_diam (G.connected_iff_ediam_ne_top.mp hc)).trans hdiam
  have low (a : V) (hdx : 5 ≤ G.dist x a) (hdy : 5 ≤ G.dist y a) :
      G.degree a < G.secondSmallestDegree := by
    have hx5 := le_antisymm (hle x a) hdx
    have hy5 := le_antisymm (hle y a) hdy
    rcases degree_pair (G:=G) x y hxy.ne with hh | hh
    · exact (five_endpoints hc cap' x a hx5).resolve_left (not_lt_of_ge hh)
    · exact (five_endpoints hc cap' y a hy5).resolve_left (not_lt_of_ge hh)
  intro a b ha hb
  by_contra hne
  rcases degree_pair (G:=G) a b hne with h | h
  · exact (not_lt_of_ge h) (low a ha.1 ha.2.1)
  · exact (not_lt_of_ge h) (low b hb.1 hb.2.1)
end Graph189MatchedWedge
end
-- Source module Graph189MatchedPack
section
namespace Graph189MatchedPack
def score (k t : ℕ) : ℤ := (t : ℤ) * ((k : ℤ) - t - 1)
def packed (k capacity : ℕ) : ℤ :=
  score k (capacity / 2) + score k (capacity - capacity / 2)
theorem le_packed {k K t₁ t₂ ε₁ ε₂ : ℕ} (hK : K + 3 ≤ k)
    (hsize : t₁ + t₂ + ε₁ + ε₂ ≤ K) :
    score k t₁ + score k t₂ + ε₁ + ε₂ ≤ packed k K := by
  let a := K / 2
  let b := K - a
  change score k t₁ + score k t₂ + ε₁ + ε₂ ≤ score k a + score k b
  have hab : a + b = K := by dsimp [a,b]; omega
  have hab' : a = b ∨ b = a + 1 := by dsimp [a,b]; omega
  have habI : (a : ℤ) + b = (K : ℤ) := by exact_mod_cast hab
  have hsq : ((a : ℤ) - b)^2 ≤ 1 := by
    rcases hab' with h | h
    · have ha : (a : ℤ) = (b : ℤ) := by exact_mod_cast h
      rw [ha,sub_self]
      norm_num
    · have hd : (a : ℤ) - b = -1 := by omega
      rw [hd]
      norm_num
  have hid : 2 * (score k a + score k b - score k t₁ - score k t₂) =
      ((K : ℤ) - (t₁ + t₂ : ℤ)) * (2 * ((k : ℤ) - 1) - K - (t₁ + t₂ : ℤ)) +
      ((t₁ : ℤ) - t₂)^2 - ((a : ℤ) - b)^2 := by
    rw [← habI]
    unfold score
    ring
  by_cases heq : t₁ + t₂ = K
  · have hzero : (K : ℤ) - (t₁ + t₂ : ℤ) = 0 := by omega
    have hε₁ : ε₁ = 0 := by omega
    have hε₂ : ε₂ = 0 := by omega
    have hsmall : ((a : ℤ) - b)^2 ≤ ((t₁ : ℤ) - t₂)^2 := by
      rcases hab' with h | h
      · have ha : (a : ℤ) = (b : ℤ) := by exact_mod_cast h
        rw [ha,sub_self,zero_pow (by decide : 2 ≠ 0)]
        exact sq_nonneg _
      · have hne : t₁ ≠ t₂ := by omega
        have hlarge : 1 ≤ ((t₁ : ℤ) - t₂)^2 := by
          rcases lt_or_gt_of_ne hne with hh | hh
          · have hmult := mul_nonneg
              (show 0 ≤ (t₂ : ℤ) - t₁ - 1 by omega)
              (show 0 ≤ (t₂ : ℤ) - t₁ + 1 by omega)
            nlinarith only [hmult]
          · have hmult := mul_nonneg
              (show 0 ≤ (t₁ : ℤ) - t₂ - 1 by omega)
              (show 0 ≤ (t₁ : ℤ) - t₂ + 1 by omega)
            nlinarith only [hmult]
        exact hsq.trans hlarge
    rw [hzero,zero_mul,zero_add] at hid
    rw [hε₁,hε₂]
    simp only [Nat.cast_zero, add_zero]
    linarith only [hid,hsmall]
  · have hgap : 1 ≤ (K : ℤ) - (t₁ + t₂ : ℤ) := by omega
    have hfactor : 4 ≤ 2 * ((k : ℤ) - 1) - K - (t₁ + t₂ : ℤ) := by omega
    have hε : (ε₁ : ℤ) + ε₂ ≤ (K : ℤ) - (t₁ + t₂ : ℤ) := by omega
    have hprod := mul_nonneg (show 0 ≤ (K : ℤ) - (t₁ + t₂ : ℤ) by omega)
      (sub_nonneg.mpr hfactor)
    nlinarith only [hid,hgap,hε,hprod,hsq,sq_nonneg ((t₁ : ℤ) - t₂)]
end Graph189MatchedPack
end
-- Source module Graph189MatchedRootWidth
section
namespace Graph189MatchedRootWidth
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
def admissible (n k d D : ℕ) : Prop :=
  Graph189RootWidth.width n k d ≤ D ∧
    (d ≤ D ∨ (2 + (d-k) ≤ D ∧
      (2*n : ℤ) ≤ 6*k+D+Graph189MatchedPack.packed k (D-2-(d-k))))
instance (n k d D : ℕ) : Decidable (admissible n k d D) := by
  unfold admissible
  infer_instance
private def candidates (n k d : ℕ) : Finset ℕ :=
  (range (max (Graph189RootWidth.width n k d) d + 1)).filter (admissible n k d)
private theorem max_mem (n k d : ℕ) : max (Graph189RootWidth.width n k d) d ∈ candidates n k d :=
  mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self _),le_max_left _ _,Or.inl (le_max_right _ _)⟩
def width (n k d : ℕ) : ℕ := (candidates n k d).min' ⟨_,max_mem n k d⟩
theorem width_admissible (n k d : ℕ) : admissible n k d (width n k d) :=
  (mem_filter.mp (Finset.min'_mem (candidates n k d) ⟨_,max_mem n k d⟩)).2
theorem width_le_admissible {n k d D : ℕ} (h : admissible n k d D) : width n k d ≤ D := by
  by_cases hlo : D ≤ max (Graph189RootWidth.width n k d) d
  · exact Finset.min'_le _ _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hlo),h⟩)
  · exact (Finset.min'_le _ _ (max_mem n k d)).trans (by omega)
private theorem linear_width_le {n k d D : ℕ}
    (h : 2*n+k*d ≤ 4*k+k*k+(k+1)*D) : Graph189RootWidth.width n k d ≤ D := by
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < k+1)).mpr
  have hsub : 2*n+k*d-(4*k+k*k) ≤ (k+1)*D := by omega
  rw [Nat.succ_mul D (k+1), Nat.mul_comm D (k+1)]
  omega
variable {V : Type*} {G : SimpleGraph V}
theorem predecessor {x z : V} {j : ℕ} (hz : G.dist x z = j+1) :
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
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
private theorem union_lower {a b c : V} (hab : G.Adj b a) (hbc : G.Adj b c)
    (hne : a ≠ c) (hac : ¬G.Adj a c) :
    G.degree a + G.degree c + 2 ≤
      (G.neighborFinset b ∪ (G.neighborFinset a ∪ G.neighborFinset c)).card +
      (G.neighborFinset a ∩ G.neighborFinset c).card := by
  classical
  let S := G.neighborFinset a ∪ G.neighborFinset c
  have ha : a ∉ S := by
    intro h
    rcases Finset.mem_union.mp h with h|h
    · exact G.loopless.irrefl a ((G.mem_neighborFinset _ _).mp h)
    · exact hac ((G.mem_neighborFinset _ _).mp h).symm
  have hc : c ∉ S := by simp [S, G.mem_neighborFinset, hac]
  have ha' : a ∉ insert c S := by simp [hne, ha]
  have sub : insert a (insert c S) ⊆ G.neighborFinset b ∪ S := by
    intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact mem_union_left _ ((G.mem_neighborFinset _ _).mpr hab)
    rcases mem_insert.mp hu with rfl|hu
    · exact mem_union_left _ ((G.mem_neighborFinset _ _).mpr hbc)
    · exact mem_union_right _ hu
  have h := card_le_card sub
  rw [card_insert_of_notMem ha', card_insert_of_notMem hc] at h
  have hh := card_union_add_card_inter (G.neighborFinset a) (G.neighborFinset c)
  rw [G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hh
  change S.card + _ = _ at hh
  change _ ≤ (G.neighborFinset b ∪ S).card + _
  omega
def codegreeSum (G : SimpleGraph V) [DecidableRel G.Adj] (x i j y : V) : ℕ :=
  (G.neighborFinset x ∩ G.neighborFinset j).card + (G.neighborFinset y ∩ G.neighborFinset i).card
variable [Nontrivial V]
theorem geodesic_admissible (hc : G.Connected) {x i j y : V}
    (hxi : G.Adj x i) (hij : G.Adj i j) (hjy : G.Adj j y) (hxy : G.dist x y = 3)
    (hcap : ∀ v, G.distEven v ≤ 1+G.secondSmallestDegree)
    (hhighx : G.secondSmallestDegree ≤ G.degree x)
    (hhighy : G.secondSmallestDegree ≤ G.degree y) :
    admissible (Fintype.card V) G.secondSmallestDegree (G.degree x) (codegreeSum G x i j y) := by
  let k := G.secondSmallestDegree
  let D := codegreeSum G x i j y
  let n := Fintype.card V
  have cap (v : V) : G.distEven v ≤ k+1 := by simpa only [k,Nat.add_comm 1] using hcap v
  have dx := hc.dist_triangle (u:=x) (v:=i) (w:=y)
  have dy := hc.dist_triangle (u:=x) (v:=j) (w:=y)
  rw [hxy, dist_eq_one_iff_adj.mpr hxi] at dx
  rw [hxy, dist_eq_one_iff_adj.mpr hjy] at dy
  have nxj : ¬G.Adj x j := by
    intro hh
    rw [dist_eq_one_iff_adj.mpr hh] at dy
    omega
  have nyi : ¬G.Adj y i := by
    intro hh
    rw [dist_eq_one_iff_adj.mpr hh.symm] at dx
    omega
  have hxj : x ≠ j := by rintro rfl; simp at dy
  have hyi : y ≠ i := by rintro rfl; simp at dx
  change admissible n k (G.degree x) D
  refine ⟨?_, ?_⟩
  · have hw := Graph189RetainedWidth.geodesic_degree_width hc hxi hij hjy hxy cap
    have hdeg := Nat.mul_le_mul_left k hhighy
    apply linear_width_le
    change 2*n+k*(G.degree x+G.degree y) ≤ 4*k+2*k*k+(k+1)*D at hw
    nlinarith only [hw,hdeg]
  by_cases hD : G.degree x ≤ D
  · exact Or.inl hD
  obtain ⟨t₁,ε₁,_,hcap₁,hord₁⟩ := Graph189MatchedWedge.wedge_order_graph189 hc hxi.symm hij hxj hcap
  obtain ⟨t₂,ε₂,_,hcap₂,hord₂⟩ := Graph189MatchedWedge.wedge_order_graph189 hc hjy hij.symm hyi hcap
  have u₁ := union_lower hxi.symm hij hxj nxj
  have u₂ := union_lower hjy hij.symm hyi nyi
  have ei := cap i
  have ej := cap j
  let K := D-2-(G.degree x-k)
  have hcapacity : t₁+t₂+ε₁+ε₂+2+(G.degree x-k) ≤ D := by
    dsimp [D,codegreeSum]
    change k ≤ G.degree x at hhighx
    change k ≤ G.degree y at hhighy
    omega
  have hsmall : K+3 ≤ k := by
    change k ≤ G.degree x at hhighx
    dsimp only [K]
    omega
  have hfit : t₁+t₂+ε₁+ε₂ ≤ K := by dsimp only [K]; omega
  have horder : 2*n+t₁*(t₁+1)+t₂*(t₂+1) ≤ 6*k+D+t₁*k+t₂*k+ε₁+ε₂ := by
    change Fintype.card V + _ + _ ≤ 3*k+2+_+_+t₁*k+ε₁ at hord₁
    change Fintype.card V + _ + _ ≤ 3*k+2+_+_+t₂*k+ε₂ at hord₂
    dsimp [n,D,codegreeSum]
    omega
  have horderI : (2*n : ℤ)+(t₁ : ℤ)*((t₁ : ℤ)+1)+(t₂ : ℤ)*((t₂ : ℤ)+1) ≤
      6*k+D+(t₁ : ℤ)*k+(t₂ : ℤ)*k+ε₁+ε₂ := by exact_mod_cast horder
  have packed := Graph189MatchedPack.le_packed hsmall hfit
  refine Or.inr ⟨by omega,?_⟩
  change (2*n : ℤ) ≤ 6*k+D+Graph189MatchedPack.packed k K
  unfold Graph189MatchedPack.score at packed
  nlinarith only [horderI,packed]
theorem root_matched_width_all (hc : G.Connected)
    (hcap : (univ.image (distEven G)).max' (by simp) ≤ 1+G.secondSmallestDegree) :
    width (Fintype.card V) G.secondSmallestDegree G.maxDegree *
      (Fintype.card V - G.maxDegree - G.secondSmallestDegree - 2) ≤
        G.secondSmallestDegree * G.maxDegree ∧
    (width (Fintype.card V) G.secondSmallestDegree G.maxDegree - G.secondSmallestDegree) *
      (Fintype.card V - G.maxDegree - G.secondSmallestDegree - 2) ≤
        G.secondSmallestDegree * G.secondSmallestDegree ∧
    (width (Fintype.card V) G.secondSmallestDegree G.maxDegree - G.secondSmallestDegree) *
      (Fintype.card V - G.maxDegree - G.secondSmallestDegree - 2) ≤
        G.secondSmallestDegree * (2*G.secondSmallestDegree-(G.maxDegree-G.secondSmallestDegree)-1) := by
  classical
  let k := G.secondSmallestDegree
  let n := Fintype.card V
  obtain ⟨x,hx⟩ := G.exists_maximal_degree_vertex
  let B := univ.filter (fun b => G.dist x b = 2)
  let C := Graph189HighThirdLayer.highThird G x
  have hmax (a : V) : G.degree a ≤ G.degree x := hx ▸ G.degree_le_maxDegree a
  obtain ⟨p,q,hpq⟩ := exists_pair_ne V
  have large : k ≤ G.degree x := by
    rcases degree_pair (G := G) p q hpq with hp | hq
    · exact hp.trans (hmax p)
    · exact hq.trans (hmax q)
  have cap₀ (a : V) : G.distEven a ≤ 1+k :=
    (le_max' _ _ (mem_image_of_mem (distEven G) (mem_univ a))).trans hcap
  have cap (a : V) : G.distEven a ≤ k+1 := by simpa only [Nat.add_comm 1] using cap₀ a
  have hB (b : V) (hb : b ∈ B) : G.dist x b = 2 := (mem_filter.mp hb).2
  have pred (b : V) (hb : b ∈ B) : ∃ i, G.Adj x i ∧ G.Adj i b := by
    obtain ⟨i,hi,hb'⟩ := predecessor (j := 1) (hB b hb)
    exact ⟨i, dist_eq_one_iff_adj.mp hi, hb'⟩
  have hC (y : V) (hy : y ∈ C) : G.dist x y = 3 := (mem_filter.mp hy).2.1
  have w (y : V) (hy : y ∈ C) :
      width n k (G.degree x) ≤ ((G.neighborFinset x).filter (fun a => G.dist a y = 2)).card +
        (B.filter (fun b => G.Adj b y)).card := by
    obtain ⟨j,hj,hjy⟩ := predecessor (j := 2) (hC y hy)
    obtain ⟨i,hi,hij⟩ := predecessor (j := 1) hj
    have hxi := dist_eq_one_iff_adj.mp hi
    have hky : k ≤ G.degree y := (mem_filter.mp hy).2.2
    exact (width_le_admissible (geodesic_admissible hc hxi hij hjy (hC y hy) cap₀ large hky)).trans
      (Graph189ColumnCancel.geodesic_cost hc x i j y B
        (fun b hb => mem_filter.mpr ⟨mem_univ b,hb⟩) hxi hij hjy (hC y hy))
  have pay := Graph189ColumnCancel.full_column_cancellation hc x B C hmax large hB pred hC cap w
  have layer := Graph189HighThirdLayer.card_highThird_at_max hc hcap x hx.symm
  change n - G.maxDegree - k - 2 ≤ C.card at layer
  have second := Graph189SecondLayerBudget.bounds hc x B C large hB pred hC cap w
  rw [hx] at layer ⊢
  exact ⟨(Nat.mul_le_mul_left (width n k (G.degree x)) layer).trans pay,
    (Nat.mul_le_mul_left (width n k (G.degree x)-k) layer).trans second.1,
    (Nat.mul_le_mul_left (width n k (G.degree x)-k) layer).trans second.2⟩
theorem root_matched_width_bounds (hc : G.Connected)
    (hcap : (univ.image (distEven G)).max' (by simp) ≤ 1+G.secondSmallestDegree) :
    width (Fintype.card V) G.secondSmallestDegree G.maxDegree *
      (Fintype.card V - G.maxDegree - G.secondSmallestDegree - 2) ≤
        G.secondSmallestDegree * G.maxDegree ∧
    (width (Fintype.card V) G.secondSmallestDegree G.maxDegree - G.secondSmallestDegree) *
      (Fintype.card V - G.maxDegree - G.secondSmallestDegree - 2) ≤
        G.secondSmallestDegree * G.secondSmallestDegree := by
  have h := root_matched_width_all hc hcap
  exact ⟨h.1,h.2.1⟩
end Graph189MatchedRootWidth
end
-- Source module Graph189MatchedRooted
section
namespace Graph189MatchedRooted
open Finset SimpleGraph
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
private theorem score_bound {k e t ε : ℕ} (hsmall : 2*e+1 ≤ k) (hfit : t+ε ≤ e) :
    Graph189MatchedPack.score k t + ε ≤ Graph189MatchedPack.score k e := by
  by_cases he : t = e
  · have hz : ε = 0 := by omega
    simp [he,hz]
  · have hm := mul_nonneg (show 0 ≤ (e : ℤ)-t by omega)
      (show 0 ≤ (k : ℤ)-e-t-2 by omega)
    have hε : (ε : ℤ) ≤ (e : ℤ)-t := by omega
    unfold Graph189MatchedPack.score
    nlinarith only [hm,hε]
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Nontrivial V] in
private theorem rooted_local_ore_distinct (hc : G.Connected) (z : V)
    (ore : ∀ {u w v : V}, u ≠ z → v ≠ z → u ≠ v → G.Adj u w → G.Adj w v → ¬G.Adj u v →
      (G.neighborFinset u ∪ G.neighborFinset w ∪ G.neighborFinset v).card ≤
        G.degree u + G.degree v) :
    ∃ v, ∃ p : G.Walk z v, p.IsHamiltonian := by
  obtain ⟨v,P,hp,longest⟩ := Graph189RootedPath.exists_rooted_longest G z
  refine ⟨v,P,hp.isHamiltonian_iff.mpr ?_⟩
  intro x
  by_contra hx
  obtain ⟨u,hu,hcP⟩ := Graph189RootedPath.exists_exterior_contact P hc ⟨x,hx⟩
  obtain ⟨W,succ,hn,hi,ht,hm,ha,hc',hs,huz⟩ :=
    Graph189RootedPath.successors_of_rooted_longest P hp longest hu hcP
  obtain ⟨w,hw,hbad⟩ := Graph189RootedOreCount.bad_wedge_of_successors u W succ hn hi ht hm ha hc'
  have hne : u ≠ succ w := (hm _ hw).1.symm
  exact (not_lt_of_ge (ore huz (hs _ hw).2 hne (ht _ hw) (hs _ hw).1 (hm _ hw).2)) hbad
private theorem of_score_bound (hc : G.Connected)
    (hcap : (univ.image (distEven G)).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (bound : ℤ)
    (hscore : ∀ t ε : ℕ, t+ε ≤ G.maxDegree-G.secondSmallestDegree →
      Graph189MatchedPack.score G.secondSmallestDegree t + ε ≤ bound)
    (horder : 3*(G.secondSmallestDegree : ℤ)+1+bound < Fintype.card V) :
    ∃ z, G.degree z = G.minDegree ∧ ∃ v, ∃ p : G.Walk z v, p.IsHamiltonian := by
  classical
  let k := G.secondSmallestDegree
  let e := G.maxDegree-k
  let n := Fintype.card V
  obtain ⟨z,hz⟩ := G.exists_minimal_degree_vertex
  have high (u : V) (hu : u ≠ z) : k ≤ G.degree u := by
    rcases degree_pair (G := G) u z hu with h|h
    · exact h
    · exact h.trans (hz ▸ G.minDegree_le_degree u)
  have cap (v : V) : G.distEven v ≤ 1+k :=
    (le_max' _ _ (mem_image_of_mem (distEven G) (mem_univ v))).trans hcap
  refine ⟨z,hz.symm,rooted_local_ore_distinct hc z ?_⟩
  intro u w v hu hv hneq huw hwv _
  let U := (G.neighborFinset w ∪ (G.neighborFinset u ∪ G.neighborFinset v)).card
  by_contra hlocal
  have bad : G.degree u + G.degree v + 1 ≤ U := by
    have hp := Nat.lt_of_not_ge hlocal
    have hp' : G.degree u + G.degree v < U := by
      dsimp only [U]
      simpa only [Finset.union_assoc,Finset.union_left_comm,Finset.union_comm] using hp
    omega
  obtain ⟨t,ε,_,hbudget,hbound⟩ :=
    Graph189MatchedWedge.wedge_order_graph189 hc huw.symm hwv hneq cap
  change t+ε+U ≤ G.degree w+G.distEven w at hbudget
  change n+U+t*(t+1) ≤ 3*k+2+G.degree u+G.degree v+t*k+ε at hbound
  have hw := G.degree_le_maxDegree w
  have hku := high u hu
  have hkv := high v hv
  have hkmax := hku.trans (G.degree_le_maxDegree u)
  have hcw := cap w
  have hfit : t+ε ≤ e := by dsimp only [e]; omega
  have hs := hscore t ε hfit
  have hboundI : (n : ℤ)+U+(t : ℤ)*((t : ℤ)+1) ≤
      3*k+2+G.degree u+G.degree v+(t : ℤ)*k+ε := by exact_mod_cast hbound
  have hbadI : (G.degree u : ℤ)+G.degree v+1 ≤ U := by exact_mod_cast bad
  change (3*(k : ℤ)+1+bound) < n at horder
  unfold Graph189MatchedPack.score at hs
  nlinarith only [hboundI,hbadI,horder,hs]
theorem of_matched_order (hc : G.Connected)
    (hcap : (univ.image (distEven G)).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (hsmall : 2*(G.maxDegree-G.secondSmallestDegree)+1 ≤ G.secondSmallestDegree)
    (horder : 3*(G.secondSmallestDegree : ℤ)+1+
      Graph189MatchedPack.score G.secondSmallestDegree (G.maxDegree-G.secondSmallestDegree) < Fintype.card V) :
    ∃ z, G.degree z = G.minDegree ∧ ∃ v, ∃ p : G.Walk z v, p.IsHamiltonian :=
  of_score_bound hc hcap _ (fun _ _ hfit => score_bound hsmall hfit) horder
private theorem score_le_linear {k e t ε : ℕ} (hk : 3 ≤ k) (hfit : t+ε ≤ e) :
    Graph189MatchedPack.score k t + ε ≤ ((k : ℤ)-2)*e := by
  have ht : 0 ≤ (t : ℤ)*((t : ℤ)-1) := by
    by_cases h : t = 0
    · simp [h]
    · exact mul_nonneg (by omega) (by omega)
  have he := mul_nonneg (show 0 ≤ (ε : ℤ) by omega) (show 0 ≤ (k : ℤ)-3 by omega)
  have hs := mul_nonneg (show 0 ≤ (k : ℤ)-2 by omega) (show 0 ≤ (e : ℤ)-t-ε by omega)
  unfold Graph189MatchedPack.score
  nlinarith only [ht,he,hs]
theorem of_linear_order (hc : G.Connected)
    (hcap : (univ.image (distEven G)).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (hk : 3 ≤ G.secondSmallestDegree)
    (horder : 3*(G.secondSmallestDegree : ℤ)+1+((G.secondSmallestDegree : ℤ)-2)*
      ((G.maxDegree-G.secondSmallestDegree : ℕ) : ℤ) < Fintype.card V) :
    ∃ z, G.degree z = G.minDegree ∧ ∃ v, ∃ p : G.Walk z v, p.IsHamiltonian :=
  of_score_bound hc hcap _ (fun _ _ hfit => score_le_linear hk hfit) horder
end Graph189MatchedRooted
end
-- Source module Graph189MatchedFloor
section
open SimpleGraph Finset
namespace Graph189MatchedFloor
theorem mono {b n k d : ℕ} (hn : b ≤ n) :
    Graph189MatchedRootWidth.width b k d ≤ Graph189MatchedRootWidth.width n k d := by
  apply Graph189MatchedRootWidth.width_le_admissible
  obtain ⟨linear,h⟩ := Graph189MatchedRootWidth.width_admissible n k d
  refine ⟨le_trans ?_ linear,?_⟩
  · unfold Graph189RootWidth.width
    exact Nat.div_le_div_right (by omega)
  rcases h with h|⟨enough,h⟩
  · exact Or.inl h
  exact Or.inr ⟨enough,by omega⟩
def Fits (b k e : ℕ) : Prop :=
  let d := k+e
  let w := Graph189MatchedRootWidth.width b k d
  let L := b-d-k-2
  w*L ≤ k*d ∧ (w-k)*L ≤ k*k ∧
    ((b:ℤ)≤3*(k:ℤ)+1+((k:ℤ)-2)*e) ∧
    (2*e+1 ≤ k → (b:ℤ)≤3*(k:ℤ)+1+Graph189MatchedPack.score k e)
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem necessary (hc : G.Connected)
    (cap : (univ.image (distEven G)).max' (by simp)≤1+G.secondSmallestDegree)
    (bad : ¬∃ a b,∃p : G.Walk a b,p.IsHamiltonian)
    {b : ℕ} (floor : b ≤ Fintype.card V) (hk : 3 ≤ G.secondSmallestDegree) :
    Fits b G.secondSmallestDegree (G.maxDegree-G.secondSmallestDegree) := by
  let k := G.secondSmallestDegree
  let d := G.maxDegree
  let n := Fintype.card V
  let e := d-k
  have min : k ≤ d := by
    obtain ⟨a,v,ne⟩ := exists_pair_ne V
    rcases OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) a v ne with h|h
    · exact h.trans (G.degree_le_maxDegree a)
    · exact h.trans (G.degree_le_maxDegree v)
  have de : k+e=d := by dsimp [e]; omega
  have w := mono (k:=k) (d:=d) floor
  have l : b-d-k-2 ≤ n-d-k-2 := by dsimp [n]; omega
  have bounds := Graph189MatchedRootWidth.root_matched_width_bounds hc cap
  change Graph189MatchedRootWidth.width n k d*(n-d-k-2) ≤ k*d ∧
    (Graph189MatchedRootWidth.width n k d-k)*(n-d-k-2) ≤ k*k at bounds
  change Fits b k e
  unfold Fits
  rw [de]
  refine ⟨(Nat.mul_le_mul w l).trans bounds.1,
    (Nat.mul_le_mul (Nat.sub_le_sub_right w k) l).trans bounds.2,?_,?_⟩
  · by_contra! h
    obtain ⟨x,_,y,p,hp⟩ := Graph189MatchedRooted.of_linear_order hc cap hk
      (by change 3*(k:ℤ)+1+((k:ℤ)-2)*(e:ℤ)<(n:ℤ); dsimp only [n]; omega)
    exact bad ⟨x,y,p,hp⟩
  · intro small
    by_contra! h
    obtain ⟨x,_,y,p,hp⟩ := Graph189MatchedRooted.of_matched_order hc cap small
      (by change 3*(k:ℤ)+1+Graph189MatchedPack.score k e<(n:ℤ); dsimp only [n]; omega)
    exact bad ⟨x,y,p,hp⟩
theorem column (hc : G.Connected)
    (cap : (univ.image (distEven G)).max' (by simp)≤1+G.secondSmallestDegree)
    {b : ℕ} (floor : b ≤ Fintype.card V) :
    let k := G.secondSmallestDegree
    let d := G.maxDegree
    (Graph189RootWidth.width b k d-k)*(b-d-k-2) ≤ k*(2*k-(d-k)-1) := by
  have bound := (Graph189MatchedRootWidth.root_matched_width_all hc cap).2.2
  let k := G.secondSmallestDegree
  let d := G.maxDegree
  have w := (Graph189MatchedRootWidth.width_admissible b k d).1.trans (mono floor)
  exact (Nat.mul_le_mul (Nat.sub_le_sub_right w k) (show b-d-k-2 ≤ Fintype.card V-d-k-2 by omega)).trans bound
end Graph189MatchedFloor
end
-- Source module Graph189RootDegreeSavings
section
open Finset SimpleGraph
namespace Graph189RootDegreeSavings
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
private theorem flip (A B : Finset V) (r : V → V → Prop) [DecidableRel r] :
    (∑ a∈A,(B.filter (fun b => r a b)).card)=∑ b∈B,(A.filter (fun a => r a b)).card := by
  simp only [card_eq_sum_ones,sum_filter]
  exact sum_comm
theorem budget (hc : G.Connected) (x : V) (B C : Finset V) {k w : ℕ}
    (maxd : ∀a,G.degree a ≤ G.degree x) (large : k ≤ G.degree x)
    (hB : ∀b∈B,G.dist x b=2) (pred : ∀b∈B,∃i,G.Adj x i ∧ G.Adj i b)
    (hC : ∀y∈C,G.dist x y=3) (cap : ∀a,G.distEven a ≤ k+1)
    (width : ∀y∈C,w≤((G.neighborFinset x).filter (fun a => G.dist a y=2)).card+
      (B.filter (fun b => G.Adj b y)).card) :
    w*C.card + (G.degree x-k)*B.card + (∑a∈G.neighborFinset x,(G.degree x-G.degree a)) ≤ k*G.degree x := by
  classical
  let A := G.neighborFinset x
  have row (a : V) (ha : a∈A) := Graph189ColumnCancel.row_bound_with_deficit hc x a B C
    ((G.mem_neighborFinset _ _).mp ha) (maxd a) hB hC (cap a)
  have col (b : V) (hb : b∈B) :
      (C.filter (fun y => G.Adj b y)).card+(G.degree x-k)≤(A.filter (fun a => G.dist a b≤2)).card := by
    obtain ⟨i,hi,hb'⟩ := pred b hb
    exact Graph189ColumnCancel.column hc x b i C large hi hb' hC (cap i)
  have wr := sum_le_sum width
  have rr := sum_le_sum row
  have cr := sum_le_sum col
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at wr rr cr
  rw [←flip A C (fun a y => G.dist a y=2),←flip B C G.Adj] at wr
  rw [←flip A B (fun a b => G.dist a b≤2)] at cr
  have finish : C.card*w+B.card*(G.degree x-k)+(∑a∈A,(G.degree x-G.degree a)) ≤ A.card*k := by omega
  simpa only [A,G.card_neighborFinset_eq_degree,Nat.mul_comm] using finish
private theorem target_wedge (hc : G.Connected) {i j y x : V} {k : ℕ}
    (ji : G.Adj j i) (jy : G.Adj j y) (iy : i≠y) (miss : ¬G.Adj i y)
    (top : ∀a,G.degree a ≤ G.degree x) (high : k ≤ G.degree y) (cap : ∀a,G.distEven a ≤ k+1) :
    Fintype.card V≤2*k+(k+1)*(G.neighborFinset i∩G.neighborFinset y).card+
      k*(G.degree x-G.degree i) := by
  have wedge := Graph189WedgeOrder.wedge_order hc ji jy miss cap
  have union := Nat.mul_le_mul_left (k+1) (Graph189RetainedWidth.union_lower ji jy iy miss)
  have even := Nat.mul_le_mul_left k (cap j)
  have max := Nat.mul_le_mul_left k (top j)
  have dy := Nat.mul_le_mul_left k high
  have id := congrArg (fun u : ℕ => k*u) (Nat.sub_add_cancel (top i))
  nlinarith only [wedge,union,even,max,dy,id]
theorem charge (hc : G.Connected) (x : V) (B C : Finset V) {k w m t : ℕ}
    (top : ∀a,G.degree a ≤ G.degree x) (cap : ∀a,G.distEven a ≤ k+1)
    (hC : ∀y∈C,G.dist x y=3) (high : ∀y∈C,k ≤ G.degree y)
    (allB : ∀b,G.dist x b=2 → b∈B)
    (pick : ∀y∈C,∃j∈B,G.Adj j y ∧
      w≤(G.neighborFinset x∩G.neighborFinset j).card+(B.filter (fun b => G.Adj b y)).card)
    (col : ∀b∈B,(C.filter (fun y => G.Adj b y)).card ≤ k)
    (row : ∀a∈G.neighborFinset x,(C.filter (fun y => G.dist a y=2)).card ≤ k)
    (space : m+t ≤ w+1) (floor : 2*k+(k+1)*(t-1) < Fintype.card V) :
    m*t*C.card ≤ k*(m*B.card+(∑a∈G.neighborFinset x,(G.degree x-G.degree a))) := by
  classical
  let A := G.neighborFinset x
  let d (a : V) := G.degree x-G.degree a
  let q (y : V) := (B.filter (fun b => G.Adj b y)).card
  let D (y : V) := A.filter (fun a => G.dist a y=2)
  have charge (y : V) (hy : y∈C) : m*t ≤ m*q y+∑a∈D y,d a := by
    by_cases sat : t ≤ q y
    · exact (Nat.mul_le_mul_left m sat).trans (Nat.le_add_right _ _)
    obtain ⟨j,_,jy,width⟩ := pick y hy
    let H := G.neighborFinset x∩G.neighborFinset j
    change w ≤ H.card+q y at width
    have hxy := hC y hy
    have sub : H⊆D y := by
      intro i hi
      obtain ⟨xi,ji⟩ := mem_inter.mp hi
      refine mem_filter.mpr ⟨xi,?_⟩
      have low := hc.dist_triangle (u:=x) (v:=i) (w:=y)
      have up := hc.dist_triangle (u:=i) (v:=j) (w:=y)
      rw [dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp xi)] at low
      rw [dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp ji).symm,dist_eq_one_iff_adj.mpr jy] at up
      omega
    have short (i : V) (hi : i∈H) : t-q y ≤ d i := by
      have ii := (mem_filter.mp (sub hi)).2
      obtain ⟨xi,ji⟩ := mem_inter.mp hi
      have wedge := target_wedge hc ((G.mem_neighborFinset _ _).mp ji) jy
        (fun eq => by rw [eq,SimpleGraph.dist_self] at ii; contradiction)
        (fun h => by rw [dist_eq_one_iff_adj.mpr h] at ii; contradiction) top (high y hy) cap
      have common : G.neighborFinset i∩G.neighborFinset y⊆B.filter (fun b => G.Adj b y) := by
        intro b hb
        obtain ⟨ib,yb⟩ := mem_inter.mp hb
        have by' := ((G.mem_neighborFinset _ _).mp yb).symm
        apply mem_filter.mpr ⟨allB b ?_,by'⟩
        have low := hc.dist_triangle (u:=x) (v:=b) (w:=y)
        have up := hc.dist_triangle (u:=x) (v:=i) (w:=b)
        rw [dist_eq_one_iff_adj.mpr by'] at low
        rw [dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp xi),dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp ib)] at up
        omega
      have cmp := Nat.mul_le_mul_left (k+1) (card_le_card common)
      change _≤(k+1)*q y at cmp
      change _≤2*k+_+k*d i at wedge
      by_contra! fail
      have mul := Nat.mul_le_mul_left (k+1) (show q y+d i ≤ t-1 by omega)
      nlinarith only [mul,wedge,floor,cmp,Nat.zero_le (d i)]
    have bound := sum_le_sum short
    simp only [sum_const,smul_eq_mul] at bound
    have subset := sum_le_sum_of_subset_of_nonneg sub (fun a _ _ => Nat.zero_le (d a))
    have many := Nat.mul_le_mul_right (t-q y) (show m ≤ H.card by omega)
    have eq := congrArg (fun u : ℕ => m*u) (Nat.sub_add_cancel (by omega : q y ≤ t))
    nlinarith only [many,bound,subset,eq]
  have totals := sum_le_sum charge
  simp only [sum_const,smul_eq_mul,sum_add_distrib,←mul_sum] at totals
  have qtotal : (∑y∈C,q y) ≤ B.card*k := by
    have h := sum_le_sum col
    simp only [sum_const,smul_eq_mul] at h
    rwa [flip B C G.Adj] at h
  have colD (a : V) (ha : a∈A) : (C.filter (fun y => G.dist a y=2)).card*d a ≤ k*d a :=
    Nat.mul_le_mul_right _ (row a ha)
  have dtotal := sum_le_sum colD
  rw [←mul_sum] at dtotal
  have ex : (∑y∈C,∑a∈D y,d a)=∑a∈A,(C.filter (fun y => G.dist a y=2)).card*d a := by
    simp only [D,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [←sum_filter,sum_const,smul_eq_mul]
  rw [ex] at totals
  have mQ := Nat.mul_le_mul_left m qtotal
  change m*t*C.card ≤ k*(m*B.card+∑a∈A,d a)
  nlinarith only [totals,mQ,dtotal]
end Graph189RootDegreeSavings
end
-- Source module Graph189PaidRootWidth
section
open SimpleGraph Finset OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1
namespace Graph189PaidRootWidth
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem bound (hc : G.Connected)
    (cap : (univ.image (distEven G)).max' (by simp)≤1+G.secondSmallestDegree)
    {b w t m : ℕ} (order : b ≤ Fintype.card V) (W : w ≤ Graph189RootWidth.width b G.secondSmallestDegree G.maxDegree)
    (fit : m+t ≤ w+1) (spend : m ≤ G.maxDegree-G.secondSmallestDegree)
    (floor : 2*G.secondSmallestDegree+(G.secondSmallestDegree+1)*(t-1) < b) :
    (G.secondSmallestDegree*w+m*t)*(b-G.maxDegree-G.secondSmallestDegree-2)≤
      G.secondSmallestDegree*(G.secondSmallestDegree*G.maxDegree) := by
  classical
  let k := G.secondSmallestDegree
  let n := Fintype.card V
  obtain ⟨x,hx⟩ := G.exists_maximal_degree_vertex
  let A := G.neighborFinset x
  let B := univ.filter (fun j => G.dist x j=2)
  let C := Graph189HighThirdLayer.highThird G x
  have large : k ≤ G.degree x := by
    obtain ⟨p,q,ne⟩ := exists_pair_ne V
    rw [←hx]
    rcases degree_pair (G:=G) p q ne with h|h
    · exact h.trans (G.degree_le_maxDegree p)
    · exact h.trans (G.degree_le_maxDegree q)
  have top (a : V) : G.degree a ≤ G.degree x := hx ▸ G.degree_le_maxDegree a
  have point (a : V) : G.distEven a≤1+k := (le_max' _ _ (mem_image_of_mem _ (mem_univ a))).trans cap
  have cp (a : V) : G.distEven a ≤ k+1 := by simpa only [Nat.add_comm 1] using point a
  have layerB (j : V) (hj : j∈B) : G.dist x j=2 := (mem_filter.mp hj).2
  have allB (j : V) (hj : G.dist x j=2) : j∈B := mem_filter.mpr ⟨mem_univ _,hj⟩
  have pred (j : V) (hj : j∈B) : ∃i,G.Adj x i ∧ G.Adj i j := by
    obtain ⟨i,di,ij⟩ := Graph189MatchedRootWidth.predecessor (j:=1) (layerB j hj)
    exact ⟨i,dist_eq_one_iff_adj.mp di,ij⟩
  have layerC (y : V) (hy : y∈C) : G.dist x y=3 := (mem_filter.mp hy).2.1
  have high (y : V) (hy : y∈C) : k ≤ G.degree y := (mem_filter.mp hy).2.2
  have linear : w ≤ Graph189RootWidth.width n k (G.degree x) := by
    rw [hx] at W
    change w ≤ Graph189RootWidth.width b k (G.degree x) at W
    apply W.trans
    unfold Graph189RootWidth.width
    exact Nat.div_le_div_right (by change b ≤ n at order; omega)
  have paths (y : V) (hy : y∈C) : ∃j∈B,∃i,G.Adj x i ∧ G.Adj i j ∧ G.Adj j y ∧
      w≤(A∩G.neighborFinset j).card+(G.neighborFinset y∩G.neighborFinset i).card := by
    obtain ⟨j,dj,jy⟩ := Graph189MatchedRootWidth.predecessor (j:=2) (layerC y hy)
    obtain ⟨i,xi,ij⟩ := pred j (allB j dj)
    exact ⟨j,allB j dj,i,xi,ij,jy,linear.trans
      (Graph189MatchedRootWidth.geodesic_admissible hc xi ij jy (layerC y hy) point large (high y hy)).1⟩
  have width (y : V) (hy : y∈C) : w≤(A.filter (fun a => G.dist a y=2)).card+
        (B.filter (fun j => G.Adj j y)).card := by
    obtain ⟨j,_,i,xi,ij,jy,h⟩ := paths y hy
    exact h.trans (Graph189ColumnCancel.geodesic_cost hc x i j y B allB xi ij jy (layerC y hy))
  have pick (y : V) (hy : y∈C) : ∃j∈B,G.Adj j y ∧
      w≤(A∩G.neighborFinset j).card+(B.filter (fun j => G.Adj j y)).card := by
    obtain ⟨j,jb,i,xi,ij,jy,h⟩ := paths y hy
    refine ⟨j,jb,jy,h.trans (Nat.add_le_add_left (card_le_card ?_) _)⟩
    intro u hu
    obtain ⟨yu,iu⟩ := mem_inter.mp hu
    have uy := ((G.mem_neighborFinset _ _).mp yu).symm
    apply mem_filter.mpr ⟨allB u ?_,uy⟩
    have low := hc.dist_triangle (u:=x) (v:=u) (w:=y)
    have up := hc.dist_triangle (u:=x) (v:=i) (w:=u)
    rw [dist_eq_one_iff_adj.mpr uy,layerC y hy] at low
    rw [dist_eq_one_iff_adj.mpr xi,dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp iu)] at up
    omega
  have col (j : V) (jb : j∈B) : (C.filter (fun y => G.Adj j y)).card ≤ k := by
    obtain ⟨i,xi,ij⟩ := pred j jb
    have h := Graph189ColumnCancel.column hc x j i C large xi ij layerC (cp i)
    have l := card_le_card (filter_subset (fun a => G.dist a j≤2) (G.neighborFinset x))
    rw [G.card_neighborFinset_eq_degree] at l
    omega
  have row (i : V) (hi : i∈A) : (C.filter (fun y => G.dist i y=2)).card ≤ k := by
    have h := Graph189ColumnCancel.row_bound hc x i B C ((G.mem_neighborFinset _ _).mp hi) (top i) layerB layerC (cp i)
    omega
  have sum := Graph189RootDegreeSavings.budget hc x B C top large layerB pred layerC cp width
  have extra := Graph189RootDegreeSavings.charge hc x B C top cp layerC high allB pick col row fit (floor.trans_le order)
  have cmp := Nat.mul_le_mul_right B.card spend
  rw [hx] at cmp
  change m*B.card≤(G.degree x-k)*B.card at cmp
  let D := ∑a∈A,(G.degree x-G.degree a)
  change w*C.card+(G.degree x-k)*B.card+D ≤ k*G.degree x at sum
  change m*t*C.card ≤ k*(m*B.card+D) at extra
  have balance : w*C.card+(m*B.card+D) ≤ k*G.degree x := by omega
  have paid := Nat.mul_le_mul_left k balance
  have layer := Graph189HighThirdLayer.card_highThird_at_max hc cap x hx.symm
  have L : b-G.maxDegree-k-2 ≤ C.card := (show b-G.maxDegree-k-2 ≤ n-G.maxDegree-k-2 by dsimp [n]; omega).trans layer
  apply (Nat.mul_le_mul_left (k*w+m*t) L).trans
  rw [hx]
  change (k*w+m*t)*C.card ≤ k*(k*G.degree x)
  nlinarith only [paid,extra]
end Graph189PaidRootWidth
end
-- Source module Graph189LargeFour
section
open SimpleGraph Finset
namespace Graph189LargeFour
private def test (b k e : ℕ) : Bool :=
  let w := Graph189RootWidth.width b k (k+e)
  let L := b-(k+e)-k-2
  let t := (b-2*k+k)/(k+1)
  let m := min e (w+1-t)
  decide (w*L ≤ k*(k+e) ∧ (w-k)*L ≤ k*k ∧ b≤3*k+1+(k-2)*e ∧ (w-k)*L ≤ k*(2*k-e-1) ∧
    (m+t ≤ w+1 → 2*k+(k+1)*(t-1) < b → (k*w+m*t)*L ≤ k*(k*(k+e))))
private def clearAt (b k : ℕ) : Bool :=
  (List.range (2*k+1-(if 5*k+2 < b then 3 else 0))).all fun e => !(test b k e)
private def base4 (k : ℕ) := 6*k-(if 24 ≤ k then 19 else 20)
private def base5 (k : ℕ) := 7*k-31
private def base6 (k : ℕ) := 7*k-29
private theorem checked :
    ([15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30].all fun k => clearAt (base4 k) k)=true ∧
    ([15,16,17].all fun k => clearAt (base5 k) k)=true ∧
    ([14,15,16,17].all fun k => clearAt (base6 k) k)=true := by decide
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
private theorem exclude (hc : G.Connected)
    (cap : (univ.image (distEven G)).max' (by simp)≤1+G.secondSmallestDegree)
    (bad : ¬∃ a b,∃p : G.Walk a b,p.IsHamiltonian)
    {b : ℕ} (ord : b ≤ Fintype.card V) (hk : 3 ≤ G.secondSmallestDegree)
    (table : clearAt b G.secondSmallestDegree=true) : False := by
  let k := G.secondSmallestDegree
  let e := G.maxDegree-k
  have fit := Graph189MatchedFloor.necessary hc cap bad ord hk
  change Graph189MatchedFloor.Fits b k e at fit
  obtain ⟨first,second,ore,_⟩ := fit
  have w := (Graph189MatchedRootWidth.width_admissible b k (k+e)).1
  have v := (Nat.mul_le_mul_right (b-(k+e)-k-2) w).trans first
  have v' := (Nat.mul_le_mul_right (b-(k+e)-k-2) (Nat.sub_le_sub_right w k)).trans second
  have oreN : b≤3*k+1+(k-2)*e := by
    have h : ((k-2:ℕ):ℤ)=(k:ℤ)-2 := by change 3 ≤ k at hk; omega
    exact_mod_cast (show (b:ℤ)≤3*(k:ℤ)+1+((k-2:ℕ):ℤ)*(e:ℤ) by rwa [h])
  have ke : k+e=G.maxDegree := by
    have low : k ≤ G.maxDegree := by
      obtain ⟨a,z,ne⟩ := exists_pair_ne V
      rcases OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) a z ne with h|h
      · exact h.trans (G.degree_le_maxDegree a)
      · exact h.trans (G.degree_le_maxDegree z)
    dsimp [e]; omega
  let W := Graph189RootWidth.width b k (k+e)
  let t := (b-2*k+k)/(k+1)
  let m := min e (W+1-t)
  have paid (fit : m+t ≤ W+1) (floor : 2*k+(k+1)*(t-1) < b) :
      (k*W+m*t)*(b-(k+e)-k-2) ≤ k*(k*(k+e)) := by
    have result := Graph189PaidRootWidth.bound hc cap ord (w:=W) (by dsimp [W]; rw [ke])
      fit (min_le_left e _) floor
    rw [ke]
    exact result
  have limit := Graph189MatchedFloor.column hc cap ord
  change (Graph189RootWidth.width b k G.maxDegree-k)*(b-G.maxDegree-k-2) ≤ k*(2*k-e-1) at limit
  have testYes : test b k e=true := decide_eq_true ⟨v,v',oreN,by rwa [ke],paid⟩
  have lim := Graph189DegreeCeiling.maxDegree_le_three_mul_secondSmallestDegree hc
    (fun v => (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap)
  have idx : e<2*k+1-(if 5*k+2 < b then 3 else 0) := by
    dsimp only [e]
    change G.maxDegree≤3*k at lim
    split_ifs with big
    · have h := Graph189ThirdLayerDegreeCeiling.max_degree hc cap (big.trans_le ord)
      change G.maxDegree+3≤3*k at h
      omega
    omega
  have no := List.all_eq_true.mp table e (List.mem_range.mpr idx)
  change (!test b k e)=true at no
  simp [testYes] at no
theorem result (hc : G.Connected) (point : ∀v, G.distEven v≤1+G.secondSmallestDegree) (lo : 22 ≤ G.secondSmallestDegree) (conn : G.vertexConnectivity=4) (floor : (6*G.secondSmallestDegree ≤ Fintype.card V+20 ∧ (24 ≤ G.secondSmallestDegree → 6*G.secondSmallestDegree ≤ Fintype.card V+19))) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  have cap := max'_le (univ.image (distEven G)) (by simp) (1+G.secondSmallestDegree) (fun v hv => by obtain ⟨x,_,rfl⟩ := mem_image.mp hv; exact point x)
  by_contra bad
  by_cases hi : 31 ≤ G.secondSmallestDegree
  · have deletion (z : V) : (G.induce {v : V | v≠z}).Connected := by
      rw [show {v : V | v≠z}={v : V | v∉({z} : Finset V)} by ext; simp]
      exact Graph189CutSides.connected_after_smaller_deletion ({z} : Finset V) (by simp [conn])
    apply Graph189FourCut.exclude_extended hc point deletion conn
    have lower := floor.2 (by omega)
    by_cases big : 33 ≤ G.secondSmallestDegree
    · exact Or.inl (Or.inr ⟨by exact_mod_cast big,by omega⟩)
    exact Or.inr ⟨hi,by omega,lower,Graph189FourDegreeWidth.max_degree hc cap bad hi (by omega) lower⟩
  let k := G.secondSmallestDegree
  have lower : base4 k ≤ Fintype.card V := by dsimp only [k]; unfold base4; split_ifs with h <;> grind
  apply exclude hc cap bad lower (by omega)
  apply List.all_eq_true.mp checked.1 k
  change 22 ≤ k at lo
  change ¬31 ≤ k at hi
  simp; omega
end Graph189LargeFour
end
theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1_H4_R1_H4_R1.H3 := by
  intro V _ _ _ G _ hc point hk conn floor
  exact Graph189LargeFour.result hc point hk conn floor
