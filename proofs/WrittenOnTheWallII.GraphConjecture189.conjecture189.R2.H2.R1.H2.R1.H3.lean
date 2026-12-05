import OMAReductions.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1
-- Written on the Wall II, Graph 189. Integration by @ali-hamdan-007.
-- R2 by @carl2sheriff, with R1 path and metric arguments by
-- @computerfreak97 (PR 2971) and philipsaint's Dirac formalization.
-- Sources and credits are in github.com/ali-hamdan-007/open-math-agents,
-- research/parallel-lean-results, research/graph189/full/direct/continuation.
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
def width (n k d : ℕ) : ℕ := (2*n+k*d-(4*k+k*k)+k)/(k+1)
variable [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj]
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
instance (b k e : ℕ) : Decidable (Fits b k e) := by unfold Fits; infer_instance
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
-- Source module Graph189LastCliqueOrders
section
open Finset SimpleGraph
namespace Graph189LastCliqueOrders
private def possible (k e : ℕ) : Bool :=
  let b := 5*k-4
  let w := Graph189RootWidth.width b k (k+e)
  let L := b-(k+e)-k-2
  let t := (b-2*k+k)/(k+1)
  let m := min e (w+1-t)
  decide (Graph189MatchedFloor.Fits b k e ∧ (w-k)*L ≤ k*(2*k-e-1) ∧
    (m+t ≤ w+1 → 2*k+(k+1)*(t-1) < b → (k*w+m*t)*L ≤ k*(k*(k+e))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem table : (List.range 15).all (fun j =>
    let k := 7+j
    (List.range (2*k+1)).all (fun e => !possible k e))=true := by decide
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem traceable (hc : G.Connected)
    (cap : (univ.image (distEven G)).max' (by simp)≤1+G.secondSmallestDegree)
    (lo : 7 ≤ G.secondSmallestDegree) (hi : G.secondSmallestDegree≤21)
    (floor : 5*G.secondSmallestDegree-4 ≤ Fintype.card V) :
    ∃a b,∃p : G.Walk a b,p.IsHamiltonian := by
  by_contra bad
  let k := G.secondSmallestDegree
  let d := G.maxDegree
  let e := d-k
  let b := 5*k-4
  have dk : k ≤ d := by
    obtain ⟨v,z,vz⟩ := exists_pair_ne V
    rcases OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R1.degree_pair (G:=G) v z vz with h|h
    · exact h.trans (G.degree_le_maxDegree _)
    · exact h.trans (G.degree_le_maxDegree _)
  have ke : k+e=d := by dsimp [e]; omega
  have lim := Graph189DegreeCeiling.maxDegree_le_three_mul_secondSmallestDegree hc
    (fun v => (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap)
  change d≤3*k at lim
  change 7 ≤ k at lo
  change k≤21 at hi
  have row := List.all_eq_true.mp table (k-7) (List.mem_range.mpr (by omega))
  rw [show 7+(k-7)=k by omega] at row
  have no := List.all_eq_true.mp row e (List.mem_range.mpr (by dsimp [e]; omega))
  have fit := Graph189MatchedFloor.necessary hc cap bad floor (by omega : 3 ≤ k)
  have col := Graph189MatchedFloor.column hc cap floor
  let w := Graph189RootWidth.width b k (k+e)
  let t := (b-2*k+k)/(k+1)
  let m := min e (w+1-t)
  have paid (size : m+t ≤ w+1) (count : 2*k+(k+1)*(t-1) < b) :
      (k*w+m*t)*(b-(k+e)-k-2) ≤ k*(k*(k+e)) := by
    have h := Graph189PaidRootWidth.bound hc cap floor (w:=w) (by dsimp [w]; rw [ke])
      size (min_le_left e _) count
    rw [ke]
    exact h
  have column : (w-k)*(b-(k+e)-k-2) ≤ k*(2*k-e-1) := by
    dsimp only [w]; rw [ke]; exact col
  have yes : possible k e=true := decide_eq_true ⟨fit,column,paid⟩
  simp [yes] at no
end Graph189LastCliqueOrders
end

theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R1_H2_R1.H3 := by
  intro V _ _ _ G _ connected point low high order
  have cap : (Finset.univ.image (SimpleGraph.distEven G)).max' (by simp) ≤ 1 + G.secondSmallestDegree := by
    apply Finset.max'_le
    intro value mem
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp mem
    exact point x
  exact Graph189LastCliqueOrders.traceable connected cap low high order
