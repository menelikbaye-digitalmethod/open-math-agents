import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R1
import Mathlib

/-!
# Seven disjoint radius pairs or a short odd polygon of centers

Take any thirteen pairs forming radius-r triangles with a fixed anchor.
Pairs are adjacent when they meet. A bipartition of this graph gives seven
disjoint pairs. Otherwise a shortest odd closed walk is simple, and its
length is 5, 7, 9, 11, or 13. Distinct pairs have distinct circumcenters.
At two meeting pairs the translated sum of the two circumcenters recovers
their shared endpoint, so the odd cycle gives a polygon on the circle about
the anchor. This conclusion holds within every thirteen-pair subfamily
when the full link has no seven disjoint pairs.

The equal-circle chord identity and six-pair matching theorem are from
@YOHSUKE-TAKAHASHI's merged reduction #19543. Removing the at most three
pairs that meet one chosen pair extends the matching threshold to sixteen.
-/

namespace RadiusLinks
open Finset SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

theorem tour_of_walk {x : V} (w : G.Walk x x) : (∃ p : ℕ → V, p w.length = p 0 ∧ ∀ t < w.length, G.Adj (p t) (p (t+1))) :=
  ⟨w.getVert,w.getVert_length.trans w.getVert_zero.symm,fun _ h => w.adj_getVert_succ h⟩

private theorem split_tour {n i j : ℕ} {p : ℕ → V} (closed : p n = p 0)
    (adj : ∀ k < n, G.Adj (p k) (p (k+1))) (ij : i<j) (jn : j<n) (rep : p i=p j) :
    (∃ p : ℕ → V, p (j-i) = p 0 ∧ ∀ t < (j-i), G.Adj (p t) (p (t+1))) ∧
    (∃ p : ℕ → V, p (n-(j-i)) = p 0 ∧ ∀ t < (n-(j-i)), G.Adj (p t) (p (t+1))) := by
  constructor
  · refine ⟨fun k => p (i+k),?_,?_⟩
    · simpa [show i+(j-i)=j by omega] using rep.symm
    · intro k hk
      exact adj (i+k) (by omega)
  · let q (k : ℕ) := if k ≤ i then p k else p (k+(j-i))
    refine ⟨q,?_,?_⟩
    · simp [q, show ¬n-(j-i) ≤ i by omega,show n-(j-i)+(j-i)=n by omega,closed]
    · intro k hk
      rcases lt_trichotomy k i with lt|eq|gt
      · simpa [q,lt.le,show k+1 ≤ i by omega] using adj k (by omega)
      · subst k
        simpa [q,show ¬ i+1 ≤ i by omega,show i+1+(j-i)=j+1 by omega,rep] using adj j jn
      · simpa [q,show ¬k ≤ i by omega,show ¬k+1 ≤ i by omega,
          show k+1+(j-i)=k+(j-i)+1 by omega] using adj (k+(j-i)) (by omega)

theorem simple_odd_tour (any : ∃ n, Odd n ∧ (∃ p : ℕ → V, p n = p 0 ∧ ∀ t < n, G.Adj (p t) (p (t+1)))) :
    ∃ n, Odd n ∧ ∃ p : ℕ → V, p n = p 0 ∧
    (∀ i<n, G.Adj (p i) (p (i+1))) ∧ Function.Injective (fun i : Fin n => p i) := by
  classical
  let n := Nat.find any
  obtain ⟨odd,p,close,adj⟩ := Nat.find_spec any
  have min {k : ℕ} (lt : k<n) (odd' : Odd k) (walk : (∃ p : ℕ → V, p k = p 0 ∧ ∀ t < k, G.Adj (p t) (p (t+1)))) : False :=
    (Nat.find_min any lt) ⟨odd',walk⟩
  have unique {i j : ℕ} (ij : i<j) (jn : j<n) : p i ≠ p j := by
    intro rep
    obtain ⟨u,v⟩ := split_tour G close adj ij jn rep
    change Odd n at odd
    by_cases first : Odd (j-i)
    · exact min (by omega) first u
    · apply min (k := n-(j-i)) (by omega) _ v
      rw [Nat.odd_iff] at *
      omega
  refine ⟨n,odd,p,close,adj,?_⟩
  intro i j eq
  rcases lt_trichotomy i.val j.val with lt|e|gt
  · exact False.elim (unique lt j.isLt eq)
  · exact Fin.ext e
  · exact False.elim (unique gt i.isLt eq.symm)

private theorem parity_coloring (no : ¬ ∃ n, Odd n ∧ (∃ p : ℕ → V, p n = p 0 ∧ ∀ t < n, G.Adj (p t) (p (t+1)))) :
    ∃ c : V → Prop, ∀ ⦃x y⦄, G.Adj x y → ¬ (c x ↔ c y) := by
  classical
  let root (v : V) := (G.connectedComponentMk v).out
  have reach (v : V) : G.Reachable (root v) v :=
    SimpleGraph.ConnectedComponent.exact (G.connectedComponentMk v).out_eq
  let c (v : V) := G.dist (root v) v % 2 = 0
  refine ⟨c,?_⟩
  intro x y xy eq
  have same : root x = root y := congrArg (fun C : G.ConnectedComponent => C.out)
    (SimpleGraph.ConnectedComponent.sound xy.reachable)
  obtain ⟨p,hp⟩ := (reach x).exists_walk_length_eq_dist
  have ry : G.Reachable (root x) y := same ▸ reach y
  obtain ⟨q,hq⟩ := ry.exists_walk_length_eq_dist
  let w := p.append (SimpleGraph.Walk.cons xy q.reverse)
  apply no
  refine ⟨w.length,?_,tour_of_walk G w⟩
  simp only [w,SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
    SimpleGraph.Walk.length_reverse,hp,hq,Nat.odd_iff]
  change (G.dist (root x) x % 2 = 0 ↔ G.dist (root y) y % 2 = 0) at eq
  rw [←same] at eq
  omega

theorem independent_or_polygon [Fintype V] (card : Fintype.card V = 13)
    (free : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z) :
    (∃ A : Finset V, A.card = 7 ∧ (A : Set V).Pairwise (fun x y => ¬ G.Adj x y)) ∨
    (∃ n, 5≤n ∧ n≤13 ∧ Odd n ∧ ∃ p : ℕ → V, p n = p 0 ∧
      (∀ i<n, G.Adj (p i) (p (i+1))) ∧ Function.Injective (fun i : Fin n => p i)) := by
  classical
  by_cases any : ∃ n, Odd n ∧ (∃ p : ℕ → V, p n = p 0 ∧ ∀ t < n, G.Adj (p t) (p (t+1)))
  · right
    obtain ⟨n,odd,p,closed,adj,inj⟩ := simple_odd_tour G any
    have upper := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_fin,card] at upper
    refine ⟨n,?_,upper,odd,p,closed,adj,inj⟩
    by_contra small
    have alt : n=1 ∨ n=3 := by rw [Nat.odd_iff] at odd; omega
    rcases alt with rfl|rfl
    · exact (adj 0 (by decide)).ne closed.symm
    · have last := adj 2 (by decide)
      rw [show 2+1=3 by decide,closed] at last
      exact free _ _ _ (adj 0 (by decide)) (adj 1 (by decide)) last.symm
  · left
    obtain ⟨c,hc⟩ := parity_coloring G any
    let P := univ.filter c
    let N := univ.filter (fun x => ¬c x)
    have total : P.card+N.card=13 := (card_filter_add_card_filter_not (s := univ) c).trans (by simpa using card)
    have one {U : Finset V} (size : 7≤U.card) (same : ∀ x∈U, ∀ y∈U, c x ↔ c y) :
        ∃ A : Finset V, A.card = 7 ∧ (A : Set V).Pairwise fun x y => ¬ G.Adj x y := by
      obtain ⟨A,sub,eq⟩ := exists_subset_card_eq size
      exact ⟨A,eq,fun x hx y hy _ edge => hc edge (same x (sub hx) y (sub hy))⟩
    by_cases hp : 7≤P.card
    · exact one hp (fun _ hx _ hy => iff_of_true (mem_filter.mp hx).2 (mem_filter.mp hy).2)
    · exact one (U := N) (by omega) (fun _ hx _ hy => iff_of_false (mem_filter.mp hx).2 (mem_filter.mp hy).2)
end RadiusLinks

namespace RadiusLinks
open Erdos827 EuclideanGeometry Finset
open scoped Classical
noncomputable section

variable {X : Finset ℝ²} {a : ℝ²} {r : ℝ} {F : Finset (Finset ℝ²)}
  (data : ∀ {e}, e ∈ F → e ⊆ X.erase a ∧ e.card = 2)
  (center : F → ℝ²)
  (on_center : ∀ (e : F) {p : ℝ²}, p ∈ insert a e.val → dist p (center e) = r)

include data center on_center in
private theorem center_injective (gp : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X) :
    Function.Injective center := by
  classical
  intro e f eqC
  by_contra ne
  have es := data e.property
  have fs := data f.property
  have big : 3 ≤ (e.val ∪ f.val).card := by
    by_contra! small
    have eqE := eq_of_subset_of_card_le (Finset.subset_union_left (s₂ := f.val) (s₁ := e.val))
      (by rw [es.2]; omega)
    have eqF := eq_of_subset_of_card_le (Finset.subset_union_right (s₂ := f.val) (s₁ := e.val))
      (by rw [fs.2]; omega)
    exact ne (Subtype.ext (eqE.trans eqF.symm))
  obtain ⟨U,sub,three⟩ := exists_subset_card_eq big
  have subX := sub.trans (union_subset es.1 fs.1)
  have notA : a ∉ U := fun mem => notMem_erase a X (subX mem)
  apply gp.2 (insert a U : Finset ℝ²) (insert_subset ha (subX.trans (erase_subset ..)))
  · simp [notA,three]
  · refine ⟨center e,r,?_⟩
    intro p hp
    change p ∈ insert a U at hp
    change dist p (center e) = r
    obtain h|h := mem_insert.mp hp
    · subst p
      exact on_center e (mem_insert_self a e.val)
    · obtain h|h := mem_union.mp (sub h)
      · exact on_center e (mem_insert_of_mem h)
      · rw [eqC]
        exact on_center f (mem_insert_of_mem h)

include data center on_center in
private theorem common_sum (gp : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X) {e f : F} (ef : e ≠ f)
    {b : ℝ²} (be : b ∈ e.val) (bf : b ∈ f.val) :
    a+b = center e + center f := by
  have ba := (mem_erase.mp ((data e.property).1 be)).1
  exact Erdos827Fan.chord_sum ba.symm ((center_injective data center on_center gp ha).ne ef)
    (on_center e (mem_insert_self ..)) (on_center f (mem_insert_self ..))
    (on_center e (mem_insert_of_mem be)) (on_center f (mem_insert_of_mem bf))

include data center on_center in
private theorem conflict_triangle_free (gp : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X)
    (free : ∀ b c d : ℝ², b ≠ c → b ≠ d → c ≠ d →
      {b,c} ∈ F → {b,d} ∈ F → {c,d} ∉ F) :
    ∀ e f g : F, (e ≠ f ∧ ¬ Disjoint e.val f.val) →
      (f ≠ g ∧ ¬ Disjoint f.val g.val) → ¬ (e ≠ g ∧ ¬ Disjoint e.val g.val) := by
  intro e f g ef fg eg
  obtain ⟨x,xe,xf⟩ := Finset.not_disjoint_iff.mp ef.2
  obtain ⟨y,ye,yg⟩ := Finset.not_disjoint_iff.mp eg.2
  obtain ⟨z,zf,zg⟩ := Finset.not_disjoint_iff.mp fg.2
  have no {t : ℝ²} (te : t ∈ e.val) (tf : t ∈ f.val) (tg : t ∈ g.val) : False := by
    have one := common_sum data center on_center gp ha ef.1 te tf
    have two := common_sum data center on_center gp ha eg.1 te tg
    exact fg.1 ((center_injective data center on_center gp ha) (add_left_cancel (one.symm.trans two)))
  have xy : x ≠ y := fun h => no ye (h ▸ xf) yg
  have xz : x ≠ z := fun h => no (h ▸ xe) zf zg
  have yz : y ≠ z := fun h => no (h ▸ ye) zf zg
  have pair (B : F) {u v : ℝ²} (uv : u≠v) (uB : u∈B.val) (vB : v∈B.val) :
      ({u,v} : Finset ℝ²) ∈ F := by
    have eq : ({u,v} : Finset ℝ²) = B.val := eq_of_subset_of_card_le
      (insert_subset uB (singleton_subset_iff.mpr vB)) (by rw [card_pair uv,(data B.property).2])
    exact eq.symm ▸ B.property
  exact free x y z xy xz yz (pair e xy xe ye) (pair f xz xf zf) (pair g yz yg zg)

include data center on_center in
theorem matching_or_polygon (gp : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X)
    (free : ∀ b c d : ℝ², b ≠ c → b ≠ d → c ≠ d →
      {b,c} ∈ F → {b,d} ∈ F → {c,d} ∉ F)
    {S : Finset (Finset ℝ²)} (sub : S ⊆ F) (card : S.card=13) :
    (∃ M ⊆ S, M.card = 7 ∧ (M : Set (Finset ℝ²)).Pairwise Disjoint) ∨
    (∃ n, 5 ≤ n ∧ n ≤ 13 ∧ Odd n ∧ ∃ c : ℕ → ℝ², c n = c 0 ∧
      Function.Injective (fun i : Fin n => c i) ∧ (∀ i < n, dist a (c i) = r) ∧
      (∀ i < n, c i + c (i+1) - a ∈ X.erase a) ∧
      ∀ i < n, ∃ B ∈ S, ∀ p ∈ insert a B, dist p (c i) = r) := by
  classical
  let G : SimpleGraph S := {
    Adj e f := e ≠ f ∧ ¬ Disjoint e.val f.val
    symm.symm _ _ h := ⟨h.1.symm, fun dis => h.2 dis.symm⟩
    loopless.irrefl _ h := h.1 rfl }
  let incl (e : S) : F := ⟨e.val,sub e.property⟩
  have ii : Function.Injective incl := fun _ _ h => Subtype.ext (congrArg (fun t : F => t.val) h)
  have mapAdj {u v : S} (h : G.Adj u v) :
      incl u ≠ incl v ∧ ¬ Disjoint (incl u).val (incl v).val := ⟨ii.ne h.1,h.2⟩
  have tri : ∀ u v w, G.Adj u v → G.Adj v w → ¬ G.Adj u w :=
    fun _ _ _ h k l => conflict_triangle_free data center on_center gp ha free _ _ _ (mapAdj h) (mapAdj k) (mapAdj l)
  obtain big | ring := independent_or_polygon G (by simpa using card) tri
  · left
    obtain ⟨A,sz,ind⟩ := big
    refine ⟨A.image Subtype.val,?_,by rw [card_image_of_injective _ Subtype.val_injective,sz],?_⟩
    · intro e he
      obtain ⟨x,_,rfl⟩ := mem_image.mp he
      exact x.property
    · intro e he f hf ef
      obtain ⟨u,hu,rfl⟩ := mem_image.mp he
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
      have ne : u≠v := fun h => ef (congrArg Subtype.val h)
      by_contra dis
      exact ind hu hv ne ⟨ne,dis⟩
  · right
    obtain ⟨n,low,hi,odd,p,closed,along,inj⟩ := ring
    let c (i : ℕ) := center (incl (p i))
    refine ⟨n,low,hi,odd,c,congrArg (fun u => center (incl u)) closed,
      ((center_injective data center on_center gp ha).comp ii).comp inj,fun i _ => on_center (incl (p i)) (mem_insert_self ..),?_,?_⟩
    · intro i hi'
      have adj := mapAdj (along i hi')
      obtain ⟨b,be,bf⟩ := Finset.not_disjoint_iff.mp adj.2
      have sum := common_sum data center on_center gp ha adj.1 be bf
      have eq : c i + c (i+1) - a = b := by change center _ + center _ - a = b; rw [←sum]; abel
      rw [eq]
      exact (data (incl (p i)).property).1 be
    · exact fun i _ => ⟨(p i).val,(p i).property,fun _ h => on_center (incl (p i)) h⟩

include data center on_center in
private theorem degree_bound (gp : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X) (b : ℝ²) :
    (F.filter (b ∈ ·)).card ≤ 2 := by
  classical
  by_contra! three
  obtain ⟨e,f,g,he,hf,hg,ef,eg,fg⟩ := Finset.two_lt_card_iff.mp three
  obtain ⟨eF,be⟩ := mem_filter.mp he
  obtain ⟨fF,bf⟩ := mem_filter.mp hf
  obtain ⟨gF,bg⟩ := mem_filter.mp hg
  let E : F := ⟨e,eF⟩
  let B : F := ⟨f,fF⟩
  let K : F := ⟨g,gF⟩
  have one := common_sum data center on_center gp ha (e := E) (f := B) (fun h => ef (congrArg Subtype.val h)) be bf
  have two := common_sum data center on_center gp ha (e := E) (f := K) (fun h => eg (congrArg Subtype.val h)) be bg
  exact fg (congrArg Subtype.val ((center_injective data center on_center gp ha) (add_left_cancel (one.symm.trans two))))

/-- Removing all pairs meeting one pair loses at most three pairs, since
the two endpoints have degree at most two and the selected pair meets both. -/
private theorem near_bound {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (deg : ∀ x, (F.filter (x∈·)).card ≤ 2) {e : Finset α} (he : e∈F) (card : e.card=2) :
    (F.filter (fun f => ¬ Disjoint e f)).card ≤ 3 := by
  obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp card
  let A := F.filter (x∈·)
  let B := F.filter (y∈·)
  have sub : F.filter (fun f => ¬ Disjoint {x,y} f) ⊆ A ∪ B := by
    intro f hf
    obtain ⟨fF,overlap⟩ := mem_filter.mp hf
    obtain ⟨z,hz,zf⟩ := not_disjoint_iff.mp overlap
    rcases (show z=x ∨ z=y by simpa using hz) with rfl|rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨fF,zf⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨fF,zf⟩)
  have h : ({x,y} : Finset α) ∈ A ∩ B := mem_inter.mpr
    ⟨mem_filter.mpr ⟨he,by simp⟩,mem_filter.mpr ⟨he,by simp⟩⟩
  have non := card_pos.mpr ⟨_,h⟩
  have union := card_union_add_card_inter A B
  have xdeg : A.card ≤ 2 := deg x
  have ydeg : B.card ≤ 2 := deg y
  exact (card_le_card sub).trans (by omega)

include data center on_center in
theorem seven_of_sixteen (gp : InGeneralPosition (X : Set ℝ²))
    (ha : a ∈ X)
    (free : ∀ b c d : ℝ², b ≠ c → b ≠ d → c ≠ d →
      {b,c} ∈ F → {b,d} ∈ F → {c,d} ∉ F)
    (rich : 16 ≤ F.card) : (∃ M ⊆ F, M.card = 7 ∧ (M : Set (Finset ℝ²)).Pairwise Disjoint) := by
  classical
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < F.card by omega)
  let N := F.filter (fun f => ¬ Disjoint e f)
  let H := F \ N
  have Hsub : H ⊆ F := sdiff_subset
  have near : N.card ≤ 3 := near_bound F (degree_bound data center on_center gp ha) he (data he).2
  have many : 13 ≤ H.card := by
    change 13 ≤ (F \ N).card
    rw [card_sdiff_of_subset (show N⊆F from filter_subset ..)]
    change 16 ≤ F.card at rich
    omega
  obtain ⟨M,sub,sz,ind⟩ := Erdos827Fan.matching_pairs 3 H (by omega)
    (fun _ h => (data (Hsub h)).2)
    (fun x => (card_le_card (filter_subset_filter _ Hsub)).trans (degree_bound data center on_center gp ha x))
    (by
      intro u hu v hv w hw uv uw vw touchV touchW
      by_contra touch
      let U : F := ⟨u,Hsub hu⟩
      let V : F := ⟨v,Hsub hv⟩
      let W : F := ⟨w,Hsub hw⟩
      exact conflict_triangle_free data center on_center gp ha free V U W
        ⟨fun h => uv (congrArg Subtype.val h.symm),fun dis => touchV dis.symm⟩
        ⟨fun h => uw (congrArg Subtype.val h),touchW⟩
        ⟨fun h => vw (congrArg Subtype.val h),touch⟩)
  have away {f : Finset ℝ²} (mem : f∈M) : Disjoint e f := by
    obtain ⟨hF,hN⟩ := mem_sdiff.mp (sub mem)
    simpa [N,hF] using hN
  have en : e∉M := fun h => (card_pos.mp (by rw [(data he).2]; decide)).ne_empty
    ((disjoint_self_iff_empty e).mp (away h))
  refine ⟨insert e M,insert_subset he (sub.trans Hsub),by rw [card_insert_of_notMem en,sz],?_⟩
  intro u hu v hv ne
  simp only [coe_insert,Set.mem_insert_iff,mem_coe] at hu hv
  rcases hu with rfl|hu <;> rcases hv with rfl|hv
  all_goals first | exact (ne rfl).elim | exact away hv | exact (away hu).symm | exact ind hu hv ne

end
end RadiusLinks

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R1_H2_R1
open Erdos827 EuclideanGeometry Finset RadiusLinks
open scoped Classical

/-- The dense triangle-free link contains seven disjoint pairs, marking fourteen
distinct points besides its anchor. -/
def H1 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  ∀ a ∈ X, ∀ r : ℝ,
  let F := ((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)
  13 ≤ F.card →
  (∀ b c d : ℝ², b ≠ c → b ≠ d → c ≠ d →
    {b,c} ∈ F → {b,d} ∈ F → {c,d} ∉ F) →
  (∃ M ⊆ F, M.card = 7 ∧ (M : Set (Finset ℝ²)).Pairwise Disjoint) → ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

/-- There are only thirteen to fifteen pairs in the radius link. Its maximum
matching has size six. Every choice of thirteen pairs contains distinct
centers of an odd polygon, all on the circle of radius r about a, whose
successive translated sums belong to the point set. -/
def H2 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  ∀ a ∈ X, ∀ r : ℝ,
  let F := ((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)
  13 ≤ F.card → F.card ≤ 15 →
  (∀ b c d : ℝ², b ≠ c → b ≠ d → c ≠ d →
    {b,c} ∈ F → {b,d} ∈ F → {c,d} ∉ F) →
  (∃ M ⊆ F, M.card = 6 ∧ (M : Set (Finset ℝ²)).Pairwise Disjoint) →
  ¬ (∃ M ⊆ F, M.card = 7 ∧ (M : Set (Finset ℝ²)).Pairwise Disjoint) →
  (∀ S ⊆ F, S.card = 13 → (∃ n, 5 ≤ n ∧ n ≤ 13 ∧ Odd n ∧ ∃ c : ℕ → ℝ², c n = c 0 ∧
      Function.Injective (fun i : Fin n => c i) ∧ (∀ i < n, dist a (c i) = r) ∧
      (∀ i < n, c i + c (i+1) - a ∈ X.erase a) ∧
      ∀ i < n, ∃ B ∈ S, ∀ p ∈ insert a B, dist p (c i) = r)) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

theorem main : H1 → H2 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R1.H2 := by
  intro seven short X size gp a ha r F rich free M sub six ind
  classical
  have data {e : Finset ℝ²} (h : e ∈ F) : e ⊆ X.erase a ∧ e.card = 2 :=
    mem_powersetCard.mp (mem_filter.mp h).1
  let center (e : F) : ℝ² := (mem_filter.mp e.property).2.choose
  have on_center (e : F) {p : ℝ²} (hp : p ∈ insert a e.val) : dist p (center e) = r :=
    (mem_filter.mp e.property).2.choose_spec p hp
  by_cases existsSeven : (∃ M ⊆ F, M.card = 7 ∧ (M : Set (Finset ℝ²)).Pairwise Disjoint)
  · exact seven X size gp a ha r rich free existsSeven
  · have bound : F.card ≤ 15 := by
      by_contra! large
      exact existsSeven (seven_of_sixteen data center on_center gp ha free large)
    refine short X size gp a ha r rich bound free ⟨M,sub,six,ind⟩ existsSeven ?_
    intro S subS card
    rcases matching_or_polygon data center on_center gp ha free subS card with ⟨K,subK,sz,dis⟩|geometry
    · exact (existsSeven ⟨K,subK.trans subS,sz,dis⟩).elim
    · exact geometry

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R1_H2_R1
