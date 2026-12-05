import OMAStatements.S_oeis_a335753
import Mathlib

/-!
A minimum connected grid subset containing four terminals has at most
one edge beyond a spanning tree. Counting deleted grid edges bounds its
size. Cutting the longest of four gaps in a closed covering walk then
gives the requested tour.
-/

open scoped BigOperators
open Finset SimpleGraph

namespace A335753

abbrev Cell (n : ℕ) := Fin n × Fin n

abbrev grid (n : ℕ) : SimpleGraph (Cell n) :=
  (SimpleGraph.pathGraph n).boxProd (SimpleGraph.pathGraph n)

instance pathAdjDecidable (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun _ _ => decidable_of_iff _ SimpleGraph.pathGraph_adj.symm

instance gridBoundAdjDecidable (n : ℕ) : DecidableRel (grid n).Adj := fun _ _ =>
  decidable_of_iff _ SimpleGraph.boxProd_adj.symm

def boundary (n : ℕ) : Finset (Cell n) :=
  Finset.univ.filter fun p =>
    p.1.val = 0 ∨ p.1.val + 1 = n ∨ p.2.val = 0 ∨ p.2.val + 1 = n

private theorem card_val_filter (n k : ℕ) :
    (Finset.univ.filter (fun v : Fin n => v.val = k)).card = if k < n then 1 else 0 := by
  split_ifs with hk
  · have he : (Finset.univ.filter (fun v : Fin n => v.val = k)) = {⟨k, hk⟩} := by
      ext v
      simp [Fin.ext_iff]
    rw [he, Finset.card_singleton]
  · have he : (Finset.univ.filter (fun v : Fin n => v.val = k)) = ∅ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun hv => hk (hv ▸ v.isLt)
    rw [he, Finset.card_empty]

private theorem path_degree (n : ℕ) (v : Fin n) :
    (pathGraph n).degree v = (if v.val = 0 then 0 else 1) + (if v.val + 1 = n then 0 else 1) := by
  let left := Finset.univ.filter (fun u : Fin n => u.val + 1 = v.val)
  let right := Finset.univ.filter (fun u : Fin n => v.val + 1 = u.val)
  have hdisj : Disjoint left right := by
    rw [Finset.disjoint_left]
    intro u hl hr
    simp only [left, right, Finset.mem_filter, Finset.mem_univ, true_and] at hl hr
    omega
  have hnb : (pathGraph n).neighborFinset v = left ∪ right := by
    ext u
    simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_union, left, right,
      Finset.mem_filter, Finset.mem_univ, true_and, or_comm]
  have hl : left.card = if v.val = 0 then 0 else 1 := by
    split_ifs with hv
    · have : left = ∅ := by
        ext u
        simp [left, hv]
      simp [this]
    · have he : left = Finset.univ.filter (fun u : Fin n => u.val = v.val - 1) := by
        ext u
        simp only [left, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [he, card_val_filter, if_pos (by omega)]
  have hr : right.card = if v.val + 1 = n then 0 else 1 := by
    have he : right = Finset.univ.filter (fun u : Fin n => u.val = v.val + 1) := by
      ext u
      simp [right, eq_comm]
    rw [he, card_val_filter]
    have hv := v.isLt
    split_ifs <;> omega
  rw [degree, hnb, Finset.card_union_of_disjoint hdisj, hl, hr]

private theorem sum_path_degrees (n : ℕ) (hn : 2 ≤ n) :
    (∑ v : Fin n, (pathGraph n).degree v) + 2 = 2 * n := by
  have hsum (v : Fin n) : (pathGraph n).degree v +
      (if v.val = 0 then 1 else 0) + (if v.val + 1 = n then 1 else 0) = 2 := by
    rw [path_degree]
    split_ifs <;> decide
  have hleft : (∑ v : Fin n, if v.val = 0 then (1 : ℕ) else 0) = 1 := by
    rw [Finset.sum_boole, card_val_filter, if_pos (by omega)]
    rfl
  have hright : (∑ v : Fin n, if v.val + 1 = n then (1 : ℕ) else 0) = 1 := by
    rw [Finset.sum_boole]
    have he : Finset.univ.filter (fun v : Fin n => v.val + 1 = n) =
        Finset.univ.filter (fun v : Fin n => v.val = n - 1) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [he, card_val_filter, if_pos (by omega)]
    rfl
  have h := Finset.sum_congr rfl (fun v (_ : v ∈ (Finset.univ : Finset (Fin n))) => hsum v)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hleft, hright] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at h
  omega

private theorem grid_degree (n : ℕ) (p : Cell n) :
    (grid n).degree p = (pathGraph n).degree p.1 + (pathGraph n).degree p.2 :=
  SimpleGraph.degree_boxProd p

private theorem grid_edge_count (n : ℕ) (hn : 2 ≤ n) :
    (grid n).edgeFinset.card + 2 * n = 2 * n ^ 2 := by
  let d := fun v : Fin n => (pathGraph n).degree v
  have hi : (∑ p : Cell n, (grid n).degree p) = ∑ x : Fin n, ∑ y : Fin n, (d x + d y) := by
    rw [Fintype.sum_prod_type]
    simp only [grid_degree, d]
  have hj : (∑ x : Fin n, ∑ y : Fin n, (d x + d y)) = n * (∑ x, d x) + n * (∑ y, d y) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.mul_sum, Nat.cast_id]
  have hd := congrArg (fun k : ℕ => n * k) (sum_path_degrees n hn)
  change n * ((∑ v, d v) + 2) = n * (2 * n) at hd
  have hinstances : (∑ p : Cell n, (grid n).degree p) =
      ∑ p : Cell n, @SimpleGraph.degree (Cell n) (grid n) p (Subtype.fintype _) := by
    apply Finset.sum_congr rfl
    intro p _
    exact congrArg (fun ft => @SimpleGraph.degree (Cell n) (grid n) p ft)
      (Subsingleton.elim _ _)
  have he : n * (∑ x, d x) + n * (∑ y, d y) = 2 * (grid n).edgeFinset.card :=
    (hi.trans hj).symm.trans (hinstances.trans (grid n).sum_degrees_eq_twice_card_edges)
  nlinarith only [hd, he]

private theorem grid_degree_boundary (n : ℕ) (p : Cell n) :
    (grid n).degree p + (if p ∈ boundary n then 1 else 0) ≤ 4 := by
  rw [grid_degree, path_degree, path_degree]
  simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> omega

theorem grid_induced_edge_bound (n : ℕ) (hn : 2 ≤ n) (S : Finset (Cell n)) :
    4 * S.card + (boundary n \ S).card ≤
      ((grid n).induce (S : Set (Cell n))).edgeFinset.card + 2 * n ^ 2 + 2 * n := by
  let G := grid n
  let R : Finset (Cell n) := Finset.univ \ S
  let lost := G.edgeFinset.filter fun e => ¬ e.toFinset ⊆ S
  have hsub : lost ⊆ R.biUnion (fun p => G.incidenceFinset p) := by
    intro e he
    obtain ⟨he, hnot⟩ := Finset.mem_filter.mp he
    have hex : ∃ p ∈ e.toFinset, p ∉ S := by
      by_contra! hh
      exact hnot (fun _ hp => hh _ hp)
    obtain ⟨p, hp, hps⟩ := hex
    exact Finset.mem_biUnion.mpr ⟨p, by simp [R, hps], by
      rw [G.incidenceFinset_eq_filter]
      exact Finset.mem_filter.mpr ⟨he, Sym2.mem_toFinset.mp hp⟩⟩
  have hle : lost.card ≤ ∑ p ∈ R, G.degree p := by
    calc
      lost.card ≤ (R.biUnion (fun p => G.incidenceFinset p)).card := Finset.card_le_card hsub
      _ ≤ ∑ p ∈ R, (G.incidenceFinset p).card := Finset.card_biUnion_le
      _ = ∑ p ∈ R, G.degree p := by simp only [G.card_incidenceFinset_eq_degree]
  have hfilter : (R.filter fun p => p ∈ boundary n) = boundary n \ S := by
    ext p
    simp [R, and_comm]
  have hdeg :
      (∑ p ∈ R, G.degree p) + (boundary n \ S).card ≤ 4 * R.card := by
    have h := Finset.sum_le_sum (fun p (_ : p ∈ R) => grid_degree_boundary n p)
    rw [Finset.sum_add_distrib, Finset.sum_boole, hfilter] at h
    simpa only [Finset.sum_const, nsmul_eq_mul, Nat.mul_comm, Nat.cast_id] using h
  have hsplit : (G.induce (S : Set (Cell n))).edgeFinset.card + lost.card =
      G.edgeFinset.card := by
    rw [← G.card_filter_edgeFinset_toFinset_subset S]
    exact Finset.card_filter_add_card_filter_not _
  have hr : R.card + S.card = n ^ 2 := by
    change (Finset.univ \ S).card + S.card = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Nat.sub_add_cancel
      (Finset.card_le_card (Finset.subset_univ S))]
    simp [pow_two]
  have he := grid_edge_count n hn
  change G.edgeFinset.card + 2 * n = 2 * n ^ 2 at he
  change 4 * S.card + (boundary n \ S).card ≤
    (G.induce (S : Set (Cell n))).edgeFinset.card + 2 * n ^ 2 + 2 * n
  omega

end A335753

namespace A335753

open SimpleGraph Finset

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

private theorem edge_leaving {s : Finset V} {u v : V} (p : G.Walk u v)
    (hu : u ∈ s) (hv : v ∉ s) : ∃ x ∈ s, ∃ y ∉ s, G.Adj x y := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons x y z h p ih =>
      by_cases hy : y ∈ s
      · exact ih hy hv
      · exact ⟨x,hu,y,hy,h⟩

private def addExcursion {r u v : V} (p : G.Walk r r) (hu : u ∈ p.support)
    (h : G.Adj u v) : G.Walk r r :=
  (p.takeUntil u hu).append ((Walk.cons h (Walk.cons h.symm Walk.nil)).append (p.dropUntil u hu))

private theorem support_addExcursion {r u v : V} (p : G.Walk r r) (hu : u ∈ p.support)
    (h : G.Adj u v) : (addExcursion p hu h).support.toFinset = insert v p.support.toFinset := by
  have he (x : V) : x ∈ p.support ↔ x ∈ (p.takeUntil u hu).support ∨ x ∈ (p.dropUntil u hu).support := by
    conv_lhs => rw [← p.take_spec hu]
    exact Walk.mem_support_append_iff _ _
  ext x
  simp only [addExcursion, List.mem_toFinset, mem_insert, Walk.mem_support_append_iff,
    Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
  rw [he]
  have hu' : u ∈ (p.takeUntil u hu).support := (p.takeUntil u hu).end_mem_support
  by_cases hxu : x = u
  · subst x; simp [hu']
  · simp only [hxu, false_or]
    tauto

private theorem length_addExcursion {r u v : V} (p : G.Walk r r) (hu : u ∈ p.support)
    (h : G.Adj u v) : (addExcursion p hu h).length = p.length + 2 := by
  have he := congrArg Walk.length (p.take_spec hu)
  simp only [Walk.length_append] at he
  simp only [addExcursion, Walk.length_append, Walk.length_cons, Walk.length_nil]
  omega

/-- A connected finite graph has a short closed walk covering its vertices. -/
theorem closed_cover [Fintype V] (hG : G.Connected) (r : V) :
    ∃ p : G.Walk r r, (∀ v, v ∈ p.support) ∧ p.length ≤ 2 * (Fintype.card V - 1) := by
  classical
  let Q (k : ℕ) := ∃ p : G.Walk r r,
    k = Fintype.card V - p.support.toFinset.card ∧ p.length ≤ 2 * (p.support.toFinset.card-1)
  have hQ : ∃ k, Q k := ⟨Fintype.card V - 1, Walk.nil, by simp⟩
  obtain ⟨p,hk,hp⟩ := Nat.find_spec hQ
  refine ⟨p, ?_, hp.trans (by have := card_le_univ p.support.toFinset; omega)⟩
  intro v
  by_contra hv
  have hv' : v ∉ p.support.toFinset := by simpa using hv
  obtain ⟨q⟩ := hG r v
  have hr : r ∈ p.support.toFinset := List.mem_toFinset.mpr p.start_mem_support
  obtain ⟨x,hx,y,hy,hxy⟩ := edge_leaving q hr hv'
  let w := addExcursion p (List.mem_toFinset.mp hx) hxy
  have he : w.support.toFinset.card = p.support.toFinset.card+1 := by
    rw [support_addExcursion, card_insert_of_notMem hy]
  have hb := card_le_univ w.support.toFinset
  have hn : 0 < p.support.toFinset.card := card_pos.mpr ⟨r,hr⟩
  have hm : Fintype.card V - w.support.toFinset.card < Nat.find hQ := by omega
  apply Nat.find_min hQ hm
  exact ⟨w,rfl,by rw [length_addExcursion]; omega⟩

omit [DecidableEq V] in
private theorem getVert_mem_take {u v : V} (p : G.Walk u v) {i j : ℕ} (h : i ≤ j) :
    p.getVert i ∈ (p.take j).support := by
  have hm := (p.take j).getVert_mem_support i
  rw [p.take_getVert, min_eq_right h] at hm
  exact hm

omit [DecidableEq V] in
private theorem getVert_mem_drop {u v : V} (p : G.Walk u v) {i j : ℕ} (h : j ≤ i) :
    p.getVert i ∈ (p.drop j).support := by
  have hm := (p.drop j).getVert_mem_support (i-j)
  rw [p.drop_getVert, Nat.add_sub_of_le h] at hm
  exact hm

section Four
variable {r : V} (p : G.Walk r r) (c : Finset V)

private theorem four_positions (hc : c.card = 4) (hr : r ∈ c)
    (hp : ∀ v ∈ c, v ∈ p.support) :
    ∃ a b d : ℕ, 0 < a ∧ a < b ∧ b < d ∧ d ≤ p.length ∧
      p.getVert a ∈ c ∧ p.getVert b ∈ c ∧ p.getVert d ∈ c ∧
      ∀ v ∈ c, v=r ∨ v=p.getVert a ∨ v=p.getVert b ∨ v=p.getVert d := by
  let s := c.image (fun v => p.support.idxOf v)
  have hs : s.card = 4 := by
    rw [card_image_of_injOn, hc]
    intro x hx y hy he
    simpa only [p.getVert_support_idxOf (hp x hx),p.getVert_support_idxOf (hp y hy)] using congrArg p.getVert he
  let f := s.orderIsoOfFin hs
  have h0 : 0 ∈ s := by
    apply mem_image.mpr
    refine ⟨r,hr,?_⟩
    cases p <;> simp [Walk.support_cons]
  have hf0 : (f 0).val = 0 := by
    obtain ⟨j,hj⟩ := f.surjective ⟨0,h0⟩
    have he := f.monotone (Fin.zero_le j)
    change (f 0).val ≤ (f j).val at he
    rw [hj] at he
    exact Nat.eq_zero_of_le_zero he
  have hf (i : Fin 4) : p.getVert (f i).val ∈ c ∧ (f i).val ≤ p.length := by
    obtain ⟨v,hv,he⟩ := mem_image.mp (show (f i).val ∈ s from (f i).2)
    rw [← he, p.getVert_support_idxOf (hp v hv)]
    refine ⟨hv,?_⟩
    have hlen := List.idxOf_lt_length_of_mem (hp v hv)
    rw [Walk.length_support] at hlen
    omega
  have hs01 : (f 0).val < (f 1).val := f.strictMono (by decide)
  have hs12 : (f 1).val < (f 2).val := f.strictMono (by decide)
  have hs23 : (f 2).val < (f 3).val := f.strictMono (by decide)
  exact ⟨(f 1).val,(f 2).val,(f 3).val,by omega,hs12,hs23,(hf 3).2,
    (hf 1).1,(hf 2).1,(hf 3).1,by
      intro v hv
      obtain ⟨i,hi⟩ := f.surjective ⟨p.support.idxOf v,mem_image_of_mem _ hv⟩
      have he := congrArg (fun j : ↥s => p.getVert j.val) hi
      simp only [p.getVert_support_idxOf (hp v hv)] at he
      fin_cases i
      · exact Or.inl (by simpa [hf0] using he.symm)
      · exact Or.inr (Or.inl he.symm)
      · exact Or.inr (Or.inr (Or.inl he.symm))
      · exact Or.inr (Or.inr (Or.inr he.symm))⟩

/-- Remove a largest gap between four distinguished visits on a closed walk. -/
theorem four_cover_of_closed (hc : c.card = 4) (hr : r ∈ c)
    (hp : ∀ v ∈ c, v ∈ p.support) :
    ∃ u ∈ c, ∃ (v : V) (w : G.Walk u v),
      (∀ x ∈ c, x ∈ w.support) ∧ 4*w.length ≤ 3*p.length := by
  obtain ⟨a,b,d,ha,hab,hbd,hd,ha',hb',hd',hcover⟩ := four_positions p c hc hr hp
  have htake (j : ℕ) (hj : j ≤ p.length) : (p.take j).length = j := by
    rw [p.take_length,min_eq_left hj]
  have hroot (j : ℕ) : r ∈ (p.drop j).support := (p.drop j).end_mem_support
  by_cases hfirst : p.length ≤ 4*a
  · refine ⟨_,ha',r,p.drop a,?_,by rw [p.drop_length]; omega⟩
    intro x hx
    rcases hcover x hx with rfl | rfl | rfl | rfl
    · exact hroot _
    · exact getVert_mem_drop p le_rfl
    · exact getVert_mem_drop p hab.le
    · exact getVert_mem_drop p (by omega)
  by_cases hsecond : p.length ≤ 4*(b-a)
  · refine ⟨_,hb',_,(p.drop b).append (p.take a),?_,?_⟩
    · intro x hx
      rw [Walk.mem_support_append_iff]
      rcases hcover x hx with rfl | rfl | rfl | rfl
      · exact Or.inl (hroot _)
      · exact Or.inr (getVert_mem_take p le_rfl)
      · exact Or.inl (getVert_mem_drop p le_rfl)
      · exact Or.inl (getVert_mem_drop p hbd.le)
    · rw [Walk.length_append,p.drop_length,htake a (by omega)]
      omega
  by_cases hthird : p.length ≤ 4*(d-b)
  · refine ⟨_,hd',_,(p.drop d).append (p.take b),?_,?_⟩
    · intro x hx
      rw [Walk.mem_support_append_iff]
      rcases hcover x hx with rfl | rfl | rfl | rfl
      · exact Or.inl (hroot _)
      · exact Or.inr (getVert_mem_take p hab.le)
      · exact Or.inr (getVert_mem_take p le_rfl)
      · exact Or.inl (getVert_mem_drop p le_rfl)
    · rw [Walk.length_append,p.drop_length,htake b (by omega)]
      omega
  refine ⟨r,hr,_,p.take d,?_,by rw [htake d hd]; omega⟩
  intro x hx
  rcases hcover x hx with rfl | rfl | rfl | rfl
  · exact (p.take d).start_mem_support
  · exact getVert_mem_take p (by omega)
  · exact getVert_mem_take p hbd.le
  · exact getVert_mem_take p le_rfl

end Four

theorem four_cover [Fintype V] (hG : G.Connected) (c : Finset V) (hc : c.card = 4) :
    ∃ u ∈ c, ∃ (v : V) (w : G.Walk u v),
      (∀ x ∈ c, x ∈ w.support) ∧ 2*w.length ≤ 3*(Fintype.card V-1) := by
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < c.card by rw [hc]; decide)
  obtain ⟨p,hp,hlen⟩ := closed_cover hG r
  obtain ⟨u,hu,v,w,hcover,hbound⟩ := four_cover_of_closed p c hc hr (fun x _ => hp x)
  exact ⟨u,hu,v,w,hcover,by omega⟩

end A335753

namespace A335753

open SimpleGraph Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G T : SimpleGraph V}

/-- Every vertex that can be deleted while retaining connectedness is a terminal. -/
def DeletionMinimal (G : SimpleGraph V) (c : Finset V) : Prop :=
  ∀ v ∉ c, ¬ (G.induce ({v} : Set V)ᶜ).Connected

omit [Fintype V] [DecidableEq V] in
private theorem reachable_without {v a b : V} (ha : a ≠ v) (hb : b ≠ v)
    (p : G.Walk a b) (hp : v ∉ p.support) :
    (G.induce ({v} : Set V)ᶜ).Reachable ⟨a, by simpa using ha⟩ ⟨b, by simpa using hb⟩ := by
  have hq : ∀ x ∈ p.support, x ∈ ({v} : Set V)ᶜ := by
    intro x hx
    simp only [Set.mem_compl_iff,Set.mem_singleton_iff]
    rintro rfl
    exact hp hx
  exact (p.induce _ hq).reachable

omit [Fintype V] [DecidableEq V] in
private theorem tree_neighbor_after_delete (hTG : T ≤ G) (hT : T.Connected) {v x : V}
    (hx : x ≠ v) :
    ∃ y, ∃ h : T.Adj v y,
      (G.induce ({v} : Set V)ᶜ).Reachable ⟨x,by simpa using hx⟩ ⟨y,by simpa using h.ne.symm⟩ := by
  obtain ⟨p,hp⟩ := hT.exists_isPath v x
  cases p with
  | nil => exact (hx rfl).elim
  | @cons _ y _ h q =>
      have hn : v ∉ q.support := ((Walk.cons_isPath_iff h q).mp hp).2
      let q' := q.map (Hom.ofLE hTG)
      have hn' : v ∉ q'.support := by simpa [q',Hom.ofLE] using hn
      exact ⟨y,h,(reachable_without h.ne.symm hx q' hn').symm⟩

omit [Fintype V] [DecidableEq V] in
private theorem connected_after_delete (hTG : T ≤ G) (hT : T.Connected) {v a : V}
    (ha : a ≠ v)
    (hreach : ∀ x, ∀ hx : T.Adj v x,
      (G.induce ({v} : Set V)ᶜ).Reachable ⟨x,by simpa using hx.ne.symm⟩
        ⟨a,by simpa using ha⟩) :
    (G.induce ({v} : Set V)ᶜ).Connected := by
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨⟨a,by simpa using ha⟩,?_⟩
  intro x
  have hx : x.val ≠ v := x.2
  obtain ⟨y,hy,hxy⟩ := tree_neighbor_after_delete hTG hT hx
  exact (hxy.trans (hreach y hy)).symm

variable [DecidableRel T.Adj]

def leaves (T : SimpleGraph V) [DecidableRel T.Adj] : Finset V :=
  univ.filter fun v => T.degree v = 1

def branches (T : SimpleGraph V) [DecidableRel T.Adj] : Finset V :=
  univ.filter fun v => 3 ≤ T.degree v

def special (T : SimpleGraph V) [DecidableRel T.Adj] (c : Finset V) : Finset V :=
  (c \ leaves T) ∪ branches T

theorem leaves_subset (hTG : T ≤ G) (hT : T.IsTree) {c : Finset V}
    (hmin : DeletionMinimal G c) : leaves T ⊆ c := by
  intro v hv
  by_contra hnot
  have hd : T.degree v = 1 := (mem_filter.mp hv).2
  apply hmin v hnot
  apply (hT.connected.induce_compl_singleton_of_degree_eq_one hd).mono
  intro a b hab
  exact hTG hab

omit [DecidableEq V] in
private theorem sum_excess [Nontrivial V] (hT : T.IsTree) :
    (∑ v : V, (T.degree v-2)) + 2 = (leaves T).card := by
  have hpos (v : V) : 0 < T.degree v := hT.connected.preconnected.degree_pos_of_nontrivial v
  have hpt (v : V) :
      T.degree v + (if T.degree v=1 then 1 else 0) = 2+(T.degree v-2) := by
    have hp := hpos v
    split <;> omega
  have hh := Finset.sum_congr rfl (fun v (_ : v ∈ (univ : Finset V)) => hpt v)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.card_filter] at hh
  change (∑ v : V, T.degree v) + (leaves T).card =
    Fintype.card V * 2 + ∑ v : V, (T.degree v-2) at hh
  have hsum := T.sum_degrees_eq_twice_card_edges
  have ht := hT.card_edgeFinset
  omega

omit [DecidableEq V] in
private theorem card_branches_le_excess :
    (branches T).card ≤ ∑ v : V, (T.degree v-2) := by
  rw [branches,Finset.card_filter]
  exact Finset.sum_le_sum fun v _ => by split <;> omega

theorem special_card_le_two [Nontrivial V] (hTG : T ≤ G) (hT : T.IsTree) {c : Finset V}
    (hc : c.card = 4) (hmin : DeletionMinimal G c) :
    (special T c).card ≤ 2 := by
  have hl := card_sdiff_add_card_eq_card (leaves_subset hTG hT hmin)
  have hd := card_branches_le_excess (T := T)
  have he := sum_excess hT
  exact (Finset.card_union_le _ _).trans (by omega)

private theorem degree_three_of_two_branches [Nontrivial V] (hTG : T ≤ G)
    (hT : T.IsTree) {c : Finset V} (hc : c.card=4) (hmin : DeletionMinimal G c)
    {u v : V} (hne : u ≠ v) (hu : 3 ≤ T.degree u) (hv : 3 ≤ T.degree v) :
    T.degree u=3 ∧ u ∉ c := by
  have hL := leaves_subset hTG hT hmin
  have hcard := card_le_card hL
  have hs := sum_excess hT
  have hb : (T.degree u-2)+(T.degree v-2) ≤ ∑ x : V, (T.degree x-2) := by
    have hle : ({u,v} : Finset V) ⊆ univ := subset_univ _
    have hh := Finset.sum_le_sum_of_subset_of_nonneg hle
      (f := fun x => T.degree x-2) (fun x _ _ => Nat.zero_le _)
    simpa [Finset.sum_insert,hne] using hh
  have hl : (leaves T).card=c.card := by omega
  have he : leaves T=c := Finset.eq_of_subset_of_card_le hL hl.ge
  refine ⟨by omega,?_⟩
  intro hm
  rw [← he, leaves,mem_filter] at hm
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel T.Adj] in
private theorem path_pos_injective {a b : V} {p : T.Walk a b} (hp : p.IsPath)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (h : p.getVert i = p.getVert j) : i=j := by
  rw [p.getVert_eq_support_getElem hi,p.getVert_eq_support_getElem hj] at h
  exact hp.support_nodup.getElem_inj_iff.mp h

omit [Fintype V] [DecidableEq V] [DecidableRel T.Adj] in
private theorem notMem_support_take_of_sep {a b : V} {p : T.Walk a b} (hp : p.IsPath)
    {i k : ℕ} (hi : i ≤ p.length) (hk : k < i) :
    p.getVert i ∉ (p.take k).support := by
  intro hm
  obtain ⟨j,hj,hjv⟩ := List.getElem_of_mem hm
  rw [Walk.support_getElem_eq_getVert,Walk.take_getVert] at hjv
  have he := path_pos_injective hp (by omega : min k j ≤ p.length) hi hjv
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel T.Adj] in
private theorem notMem_support_drop_of_sep {a b : V} {p : T.Walk a b} (hp : p.IsPath)
    {i k : ℕ} (hi : i < k) (hk : k ≤ p.length) :
    p.getVert i ∉ (p.drop k).support := by
  intro hm
  obtain ⟨j,hj,hjv⟩ := List.getElem_of_mem hm
  have hj' : j ≤ p.length-k := by
    rw [Walk.length_support,p.drop_length] at hj
    omega
  rw [Walk.support_getElem_eq_getVert,Walk.drop_getVert] at hjv
  have he := path_pos_injective hp (by omega : k+j ≤ p.length) (hi.le.trans hk) hjv
  omega

private theorem inside_chord_path_special (hTG : T ≤ G) (hT : T.IsTree)
    {c : Finset V} (hmin : DeletionMinimal G c) {a b : V} (he : G.Adj a b)
    {p : T.Walk a b} (hp : p.IsPath) {i : ℕ} (hi : 0 < i) (hj : i < p.length) :
    p.getVert i ∈ special T c := by
  let x := p.getVert (i-1)
  let v := p.getVert i
  let y := p.getVert (i+1)
  have hT₁ : T.Adj v x := by
    have ha := p.adj_getVert_succ (i := i - 1) (by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ i by omega)] at ha
    exact ha.symm
  have hT₂ : T.Adj v y := p.adj_getVert_succ hj
  have hxy : x ≠ y := by
    intro hh
    have hpos := path_pos_injective hp (by omega : i-1 ≤ p.length) (by omega : i+1 ≤ p.length) hh
    omega
  have hsub : ({x,y} : Finset V) ⊆ T.neighborFinset v := by
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact (T.mem_neighborFinset v x).mpr hT₁
    · exact (T.mem_neighborFinset v y).mpr hT₂
  have htwo : 2 ≤ T.degree v := by
    have hb := card_le_card hsub
    rw [Finset.card_pair hxy] at hb
    exact hb
  change v ∈ special T c
  by_cases hterm : v ∈ c
  · exact mem_union_left _ (mem_sdiff.mpr ⟨hterm,fun hm => by
      have hd : T.degree v = 1 := (mem_filter.mp hm).2
      omega⟩)
  suffices hdeg : 3 ≤ T.degree v from mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hdeg⟩)
  by_contra! hn
  have hcard : (T.neighborFinset v).card ≤ ({x,y} : Finset V).card := by
    rw [Finset.card_pair hxy]
    change T.degree v ≤ 2
    omega
  have ht : T.neighborFinset v = {x,y} := (Finset.eq_of_subset_of_card_le hsub hcard).symm
  let α := (p.take (i-1)).reverse.map (Hom.ofLE hTG)
  let β := (p.drop (i+1)).reverse.map (Hom.ofLE hTG)
  let q : G.Walk x y := α.append ((Walk.cons he Walk.nil).append β)
  have hα : v ∉ α.support := by
    simpa [α,Hom.ofLE] using notMem_support_take_of_sep hp hj.le (show i-1 < i by omega)
  have hβ : v ∉ β.support := by
    simpa [β,Hom.ofLE] using notMem_support_drop_of_sep hp (show i < i+1 by omega) (show i+1 ≤ p.length by omega)
  have ha : a ≠ v := by
    intro h
    have h' : p.getVert 0 = p.getVert i := by simpa [v] using h
    have hh := path_pos_injective hp (Nat.zero_le _) hj.le h'
    omega
  have hq : v ∉ q.support := by
    simp [q,Walk.mem_support_append_iff,hα,hβ,ha.symm]
  apply hmin v hterm (connected_after_delete hTG hT.connected hT₂.ne.symm ?_)
  intro w hw
  have hmem : w ∈ T.neighborFinset v := (T.mem_neighborFinset v w).mpr hw
  rw [ht,mem_insert,mem_singleton] at hmem
  rcases hmem with rfl | rfl
  · exact reachable_without hT₁.ne.symm hT₂.ne.symm q hq
  · exact SimpleGraph.Reachable.refl _

variable [DecidableRel G.Adj]

private def ChordAt (T : SimpleGraph V) (x y a b : V) : Prop :=
  T.Adj a x ∧ T.Adj x y ∧ T.Adj y b ∧ a ≠ y ∧ b ≠ x

omit [Fintype V] [DecidableEq V] [DecidableRel T.Adj] in
private theorem ChordAt.reverse {x y a b : V} (h : ChordAt T x y a b) :
    ChordAt T y x b a :=
  ⟨h.2.2.1.symm,h.2.1.symm,h.1.symm,h.2.2.2.2,h.2.2.2.1⟩

omit [DecidableRel G.Adj] in
private theorem chord_has_two_middle [Nontrivial V] (hTG : T ≤ G) (hT : T.IsTree)
    {c : Finset V} (hc : c.card=4) (hmin : DeletionMinimal G c)
    (htri : ∀ a b d, G.Adj a b → G.Adj b d → ¬ G.Adj a d)
    {a b : V} (hab : G.Adj a b) (hn : ¬ T.Adj a b) :
    ∃ x, ∃ y, x ∈ special T c ∧ y ∈ special T c ∧ ChordAt T x y a b := by
  obtain ⟨p,hp⟩ := hT.connected.exists_isPath a b
  have hmm (i : ℕ) (hi : i ∈ Ico 1 p.length) : p.getVert i ∈ special T c := by
    rw [mem_Ico] at hi
    exact inside_chord_path_special hTG hT hmin hab hp (show 0 < i from hi.1) hi.2
  have hsub : (Ico 1 p.length).image p.getVert ⊆ special T c := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact hmm i hi
  have he : ((Ico 1 p.length).image p.getVert).card = p.length-1 := by
    rw [Finset.card_image_of_injOn, Nat.card_Ico]
    intro i hi j hj hh
    exact path_pos_injective hp (mem_Ico.mp hi).2.le (mem_Ico.mp hj).2.le hh
  have hl := (card_le_card hsub).trans (special_card_le_two hTG hT hc hmin)
  rw [he] at hl
  have hlen : p.length=3 := by
    by_contra! hh
    have ht : p.length=0 ∨ p.length=1 ∨ p.length=2 := by omega
    rcases ht with h0|h1|h2
    · exact hab.ne ((p.getVert_zero).symm.trans (h0 ▸ p.getVert_length))
    · have h := p.adj_getVert_succ (i:=0) (by omega)
      have he₁ : p.getVert 1 = b := h1 ▸ p.getVert_length
      change T.Adj (p.getVert 0) (p.getVert 1) at h
      rw [p.getVert_zero,he₁] at h
      exact hn h
    · have h₁ := p.adj_getVert_succ (i:=0) (by omega)
      have h₂ := p.adj_getVert_succ (i:=1) (by omega)
      rw [p.getVert_zero] at h₁
      have he₂ : p.getVert 2 = b := h2 ▸ p.getVert_length
      change T.Adj (p.getVert 1) (p.getVert 2) at h₂
      rw [he₂] at h₂
      exact htri _ _ _ (hTG h₁) (hTG h₂) hab
  let x := p.getVert 1
  let y := p.getVert 2
  have ea : p.getVert 0=a := p.getVert_zero
  have eb : p.getVert 3=b := hlen ▸ p.getVert_length
  refine ⟨x,y,hmm 1 (by simp [hlen]),hmm 2 (by simp [hlen]),?_⟩
  have ha : T.Adj a x := ea ▸ p.adj_getVert_succ (i:=0) (by omega)
  have hx : T.Adj x y := p.adj_getVert_succ (i:=1) (by omega)
  have hy : T.Adj y b := eb ▸ p.adj_getVert_succ (i:=2) (by omega)
  refine ⟨ha,hx,hy,?_,?_⟩
  · intro hn
    have he := path_pos_injective hp (i:=0) (j:=2) (by omega) (by omega) (ea.trans hn)
    omega
  · intro hn
    have he := path_pos_injective hp (i:=3) (j:=1) (by omega) (by omega) (eb.trans hn)
    omega

/-- Distinct vertices have at most two common neighbors. -/
def TwoCommon (G : SimpleGraph V) : Prop :=
  ∀ u v a b c, u ≠ v →
    G.Adj u a → G.Adj v a → G.Adj u b → G.Adj v b → G.Adj u c → G.Adj v c →
      a=b ∨ a=c ∨ b=c

private theorem three_neighbors {x a b d : V}
    (ha : T.Adj x a) (hb : T.Adj x b) (hd : T.Adj x d)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    3 ≤ T.degree x ∧ (T.degree x=3 → T.neighborFinset x = {a,b,d}) := by
  let S : Finset V := {a,b,d}
  have hs : S ⊆ T.neighborFinset x := by
    intro v hv
    simp only [S,mem_insert,mem_singleton] at hv
    rcases hv with he|he|he
    · exact he.symm ▸ (T.mem_neighborFinset x a).mpr ha
    · exact he.symm ▸ (T.mem_neighborFinset x b).mpr hb
    · exact he.symm ▸ (T.mem_neighborFinset x d).mpr hd
  have hcard : S.card=3 := by
    change (insert a ({b,d}:Finset V)).card=3
    rw [card_insert_of_notMem (by simp [hab,had]),card_pair hbd]
  have hle := card_le_card hs
  rw [hcard, ← SimpleGraph.degree] at hle
  exact ⟨hle,fun h => (Finset.eq_of_subset_of_card_le hs (by
    rw [hcard,←SimpleGraph.degree,h])).symm⟩

omit [DecidableRel G.Adj] in
private theorem two_same_middle [Nontrivial V] (hTG : T ≤ G) (hT : T.IsTree)
    {terminals : Finset V} (hc : terminals.card=4) (hmin : DeletionMinimal G terminals)
    (hcommon : TwoCommon G) {x y a b d e : V}
    (h₁ : ChordAt T x y a b) (h₂ : ChordAt T x y d e)
    (hab : G.Adj a b) (hde : G.Adj d e) :
    a=d ∧ b=e := by
  by_contra h
  obtain ⟨ha,hxy,hb,hay,hbx⟩ := h₁
  obtain ⟨hd,_,he,hdy,hex⟩ := h₂
  have hade : a ≠ d := by
    intro hh
    subst d
    have hbe : b ≠ e := fun heq => h ⟨rfl,heq⟩
    rcases hcommon a y x b e hay (hTG ha) (hTG hxy.symm) hab (hTG hb) hde (hTG he) with h'|h'|h'
    · exact hbx h'.symm
    · exact hex h'.symm
    · exact hbe h'
  have hbee : b ≠ e := by
    intro hh
    subst e
    rcases hcommon b x y a d hbx (hTG hb.symm) (hTG hxy) hab.symm (hTG ha.symm)
      hde.symm (hTG hd.symm) with h'|h'|h'
    · exact hay h'.symm
    · exact hdy h'.symm
    · exact hade h'
  obtain ⟨hxx,hnbr⟩ := three_neighbors ha.symm hd.symm hxy hade hay hdy
  obtain ⟨hyy,_⟩ := three_neighbors hb he hxy.symm hbee hbx hex
  obtain ⟨hexact,hx⟩ := degree_three_of_two_branches hTG hT hc hmin hxy.ne hxx hyy
  apply hmin x hx (connected_after_delete hTG hT.connected hxy.ne.symm ?_)
  intro z hz
  have hm : z ∈ T.neighborFinset x := (T.mem_neighborFinset x z).mpr hz
  rw [hnbr hexact,mem_insert,mem_insert,mem_singleton] at hm
  rcases hm with hza|hzd|hzy
  · subst z
    let p : G.Walk a y := Walk.cons hab (Walk.cons (hTG hb.symm) Walk.nil)
    exact reachable_without ha.ne hxy.ne.symm p
      (by simp [p,ha.ne.symm,hbx.symm,hxy.ne])
  · subst z
    let p : G.Walk d y := Walk.cons hde (Walk.cons (hTG he.symm) Walk.nil)
    exact reachable_without hd.ne hxy.ne.symm p
      (by simp [p,hd.ne.symm,hex.symm,hxy.ne])
  · subst z
    exact SimpleGraph.Reachable.refl _

theorem edges_le_vertices_of_minimal [Nontrivial V] (hG : G.Connected)
    {c : Finset V} (hc : c.card=4) (hmin : DeletionMinimal G c)
    (htri : ∀ a b d, G.Adj a b → G.Adj b d → ¬ G.Adj a d)
    (hcommon : TwoCommon G) :
    G.edgeFinset.card ≤ Fintype.card V := by
  classical
  obtain ⟨T,hTG,hT⟩ := hG.exists_isTree_le
  have hsubset : T.edgeFinset ⊆ G.edgeFinset := by
    intro e he
    exact mem_edgeFinset.mpr ((edgeSet_mono hTG) (mem_edgeFinset.mp he))
  have hc1 : (G.edgeFinset \ T.edgeFinset).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro e he f hf
    revert he hf
    refine Sym2.inductionOn₂ e f ?_
    intro a b d e h₁ h₂
    have hab : G.Adj a b := mem_edgeFinset.mp (mem_sdiff.mp h₁).1
    have hde : G.Adj d e := mem_edgeFinset.mp (mem_sdiff.mp h₂).1
    have hnab : ¬ T.Adj a b := fun h => (mem_sdiff.mp h₁).2 (mem_edgeFinset.mpr h)
    have hnde : ¬ T.Adj d e := fun h => (mem_sdiff.mp h₂).2 (mem_edgeFinset.mpr h)
    obtain ⟨x,y,hx,hy,hxy⟩ := chord_has_two_middle hTG hT hc hmin htri hab hnab
    obtain ⟨u,v,hu,hv,huv⟩ := chord_has_two_middle hTG hT hc hmin htri hde hnde
    have hs : special T c={x,y} := by
      have hsub : ({x,y} : Finset V) ⊆ special T c := by
        intro z hz
        simp only [mem_insert,mem_singleton] at hz
        rcases hz with hz|hz
        · exact hz.symm ▸ hx
        · exact hz.symm ▸ hy
      apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
      rw [card_pair hxy.2.1.ne]
      exact special_card_le_two hTG hT hc hmin
    rw [hs,mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact (huv.2.1.ne rfl).elim
    · obtain ⟨rfl,rfl⟩ := two_same_middle hTG hT hc hmin hcommon hxy huv hab hde
      rfl
    · obtain ⟨rfl,rfl⟩ := two_same_middle hTG hT hc hmin hcommon hxy huv.reverse hab hde.symm
      exact Sym2.eq_swap
    · exact (huv.2.1.ne rfl).elim
  have hcount := card_sdiff_add_card_eq_card hsubset
  have ht := hT.card_edgeFinset
  omega

end A335753

namespace A335753

open SimpleGraph Finset

def cellVal {n : ℕ} (p : Cell n) : ℕ × ℕ :=
  (p.1.val,p.2.val)

theorem cellVal_injective (n : ℕ) : Function.Injective (@cellVal n) := by
  intro p q h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

theorem grid_adj_cases {n : ℕ} {p q : Cell n} :
    (grid n).Adj p q ↔
      (p.1=q.1 ∧ (p.2.val+1=q.2.val ∨ q.2.val+1=p.2.val)) ∨
      (p.2=q.2 ∧ (p.1.val+1=q.1.val ∨ q.1.val+1=p.1.val)) := by
  simp only [grid,SimpleGraph.boxProd_adj,SimpleGraph.pathGraph_adj]
  tauto

theorem grid_trianglefree (n : ℕ) (p q r : Cell n) :
    (grid n).Adj p q → (grid n).Adj q r → ¬ (grid n).Adj p r := by
  have odd_step (a b : Cell n) (h : (grid n).Adj a b) :
      (a.1.val+a.2.val)%2 ≠ (b.1.val+b.2.val)%2 := by
    rw [grid_adj_cases] at h
    rcases h with ⟨he,h'|h'⟩|⟨he,h'|h'⟩
    all_goals have hh := congrArg Fin.val he
    all_goals omega
  intro hp hq hr
  have hp' := odd_step _ _ hp
  have hq' := odd_step _ _ hq
  have hr' := odd_step _ _ hr
  omega

private theorem common_same_first {n : ℕ} {u v w : Cell n}
    (huv : u.1=v.1) (hne : u.2 ≠ v.2)
    (hu : (grid n).Adj u w) (hv : (grid n).Adj v w) :
    w.1=u.1 ∧ 2*w.2.val = u.2.val+v.2.val := by
  rw [grid_adj_cases] at hu hv
  have hn : u.2.val ≠ v.2.val := fun h => hne (Fin.ext h)
  rcases hu with ⟨hex,hu|hu⟩|⟨hey,hu|hu⟩ <;>
    rcases hv with ⟨hfx,hv|hv⟩|⟨hfy,hv|hv⟩
  all_goals first
    | exact ⟨hex.symm,by omega⟩
    | have hh := congrArg Fin.val (huv.trans hfx)
      omega
    | exact (hne (hey.trans hfy.symm)).elim

private theorem grid_swap {n : ℕ} {u v : Cell n} :
    (grid n).Adj (u.2,u.1) (v.2,v.1) ↔ (grid n).Adj u v := by
  simp only [grid_adj_cases]
  exact or_comm

private theorem common_diff_coords {n : ℕ} {u v w : Cell n}
    (hx : u.1 ≠ v.1) (hy : u.2 ≠ v.2)
    (hu : (grid n).Adj u w) (hv : (grid n).Adj v w) :
    w=(u.1,v.2) ∨ w=(v.1,u.2) := by
  rw [grid_adj_cases] at hu hv
  rcases hu with ⟨hu,_⟩|⟨hu,_⟩ <;> rcases hv with ⟨hv,_⟩|⟨hv,_⟩
  · exact (hx (hu.trans hv.symm)).elim
  · exact Or.inl (Prod.ext hu.symm hv.symm)
  · exact Or.inr (Prod.ext hv.symm hu.symm)
  · exact (hy (hu.trans hv.symm)).elim

theorem grid_twoCommon (n : ℕ) : ∀ u v a b c : Cell n, u ≠ v →
    (grid n).Adj u a → (grid n).Adj v a → (grid n).Adj u b → (grid n).Adj v b →
    (grid n).Adj u c → (grid n).Adj v c → a = b ∨ a = c ∨ b = c := by
  intro u v a b c hne hua hva hub hvb huc hvc
  by_cases hx : u.1=v.1
  · have hy : u.2 ≠ v.2 := fun h => hne (Prod.ext hx h)
    have ⟨ha,ha'⟩ := common_same_first hx hy hua hva
    have ⟨hb,hb'⟩ := common_same_first hx hy hub hvb
    exact Or.inl (Prod.ext (ha.trans hb.symm) (Fin.ext (by omega)))
  by_cases hy : u.2=v.2
  · have ⟨ha,ha'⟩ := common_same_first
      (u:=(u.2,u.1)) (v:=(v.2,v.1)) (w:=(a.2,a.1)) hy hx
      (grid_swap.mpr hua) (grid_swap.mpr hva)
    have ⟨hb,hb'⟩ := common_same_first
      (u:=(u.2,u.1)) (v:=(v.2,v.1)) (w:=(b.2,b.1)) hy hx
      (grid_swap.mpr hub) (grid_swap.mpr hvb)
    change 2*a.1.val = u.1.val+v.1.val at ha'
    change 2*b.1.val = u.1.val+v.1.val at hb'
    exact Or.inl (Prod.ext (Fin.ext (by omega)) (ha.trans hb.symm))
  rcases common_diff_coords hx hy hua hva with ha|ha <;>
    rcases common_diff_coords hx hy hub hvb with hb|hb <;>
    rcases common_diff_coords hx hy huc hvc with hc|hc <;>
    first
    | exact Or.inl (ha.trans hb.symm)
    | exact Or.inr (Or.inl (ha.trans hc.symm))
    | exact Or.inr (Or.inr (hb.trans hc.symm))

def cornerCells (n : ℕ) (hn : 0 < n) : List (Cell n) :=
  let a : Fin n := ⟨0,hn⟩
  let b : Fin n := ⟨n-1,by omega⟩
  [(a,a),(a,b),(b,a),(b,b)]

def terminalSet (n : ℕ) (hn : 0 < n) : Finset (Cell n) :=
  (cornerCells n hn).toFinset

theorem terminalSet_card (n : ℕ) (hn : 2 ≤ n) :
    (terminalSet n (by omega)).card=4 := by
  have h : (⟨0,by omega⟩ : Fin n) ≠ ⟨n-1,by omega⟩ := by
    intro e
    have he := congrArg Fin.val e
    change 0=n-1 at he
    omega
  have hn : (cornerCells n (by omega)).Nodup := by
    simp [cornerCells,h,Ne.symm h]
  rw [terminalSet,List.toFinset_card_of_nodup hn]
  rfl

end A335753

namespace A335753

open Finset

local instance gridAdjDecidable (n : ℕ) : DecidableRel (grid n).Adj :=
  fun _ _ => decidable_of_iff _ grid_adj_cases.symm

def GridTour {n : ℕ} (c S : Finset (Cell n)) (l : List (Cell n)) : Prop :=
  (∃ u ∈ c, l.head?=some u) ∧ l.IsChain (grid n).Adj ∧
    (∀ v ∈ l, v ∈ S) ∧ ∀ v ∈ c, v ∈ l

private def option4 : Fin 4 → List (Cell 4) :=
  ![[(0,0), (0,1), (0,2), (0,3), (1,3), (2,3), (3,3), (3,2), (3,1), (3,0)],
    [(0,3), (1,3), (2,3), (3,3), (3,2), (3,1), (3,0), (2,0), (1,0), (0,0)],
    [(3,3), (3,2), (3,1), (3,0), (2,0), (1,0), (0,0), (0,1), (0,2), (0,3)],
    [(3,0), (2,0), (1,0), (0,0), (0,1), (0,2), (0,3), (1,3), (2,3), (3,3)]]

private def option5 : List (Cell 5) :=
  [(0,0), (0,1), (0,2), (0,3), (0,4), (1,4), (2,4), (3,4), (4,4), (4,3), (4,2), (4,1), (4,0)]

private theorem option4_data : ∀ i : Fin 4,
    (∃ v : Cell 4, v ∈ terminalSet 4 (by decide) ∧ (option4 i).head?=some v) ∧
    (option4 i).IsChain (grid 4).Adj ∧
    (∀ v : Cell 4, v ∈ option4 i → v ∈ boundary 4) ∧
    (∀ v : Cell 4, v ∈ terminalSet 4 (by decide) → v ∈ option4 i) ∧
    9*((option4 i).length-1) ≤ 10*4^2 := by decide

private theorem option4_omit : ∀ b : Cell 4,
    b ∉ terminalSet 4 (by decide) → ∃ i : Fin 4, b ∉ option4 i := by decide

private theorem option5_data :
    (∃ v : Cell 5, v ∈ terminalSet 5 (by decide) ∧ option5.head?=some v) ∧
    option5.IsChain (grid 5).Adj ∧
    (∀ v : Cell 5, v ∈ option5 → v ∈ boundary 5) ∧
    (∀ v : Cell 5, v ∈ terminalSet 5 (by decide) → v ∈ option5) ∧
    9*(option5.length-1) ≤ 10*5^2 := by decide

/-- With only one possible noncorner hole, one of the four three-side paths is free. -/
theorem perimeter4_tour (S : Finset (Cell 4)) (hS : terminalSet 4 (by decide) ⊆ S)
    (hholes : (boundary 4 \ S).card ≤ 1) :
    ∃ l : List (Cell 4), GridTour (terminalSet 4 (by decide)) S l ∧
      9*(l.length-1) ≤ 10*4^2 := by
  have hgood : ∃ i : Fin 4, ∀ p ∈ option4 i, p ∉ boundary 4 \ S := by
    by_cases hh : (boundary 4 \ S).Nonempty
    · obtain ⟨b,hb⟩ := hh
      have hb' : b ∉ terminalSet 4 (by decide) := fun h => (mem_sdiff.mp hb).2 (hS h)
      obtain ⟨i,hi⟩ := option4_omit b hb'
      refine ⟨i,fun p hp hp' => hi ?_⟩
      have he := Finset.card_le_one.mp hholes p hp' b hb
      exact he ▸ hp
    · exact ⟨0,fun p _ hp => hh ⟨p,hp⟩⟩
  obtain ⟨i,hi⟩ := hgood
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := option4_data i
  refine ⟨option4 i,⟨h₁,h₂,?_,h₄⟩,h₅⟩
  intro p hp
  by_contra h
  exact hi p hp (mem_sdiff.mpr ⟨h₃ p hp,h⟩)

theorem perimeter5_tour (S : Finset (Cell 5))
    (hholes : (boundary 5 \ S).card = 0) :
    ∃ l : List (Cell 5), GridTour (terminalSet 5 (by decide)) S l ∧
      9*(l.length-1) ≤ 10*5^2 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := option5_data
  refine ⟨option5,⟨h₁,h₂,?_,h₄⟩,h₅⟩
  intro p hp
  by_contra h
  have hne : p ∈ boundary 5 \ S := mem_sdiff.mpr ⟨h₃ p hp,h⟩
  rw [card_eq_zero.mp hholes] at hne
  exact notMem_empty _ hne

end A335753

namespace A335753

open SimpleGraph Finset
open OMA.S_oeis_a335753

private theorem grid_adj_raw {n : ℕ} {a b : Cell n} :
    (grid n).Adj a b ↔ Adj (cellVal a) (cellVal b) := by
  rw [grid_adj_cases]
  simp [OMA.S_oeis_a335753.Adj,cellVal,Fin.ext_iff]

private theorem map_cornerCells (n : ℕ) (hn : 0 < n) :
    (cornerCells n hn).map cellVal = corners n := rfl

private theorem cellVal_mem_corners {n : ℕ} {hn : 0 < n} {p : Cell n} :
    cellVal p ∈ corners n ↔ p ∈ terminalSet n hn := by
  rw [← map_cornerCells n hn,List.mem_map,terminalSet,List.mem_toFinset]
  exact ⟨fun ⟨q,hq,h⟩ => (cellVal_injective n h) ▸ hq,fun h => ⟨p,h,rfl⟩⟩

private def ofRaw {n : ℕ} (p : ℕ × ℕ) (hp : p.1 < n ∧ p.2 < n) : Cell n :=
  (⟨p.1,hp.1⟩, ⟨p.2,hp.2⟩)

private theorem ofRaw_val {n : ℕ} (p : ℕ × ℕ) (hp : p.1 < n ∧ p.2 < n) :
    cellVal (ofRaw p hp) = p := by cases p; rfl

noncomputable def openCells (n : ℕ) (E : Set (ℕ × ℕ)) : Finset (Cell n) := by
  classical
  exact univ.filter fun p => cellVal p ∈ E

@[simp] private theorem mem_openCells {n : ℕ} {E : Set (ℕ × ℕ)} {p : Cell n} :
    p ∈ openCells n E ↔ cellVal p ∈ E := by
  classical
  simp [openCells]

private theorem induced_connected_of_walk {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) :
    (G.induce (p.support.toFinset : Set V)).Connected := by
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨⟨u,List.mem_toFinset.mpr p.start_mem_support⟩,?_⟩
  rintro ⟨w,hw⟩
  have hw' : w ∈ p.support := List.mem_toFinset.mp hw
  let q := p.takeUntil w hw'
  have hq : ∀ x ∈ q.support, x ∈ (p.support.toFinset : Set V) :=
    fun x hx => List.mem_toFinset.mpr (p.support_takeUntil_subset_support hw' hx)
  exact (q.induce _ hq).reachable

private theorem exists_connected_terminals (n : ℕ) (hn : 0 < n) (E : Set (ℕ × ℕ))
    (hm : IsMaze n E) {l : List (ℕ × ℕ)} (hl : IsTour n E l) :
    ∃ S : Finset (Cell n), S ⊆ openCells n E ∧ terminalSet n hn ⊆ S ∧
      ((grid n).induce (S : Set (Cell n))).Connected := by
  let h (x) (hx : x ∈ l) : x.1 < n ∧ x.2 < n := hm.1 _ (hl.2.2.1 _ hx)
  let s : List (Cell n) := l.pmap ofRaw h
  have hs : s ≠ [] := by
    obtain ⟨a,_,ha⟩ := hl.1
    have hnil : l ≠ [] := by rintro rfl; simp at ha
    intro he
    apply hnil
    apply List.length_eq_zero_iff.mp
    simpa [s] using congrArg List.length he
  have hc : s.IsChain (grid n).Adj :=
    List.isChain_pmap_of_isChain (fun a b ha hb hab => grid_adj_raw.mpr (by
      rw [ofRaw_val,ofRaw_val]; exact hab)) hl.2.1 h
  let p := Walk.ofSupport s hs hc
  have he : p.support=s := Walk.support_ofSupport hs hc
  refine ⟨s.toFinset, ?_, ?_, he ▸ induced_connected_of_walk p⟩
  · intro a ha
    obtain ⟨q,hq,rfl⟩ := List.mem_pmap.mp (List.mem_toFinset.mp ha)
    apply mem_openCells.mpr
    rw [ofRaw_val]
    exact hl.2.2.1 q hq
  · intro a ha
    have hh : cellVal a ∈ l := hl.2.2.2 _ (cellVal_mem_corners.mpr ha)
    apply List.mem_toFinset.mpr
    exact List.mem_pmap.mpr ⟨cellVal a,hh,cellVal_injective n (ofRaw_val _ _)⟩

private theorem minimum_connecting {n : ℕ} {S₀ c : Finset (Cell n)}
    (hex : ∃ S : Finset (Cell n), S ⊆ S₀ ∧ c ⊆ S ∧
      ((grid n).induce (S : Set (Cell n))).Connected) :
    ∃ S : Finset (Cell n), S ⊆ S₀ ∧ c ⊆ S ∧ ((grid n).induce (S : Set (Cell n))).Connected ∧
      ∀ U : Finset (Cell n), U ⊆ S₀ → c ⊆ U → ((grid n).induce (U : Set (Cell n))).Connected →
        S.card ≤ U.card := by
  classical
  let P (k : ℕ) := ∃ S : Finset (Cell n), S.card=k ∧ S ⊆ S₀ ∧ c ⊆ S ∧
    ((grid n).induce (S : Set (Cell n))).Connected
  obtain ⟨S,hS,hc,hconn⟩ := hex
  have hP : ∃ k, P k := ⟨S.card,S,rfl,hS,hc,hconn⟩
  obtain ⟨U,hU,hu,hcu,hconn'⟩ := Nat.find_spec hP
  refine ⟨U,hu,hcu,hconn',?_⟩
  intro W hw hcw hconnW
  rw [hU]
  exact Nat.find_min' hP ⟨W,rfl,hw,hcw,hconnW⟩

private def liftTerminals {V : Type} {S c : Finset V} (h : c ⊆ S) : Finset ↥S :=
  c.attach.map ⟨fun x : ↥c => (⟨x.val,h x.2⟩ : ↥S),
    fun _ _ he => Subtype.ext (congrArg (fun y : ↥S => y.val) he)⟩

@[simp] private theorem card_liftTerminals {V : Type} {S c : Finset V} (h : c ⊆ S) :
    (liftTerminals h).card=c.card := by simp [liftTerminals]

private theorem mem_liftTerminals {V : Type} {S c : Finset V} (h : c ⊆ S) (v : ↥S) :
    v ∈ liftTerminals h ↔ v.val ∈ c := by
  simp only [liftTerminals,mem_map,mem_attach,true_and]
  exact ⟨fun ⟨x,hx⟩ => (congrArg (fun y : ↥S => y.val) hx) ▸ x.2,
    fun hx => ⟨⟨v.val,hx⟩,Subtype.ext rfl⟩⟩

private def eraseIso {n : ℕ} (S : Finset (Cell n)) (v : ↥S) :
    (((grid n).induce (S : Set (Cell n))).induce ({v} : Set ↥S)ᶜ) ≃g
      ((grid n).induce ((S.erase v.val : Finset (Cell n)) : Set (Cell n))) where
  toEquiv := {
    toFun := fun p => ⟨p.val.val,mem_erase.mpr ⟨fun he => (show p.val ≠ v from p.2)
      (Subtype.ext he), p.val.2⟩⟩
    invFun := fun p => ⟨⟨p.val,(mem_erase.mp p.2).2⟩,by
      simp only [Set.mem_compl_iff,Set.mem_singleton_iff]
      intro he
      exact (mem_erase.mp p.2).1 (congrArg Subtype.val he)⟩
    left_inv := fun p => Subtype.ext (Subtype.ext rfl)
    right_inv := fun p => Subtype.ext rfl }
  map_rel_iff' := Iff.rfl

private theorem deletionMinimal_of_min {n : ℕ} {S S₀ c : Finset (Cell n)}
    (hS : S ⊆ S₀) (hc : c ⊆ S)
    (hmin : ∀ U : Finset (Cell n), U ⊆ S₀ → c ⊆ U → ((grid n).induce (U : Set (Cell n))).Connected →
      S.card ≤ U.card) :
    DeletionMinimal ((grid n).induce (S : Set (Cell n))) (liftTerminals hc) := by
  intro v hv hdel
  have hvc : v.val ∉ c := fun h => hv ((mem_liftTerminals hc v).mpr h)
  have hsub : c ⊆ S.erase v.val := by
    intro q hq
    exact mem_erase.mpr ⟨fun h => hvc (h ▸ hq), hc hq⟩
  have hconn := (eraseIso S v).connected_iff.mp hdel
  exact (not_le_of_gt (card_erase_lt_of_mem v.2)) (hmin _ ((erase_subset _ _).trans hS) hsub hconn)

private theorem induced_edge_upper {n : ℕ} {S S₀ c : Finset (Cell n)}
    (hS : S ⊆ S₀) (hc : c ⊆ S) (hcard : c.card=4)
    (hconn : ((grid n).induce (S : Set (Cell n))).Connected)
    (hmin : ∀ U : Finset (Cell n), U ⊆ S₀ → c ⊆ U → ((grid n).induce (U : Set (Cell n))).Connected →
      S.card ≤ U.card) :
    ((grid n).induce (S : Set (Cell n))).edgeSet.ncard ≤ S.card := by
  classical
  let : Nontrivial ↥S := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [Fintype.card_coe]
    have := card_le_card hc
    omega)
  have hm := deletionMinimal_of_min hS hc hmin
  have htri (a b d : ↥S) :
      ((grid n).induce (S : Set (Cell n))).Adj a b →
      ((grid n).induce (S : Set (Cell n))).Adj b d →
      ¬ ((grid n).induce (S : Set (Cell n))).Adj a d :=
    grid_trianglefree n a.val b.val d.val
  have hcom : TwoCommon ((grid n).induce (S : Set (Cell n))) := by
    intro a b x y z hab h₁ h₂ h₃ h₄ h₅ h₆
    have hne : a.val ≠ b.val := fun h => hab (Subtype.ext h)
    rcases grid_twoCommon n a.val b.val x.val y.val z.val hne h₁ h₂ h₃ h₄ h₅ h₆ with h|h|h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h))
  simpa only [SimpleGraph.edgeFinset_card,Set.fintypeCard_eq_ncard,Fintype.card_coe,Set.ncard_coe_finset] using
    edges_le_vertices_of_minimal hconn
    ((card_liftTerminals hc).trans hcard) hm htri hcom

private theorem grid_cover {n : ℕ} {S c : Finset (Cell n)} (hc : c ⊆ S) (hcard : c.card=4)
    (hconn : ((grid n).induce (S : Set (Cell n))).Connected) :
    ∃ l : List (Cell n), GridTour c S l ∧ 2*(l.length-1) ≤ 3*(S.card-1) := by
  obtain ⟨u,hu,v,p,hcov,hlen⟩ := four_cover hconn (liftTerminals hc) ((card_liftTerminals hc).trans hcard)
  let f : ((grid n).induce (S : Set (Cell n))) →g grid n :=
    (SimpleGraph.Embedding.induce (S : Set (Cell n))).toHom
  let w := p.map f
  have hsupport : w.support = p.support.map (fun x : ↥S => x.val) := Walk.support_map f p
  refine ⟨w.support,⟨⟨u.val,(mem_liftTerminals hc u).mp hu,?_⟩,
    w.isChain_adj_support,?_,?_⟩,?_⟩
  · rw [List.head?_eq_some_head w.support_ne_nil, w.head_support]
    rfl
  · intro b hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (hsupport ▸ hb)
    exact x.2
  · intro b hb
    rw [hsupport]
    exact List.mem_map.mpr ⟨⟨b,hc hb⟩,hcov _ ((mem_liftTerminals _ _).mpr hb),rfl⟩
  · rw [Walk.length_support,Nat.add_sub_cancel,show w.length=p.length from Walk.length_map f p]
    simpa only [Set.fintypeCard_eq_ncard, Set.ncard_coe_finset] using hlen

private theorem raw_tour {n : ℕ} {hn : 0 < n} {S : Finset (Cell n)} {E : Set (ℕ × ℕ)}
    (hS : S ⊆ openCells n E) {l : List (Cell n)} (hl : GridTour (terminalSet n hn) S l) :
    IsTour n E (l.map cellVal) := by
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨u,hu,hh⟩ := hl.1
    exact ⟨cellVal u,cellVal_mem_corners.mpr hu,by simp [hh]⟩
  · exact List.isChain_map_of_isChain cellVal (fun _ _ h => grid_adj_raw.mp h) hl.2.1
  · intro q hq
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hq
    exact mem_openCells.mp (hS (hl.2.2.1 u hu))
  · intro q hq
    rw [← map_cornerCells n hn] at hq
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hq
    exact List.mem_map.mpr ⟨u,hl.2.2.2 u (List.mem_toFinset.mpr hu),rfl⟩

theorem maze_corner_bound
    (edge_lower : ∀ (n : ℕ), 2 ≤ n → ∀ S : Finset (Cell n),
      4*S.card + (boundary n \ S).card ≤
        ((grid n).induce (S : Set (Cell n))).edgeSet.ncard + 2*n^2+2*n)
    (n : ℕ) (hn : 2 ≤ n) (E : Set (ℕ × ℕ)) (hm : IsMaze n E)
    (hex : ∃ l, IsTour n E l) :
    ∃ l, IsTour n E l ∧ 9*(l.length-1) ≤ 10*n^2 := by
  have hn' : 0 < n := by omega
  obtain ⟨initial,hi⟩ := hex
  obtain ⟨S,hS,hc,hconn,hmin⟩ := minimum_connecting (exists_connected_terminals n hn' E hm hi)
  have he := edge_lower n hn S
  have hupper := induced_edge_upper hS hc (terminalSet_card n hn) hconn hmin
  have hcard : 3*S.card + (boundary n \ S).card ≤ 2*n^2+2*n := by omega
  obtain ⟨l,hl,hlen⟩ := grid_cover hc (terminalSet_card n hn) hconn
  have finish (q : List (Cell n)) (hq : GridTour (terminalSet n hn') S q)
      (hb : 9*(q.length-1) ≤ 10*n^2) : ∃ l, IsTour n E l ∧ 9*(l.length-1) ≤ 10*n^2 :=
    ⟨q.map cellVal,raw_tour hS hq,by simpa using hb⟩
  by_cases h4 : n=4
  · subst n
    norm_num at hcard ⊢
    by_cases h12 : S.card ≤ 12
    · exact finish l hl (by omega)
    · obtain ⟨q,hq,hb⟩ := perimeter4_tour S hc (by omega)
      exact finish q hq hb
  by_cases h5 : n=5
  · subst n
    norm_num at hcard ⊢
    by_cases h19 : S.card ≤ 19
    · exact finish l hl (by omega)
    · obtain ⟨q,hq,hb⟩ := perimeter5_tour S (by omega)
      exact finish q hq hb
  apply finish l hl
  have hlc : l.length-1+2 ≤ n^2+n := by omega
  by_cases hsmall : n ≤ 3
  · have hcases : n=2 ∨ n=3 := by omega
    rcases hcases with rfl|rfl <;> norm_num at hlc ⊢ <;> omega
  have h6 : 6 ≤ n := by omega
  have hf : (0:ℤ) ≤ ((n:ℤ)-6)*((n:ℤ)-3) := mul_nonneg (by omega) (by omega)
  have hli : ((l.length-1 : ℕ):ℤ)+2 ≤ (n:ℤ)^2+n := by exact_mod_cast hlc
  exact_mod_cast (show (9:ℤ)*((l.length-1 : ℕ):ℤ) ≤ 10*(n:ℤ)^2 by nlinarith [hf])

end A335753

theorem OMA.solution : type_of% @OMA.S_oeis_a335753.main := by
  apply A335753.maze_corner_bound
  intro n hn S
  simpa only [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard] using
    A335753.grid_induced_edge_bound n hn S
