import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_long_cycles_R2


/-! A unit transfer for long cycles in an odd complete graph. -/

section
/- # Modifying the two arcs of a polygon independently -/

namespace OMA.AlspachSwitch

open SimpleGraph Multiset

variable {V : Type*}

/-- Edges encountered in going from the first endpoint to the last through
the specified interior vertices. The order of traversal is forgotten. -/
def route (a : V) : List V → V → Multiset (Sym2 V)
  | [], b => {s(a,b)}
  | x :: xs, b => s(a,x) ::ₘ route x xs b

theorem route_split (a b c : V) (xs ys : List V) :
    route a (xs ++ b :: ys) c = route a xs b + route b ys c := by
  induction xs generalizing a with
  | nil => simp [route]
  | cons x xs ih => simp [route, ih]

theorem route_reverse (a b : V) (xs : List V) :
    route a xs.reverse b = route b xs a := by
  induction xs generalizing a b with
  | nil => simp [route, Sym2.eq_swap]
  | cons x xs ih =>
    rw [List.reverse_cons, route_split, ih, route, route, add_comm, singleton_add]
    congr 1
    exact Sym2.eq_swap

private theorem zip_route (a b : V) (xs : List V) :
    (List.zipWith (s(·,·)) (a :: (xs ++ [b])) (xs ++ [b]) : List (Sym2 V)) =
      (match xs with
        | [] => [s(a,b)]
        | x :: ys => s(a,x) :: List.zipWith (s(·,·)) (x :: (ys ++ [b])) (ys ++ [b])) := by
  cases xs <;> rfl

private theorem coe_zip_route (a b : V) (xs : List V) :
    (↑(List.zipWith (s(·,·)) (a :: (xs ++ [b])) (xs ++ [b])) : Multiset (Sym2 V)) =
      route a xs b := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => rw [zip_route]; exact congrArg (s(a,x) ::ₘ ·) (ih x)

/-- Turn a cyclic vertex word into a mathlib cycle, with its length and all
edge multiplicities recorded by the word. -/
theorem realize_polygon (u : V) (xs : List V) (hs : (u :: xs).Nodup) (hl : 2 ≤ xs.length) :
    ∃ C : Cycle (completeGraph V), C.length = xs.length + 1 ∧
      (C.edges : Multiset (Sym2 V)) = route u xs u := by
  have ht : (xs ++ [u]).Nodup := by
    simp [List.nodup_append]
    exact ⟨(List.nodup_cons.mp hs).2, fun _ h e => (List.nodup_cons.mp hs).1 (e ▸ h)⟩
  have chain : (u :: (xs ++ [u])).IsChain (completeGraph V).Adj := by
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      apply List.isChain_cons_cons.mpr
      exact ⟨fun e => (List.nodup_cons.mp hs).1 (List.mem_cons.mpr (Or.inl e)), ht.isChain⟩
  let p := Walk.ofSupport (u :: (xs ++ [u])) (by simp) chain
  let q : (completeGraph V).Walk u u := p.copy rfl (by simp)
  have hsup : q.support = u :: (xs ++ [u]) := by rw [show q.support = p.support from Walk.support_copy .., Walk.support_ofSupport]
  have hlen : q.length = xs.length + 1 := by
    have h := q.length_support
    rw [hsup] at h
    simp at h
    omega
  have cyc : q.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_, by omega⟩
    rw [Walk.isPath_def, q.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by omega)),
      hsup, List.tail_cons]
    exact ht
  refine ⟨⟨u, q, cyc⟩, hlen, ?_⟩
  change (q.edges : Multiset (Sym2 V)) = _
  rw [Walk.edges_eq_zipWith_support, hsup, List.tail_cons, coe_zip_route]

/-- Read a cycle at any chosen base vertex. -/
theorem read_polygon [DecidableEq V] (C : Cycle (completeGraph V)) (u : V)
    (hu : u ∈ C.walk.support) :
    ∃ xs : List V, (u :: xs).Nodup ∧ 2 ≤ xs.length ∧
      C.length = xs.length + 1 ∧ (C.edges : Multiset (Sym2 V)) = route u xs u ∧
      ∀ x, x ∈ u :: xs ↔ x ∈ C.walk.support := by
  let p := C.walk.rotate u hu
  have h := C.isCycle.rotate hu
  change p.IsCycle at h
  let xs := p.tail.support.dropLast
  have eqs : p.support = u :: (xs ++ [u]) := by
    rw [← p.cons_tail_support, ← p.support_tail_of_not_nil h.not_nil, ← p.tail.dropLast_support_concat]
  have hn := h.nodup_dropLast_support
  rw [eqs, ← List.cons_append, List.dropLast_concat] at hn
  have hl : C.length = xs.length + 1 := by
    have e := p.length_support
    rw [eqs] at e
    change C.walk.length = _
    simpa [p, Nat.add_assoc] using e.symm
  have h3 := C.isCycle.three_le_length
  change 3 ≤ C.length at h3
  refine ⟨xs, hn, by omega, hl, ?_, ?_⟩
  · change (C.walk.edges : Multiset (Sym2 V)) = _
    rw [← Multiset.coe_eq_coe.mpr (C.walk.rotate_edges u hu).perm]
    change (p.edges : Multiset (Sym2 V)) = _
    rw [Walk.edges_eq_zipWith_support, eqs, List.tail_cons, coe_zip_route]
  · intro x
    rw [← C.walk.mem_support_rotate_iff u hu]
    change _ ↔ x ∈ p.support
    simp [eqs, or_comm]

/-- The two arcs between the distinguished vertices may be reversed
independently, even when one arc consists of a single edge. -/
theorem switch_two_arcs (u v : V) (A B : List V) (h : (u :: (A ++ v :: B)).Nodup)
    (hl : 2 ≤ (A ++ v :: B).length) (i j : Bool) :
    ∃ C : Cycle (completeGraph V), C.length = (A ++ v :: B).length + 1 ∧
      (C.edges : Multiset (Sym2 V)) =
        (if i then route v A u else route u A v) +
        (if j then route u B v else route v B u) := by
  let orient (flag : Bool) (xs : List V) := if flag then xs.reverse else xs
  have perm (flag : Bool) (xs : List V) : (orient flag xs).Perm xs := by
    cases flag <;> simp [orient]
  have hp := (perm i A).append ((perm j B).cons v)
  obtain ⟨C, hlen, he⟩ := realize_polygon u _ (((hp.cons u).nodup_iff).mpr h)
    (hp.length_eq.symm ▸ hl)
  refine ⟨C, hlen.trans (congrArg (· + 1) hp.length_eq), ?_⟩
  rw [he, route_split]
  cases i <;> cases j <;> simp [orient, route_reverse]

end OMA.AlspachSwitch
end

section
/- # Endpoint labels of paired incidences -/

namespace OMA.AlspachSwitch

/-- Record the two incidences of every switchable pair, including repeats. -/
def pins {V : Type*} (pairs : List (V × V)) : List V :=
  pairs.flatMap fun p => [p.1, p.2]

end OMA.AlspachSwitch
end

section
/- # Which incidences constrain a switch on a single cycle -/

namespace OMA.AlspachSwitch

open Multiset SimpleGraph

variable {V : Type*} [DecidableEq V]

def Outside (u v x : V) : Prop := x ≠ u ∧ x ≠ v

instance (u v x : V) : Decidable (Outside u v x) := inferInstanceAs (Decidable (_ ∧ _))

/-- Number of edges from an external label to the two poles. -/
def incidence (u v x : V) (E : Multiset (Sym2 V)) : ℕ :=
  if Outside u v x then E.count s(u,x) + E.count s(v,x) else 0

theorem incidence_add (u v x : V) (E F : Multiset (Sym2 V)) :
    incidence u v x (E + F) = incidence u v x E + incidence u v x F := by
  by_cases h : Outside u v x <;> simp [incidence, h]
  omega

private theorem incidence_cross {u v a x : V} (hne : u ≠ v)
    (ha : a = u ∨ a = v) (hx : Outside u v x) (t : V) :
    incidence u v t {s(a,x)} = if x = t then 1 else 0 := by
  rcases ha with rfl | rfl <;> unfold Outside at hx <;>
    simp [incidence, Outside, count_singleton, hne, Ne.symm hne] <;> grind

private theorem incidence_same {u v a b : V}
    (h : (Outside u v a ∧ Outside u v b) ∨
      ((a = u ∨ a = v) ∧ (b = u ∨ b = v))) (t : V) :
    incidence u v t {s(a,b)} = 0 := by
  simp [incidence, Outside, count_singleton]
  unfold Outside at h
  grind

/-- All edges whose two endpoints are interior to an arc. -/
private def inner (x : V) : List V → Multiset (Sym2 V)
  | [] => 0
  | y :: ys => s(x,y) ::ₘ inner y ys

omit [DecidableEq V] in
private theorem ends_inner (a b x : V) (ys : List V) :
    route a (x :: ys) b =
      {s(a,x)} + {s(b,(x :: ys).getLast (by simp))} + inner x ys := by
  induction ys generalizing a x with
  | nil => simp [route, inner, Sym2.eq_swap]
  | cons y ys ih =>
    rw [route, ih x y]
    simp [inner, add_comm]

/-- A map of undirected edges implementing the prescribed pole exchange at
each selected external vertex. -/
structure EdgeRule (u v : V) (S : Set V) (f : Sym2 V → Sym2 V) : Prop where
  fixed (a b : V) : ((Outside u v a ∧ Outside u v b) ∨
    ((a = u ∨ a = v) ∧ (b = u ∨ b = v))) → f s(a,b) = s(a,b)
  flip (a x : V) : (a = u ∨ a = v) → Outside u v x →
    x ∈ S → f s(a,x) = s(Equiv.swap u v a,x)
  keep (a x : V) : (a = u ∨ a = v) → Outside u v x →
    x ∉ S → f s(a,x) = s(a,x)

private theorem inner_fixed {u v x : V} {S : Set V} {f : Sym2 V → Sym2 V}
    (rule : EdgeRule u v S f) (ys : List V) (h : ∀ t ∈ x :: ys, Outside u v t) :
    (inner x ys).map f = inner x ys := by
  induction ys generalizing x with
  | nil => simp [inner]
  | cons y ys ih =>
    simp only [inner, map_cons]
    rw [rule.fixed x y (Or.inl ⟨h _ (by simp), h _ (by simp)⟩),
      ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]

private theorem inner_incidence {u v x : V} (t : V) (ys : List V)
    (h : ∀ k ∈ x :: ys, Outside u v k) : incidence u v t (inner x ys) = 0 := by
  induction ys generalizing x with
  | nil => simp [inner, incidence]
  | cons y ys ih =>
    rw [inner, ← singleton_add, incidence_add,
      incidence_same (Or.inl ⟨h _ (by simp), h _ (by simp)⟩),
      ih (fun k hk => h k (List.mem_cons_of_mem _ hk)), zero_add]

def compatible (S : Set V) (ps : List (V × V)) : Prop :=
  ∀ p ∈ ps, p.1 ∈ S ↔ p.2 ∈ S

/-- An arc supplies one pair, unless it is the direct edge between poles. -/
theorem arc_pairs {u v : V} (hne : u ≠ v) (a b : V) (ha : a = u ∨ a = v)
    (hb : b = u ∨ b = v) (xs : List V) (outside : ∀ t ∈ xs, Outside u v t) :
    ∃ ps : List (V × V),
      (∀ t, (pins ps).count t = incidence u v t (route a xs b)) ∧
      ∀ (S : Set V) (f : Sym2 V → Sym2 V), EdgeRule u v S f → compatible S ps →
        ∃ i : Bool, (route a xs b).map f =
          if i then route (Equiv.swap u v a) xs (Equiv.swap u v b) else route a xs b := by
  cases xs with
  | nil =>
    refine ⟨[], fun t => ?_, fun S f rule _ => ⟨false, ?_⟩⟩
    · simp [route, pins, incidence_same (Or.inr ⟨ha, hb⟩)]
    · simp [route, rule.fixed a b (Or.inr ⟨ha, hb⟩)]
  | cons x ys =>
    let y := (x :: ys).getLast (by simp)
    have hx := outside x (by simp)
    have hy := outside y (List.getLast_mem _)
    refine ⟨[(x,y)], ?_, ?_⟩
    · intro t
      rw [ends_inner, incidence_add, incidence_add, incidence_cross hne ha hx,
        incidence_cross hne hb hy, inner_incidence t ys outside]
      by_cases e : x = t <;> by_cases e' : y = t <;> simp_all [pins, y]
    · intro S f rule hp
      have hxy : x ∈ S ↔ y ∈ S := hp (x,y) (by simp)
      by_cases sel : x ∈ S
      · refine ⟨true, ?_⟩
        simp only [if_true, ends_inner, Multiset.map_add, map_singleton]
        rw [rule.flip a x ha hx sel, rule.flip b y hb hy (hxy.mp sel),
          inner_fixed rule ys outside]
      · refine ⟨false, ?_⟩
        simp only [Bool.false_eq_true, if_false, ends_inner, Multiset.map_add, map_singleton]
        rw [rule.keep a x ha hx sel, rule.keep b y hb hy (fun h => sel (hxy.mpr h)),
          inner_fixed rule ys outside]

/-- A certificate for one cycle records exactly its two-pole incidences
and the edge maps that preserve this cycle's length. -/
def CyclePairs (u v : V) (C : Cycle (completeGraph V)) (ps : List (V × V)) : Prop :=
  (∀ t, (pins ps).count t = incidence u v t (C.edges : Multiset (Sym2 V))) ∧
  ∀ (S : Set V) (f : Sym2 V → Sym2 V), EdgeRule u v S f → compatible S ps →
    ∃ C' : Cycle (completeGraph V), C'.length = C.length ∧
      (C'.edges : Multiset (Sym2 V)) = (C.edges : Multiset (Sym2 V)).map f

private theorem cycle_pairs_rooted {u v a b : V} (hne : u ≠ v)
    (order : (a = u ∧ b = v) ∨ (a = v ∧ b = u)) (C : Cycle (completeGraph V))
    (ha : a ∈ C.walk.support) : ∃ ps, CyclePairs u v C ps := by
  have pa : a = u ∨ a = v := by tauto
  have pb : b = u ∨ b = v := by tauto
  have swapA : Equiv.swap u v a = b := by rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  have swapB : Equiv.swap u v b = a := by rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  obtain ⟨xs, nd, sz, len, ed, _⟩ := read_polygon C a ha
  by_cases present : b ∈ xs
  · obtain ⟨A, B, rfl⟩ := List.mem_iff_append.mp present
    have extA : ∀ t ∈ A, Outside u v t := by
      simp [List.nodup_append] at nd
      unfold Outside
      grind
    have extB : ∀ t ∈ B, Outside u v t := by
      simp [List.nodup_append] at nd
      unfold Outside
      grind
    obtain ⟨ps, hp, sp⟩ := arc_pairs hne a b pa pb A extA
    obtain ⟨qs, hq, sq⟩ := arc_pairs hne b a pb pa B extB
    rw [route_split] at ed
    refine ⟨ps ++ qs, ?_, ?_⟩
    · intro t
      rw [ed, incidence_add, ← hp, ← hq]
      simp [pins]
    · intro S f rule comp
      obtain ⟨i, hi⟩ := sp S f rule (fun p h => comp p (List.mem_append_left _ h))
      obtain ⟨j, hj⟩ := sq S f rule (fun p h => comp p (List.mem_append_right _ h))
      obtain ⟨C', hl, he⟩ := switch_two_arcs a b A B nd sz i j
      refine ⟨C', hl.trans len.symm, ?_⟩
      rw [ed, Multiset.map_add, hi, hj, swapA, swapB, he]
  · have ext : ∀ t ∈ xs, Outside u v t := by
      have := (List.nodup_cons.mp nd).1
      unfold Outside
      grind
    obtain ⟨ps, hp, sp⟩ := arc_pairs hne a a pa pa xs ext
    refine ⟨ps, fun t => ed ▸ hp t, ?_⟩
    intro S f rule comp
    obtain ⟨i, hi⟩ := sp S f rule comp
    rw [ed, hi, swapA]
    cases i with
    | false => exact ⟨C, rfl, ed⟩
    | true =>
      obtain ⟨C', hl, he⟩ := realize_polygon b xs
        (List.nodup_cons.mpr ⟨present, (List.nodup_cons.mp nd).2⟩) sz
      exact ⟨C', hl.trans len.symm, he⟩

theorem cycle_pairs {u v : V} (hne : u ≠ v) (C : Cycle (completeGraph V)) :
    ∃ ps, CyclePairs u v C ps := by
  by_cases hu : u ∈ C.walk.support
  · exact cycle_pairs_rooted hne (Or.inl ⟨rfl,rfl⟩) C hu
  by_cases hv : v ∈ C.walk.support
  · exact cycle_pairs_rooted hne (Or.inr ⟨rfl,rfl⟩) C hv
  have outside (a b : V) (h : s(a,b) ∈ C.edges) : Outside u v a ∧ Outside u v b := by
    have := C.walk.fst_mem_support_of_mem_edges h
    have := C.walk.snd_mem_support_of_mem_edges h
    unfold Outside
    grind
  refine ⟨[], ?_, ?_⟩
  · intro t
    have h₁ : s(u,t) ∉ C.edges := fun h => (outside _ _ h).1.1 rfl
    have h₂ : s(v,t) ∉ C.edges := fun h => (outside _ _ h).1.2 rfl
    simp [pins, incidence, h₁, h₂]
  · intro S f rule _
    refine ⟨C, rfl, ?_⟩
    conv_lhs => rw [← Multiset.map_id (C.edges : Multiset (Sym2 V))]
    apply Multiset.map_congr rfl
    intro e he
    induction e using Sym2.ind with
    | h a b => exact (rule.fixed _ _ (Or.inl (outside _ _ he))).symm

end OMA.AlspachSwitch
end

section
/- # The two ends of a switching path

In the auxiliary graph used for a two-vertex switch, each vertex has degree
at most two. Each degree-one vertex pairs with the unique other degree-one
vertex of its component. This file proves that combinatorial step. -/

namespace OMA.AlspachSwitch

open SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem connected_other_end (con : G.Connected) (bound : ∀ v, G.degree v ≤ 2)
    (x : V) (hx : G.degree x = 1) : ∃! y, y ≠ x ∧ G.degree y = 1 := by
  classical
  let ends := Finset.univ.filter (fun v => G.degree v = 1)
  have hL := con.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← G.edgeFinset_card] at hL
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun v _ =>
    show G.degree v + (if G.degree v = 1 then 1 else 0) ≤ 2 by
      split_ifs with h <;> have := bound v <;> omega)
  rw [Finset.sum_add_distrib, G.sum_degrees_eq_twice_card_edges] at hsum
  have hend : ends.card ≤ 2 := by
    simp [ends] at hsum ⊢
    omega
  obtain ⟨y, hy, k, hodd⟩ := G.exists_ne_odd_degree_of_exists_odd_degree x (by simp [hx])
  have hy1 : G.degree y = 1 := by have := bound y; omega
  have hxmem : x ∈ ends := by simp [ends, hx]
  have he := Finset.card_erase_of_mem hxmem
  have small := Finset.card_le_one.mp (by omega : (ends.erase x).card ≤ 1)
  refine ⟨y, ⟨hy, hy1⟩, ?_⟩
  rintro z ⟨hz, hz1⟩
  exact small z (by simp [ends, hz, hz1]) y (by simp [ends, hy, hy1])

theorem unique_other_end (bound : ∀ v, G.degree v ≤ 2) (x : V) (hx : G.degree x = 1) :
    ∃! y, y ≠ x ∧ G.Reachable x y ∧ G.degree y = 1 := by
  classical
  let C := G.connectedComponentMk x
  let : Fintype C := Subtype.fintype _
  have deg (v : C) : C.toSimpleGraph.degree v = G.degree v.val := by
    have hs : G.neighborSet v.val ⊆ C.supp := by
      intro w hw
      exact (ConnectedComponent.sound (show G.Adj v.val w from hw).reachable.symm).trans v.property
    convert! degree_induce_of_neighborSet_subset (v := v) hs using 1
    unfold SimpleGraph.degree
    congr 1
    ext w
    simp only [mem_neighborFinset]
    rfl
  let start : C := ⟨x, rfl⟩
  obtain ⟨y, ⟨hne, hy⟩, unique⟩ := connected_other_end C.toSimpleGraph C.connected_toSimpleGraph
    (fun v => (deg v).trans_le (bound _)) start ((deg start).trans hx)
  refine ⟨y.val, ⟨fun e => hne (Subtype.ext e), C.reachable_of_mem_supp start.property y.property,
    (deg y).symm.trans hy⟩, ?_⟩
  rintro z ⟨hz, hr, hz1⟩
  let z' : C := ⟨z, ConnectedComponent.sound hr.symm⟩
  exact congrArg Subtype.val (unique z' ⟨fun e => hz (congrArg Subtype.val e), (deg z').trans hz1⟩)

end OMA.AlspachSwitch
end

section
/- # Switching paired incidences of a cycle packing -/

namespace OMA.AlspachSwitch

open SimpleGraph

/-- Each switchable pair has two distinct incidences. Their external vertex labels
may coincide, and different pairs may have the same labels. Keeping the
incidences as vertices represents both possibilities in a simple graph. -/
private def incidenceGraph {V D : Type*} (label : D → V) (mate : D → D)
    (inv : Function.Involutive mate) (free : ∀ d, mate d ≠ d) : SimpleGraph (V ⊕ D) where
  Adj a b := match a, b with
    | .inl _, .inl _ => False
    | .inl x, .inr d | .inr d, .inl x => label d = x
    | .inr c, .inr d => mate c = d
  symm := by
    constructor
    rintro (_ | a) (_ | b) h <;> try exact h
    change mate a = b at h
    subst b
    exact inv a
  loopless := by
    constructor
    rintro (_ | d)
    · exact id
    · exact free d

/-- A union of entire switchable pairs meets exactly two vertices of
multiplicity one, one of which can be prescribed. -/
theorem select_pairs {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (label : D → V) (mate : D → D) (inv : Function.Involutive mate)
    (free : ∀ d, mate d ≠ d)
    (count : V → ℕ) (hc : ∀ v, count v = (Finset.univ.filter (label · = v)).card)
    (bound : ∀ v, count v ≤ 2) (w : V) (hw : count w = 1) :
    ∃ z : V, z ≠ w ∧ count z = 1 ∧ ∃ S : Set V,
      (∀ d, label d ∈ S ↔ label (mate d) ∈ S) ∧
      ∀ x, count x = 1 → (x ∈ S ↔ x = w ∨ x = z) := by
  classical
  let G := incidenceGraph label mate inv free
  have left (v : V) : G.degree (.inl v) = count v := by
    have h : G.neighborFinset (.inl v) =
        (Finset.univ.filter (label · = v)).map (Function.Embedding.inr) := by
      ext x
      cases x <;> rw [SimpleGraph.mem_neighborFinset] <;> simp [G, incidenceGraph]
    rw [← G.card_neighborFinset_eq_degree, h, Finset.card_map, ← hc]
  have right (d : D) : G.degree (.inr d) = 2 := by
    have h : G.neighborFinset (.inr d) = {Sum.inl (label d), Sum.inr (mate d)} := by
      ext x
      cases x <;> rw [SimpleGraph.mem_neighborFinset] <;> simp [G, incidenceGraph, eq_comm]
    rw [← G.card_neighborFinset_eq_degree, h]
    simp
  have hb : ∀ v, G.degree v ≤ 2 := by
    rintro (x | d)
    · exact (left x).trans_le (bound x)
    · exact (right d).le
  obtain ⟨y, ⟨hne, hr, hy⟩, unique⟩ := unique_other_end G hb (.inl w) ((left w).trans hw)
  cases y with
  | inr d => simp [right] at hy
  | inl z =>
    refine ⟨z, fun h => hne (congrArg Sum.inl h), (left z).symm.trans hy,
      {x | G.Reachable (.inl w) (.inl x)}, ?_, ?_⟩
    · intro d
      have h₁ : G.Adj (.inl (label d)) (.inr d) := rfl
      have h₂ : G.Adj (.inr d) (.inr (mate d)) := rfl
      have h₃ : G.Adj (.inr (mate d)) (.inl (label (mate d))) := rfl
      have h := (h₁.reachable.trans h₂.reachable).trans h₃.reachable
      exact ⟨(·.trans h), (·.trans h.symm)⟩
    · intro x hx
      constructor
      · intro h
        by_cases e : x = w
        · exact Or.inl e
        · exact Or.inr (Sum.inl.inj (unique (.inl x) ⟨fun q => e (Sum.inl.inj q), h,
              (left x).trans hx⟩))
      · rintro (rfl | rfl)
        · exact Reachable.rfl
        · exact hr

private def pinAt {V : Type*} (pairs : List (V × V)) (d : Fin pairs.length × Bool) : V :=
  if d.2 then pairs[d.1].1 else pairs[d.1].2

private theorem pin_fiber {V : Type*} [DecidableEq V] (pairs : List (V × V)) (v : V) :
    (Finset.univ.filter (fun d => pinAt pairs d = v)).card = (pins pairs).count v := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  induction pairs with
  | nil => simp [pins]
  | cons p ps ih =>
    erw [Fin.sum_univ_succ (n := ps.length) (fun x => ∑ y : Bool, if pinAt (p :: ps) (x, y) = v then 1 else 0)]
    simp only [pinAt, Fin.getElem_fin, List.getElem_cons_succ, Fin.val_succ,
      Fin.val_zero, List.getElem_cons_zero] at ih ⊢
    rw [ih]
    by_cases h₁ : p.1 = v <;> by_cases h₂ : p.2 = v <;>
      simp [pins, h₁, h₂] <;> omega

theorem select_from_list {V : Type*} [Fintype V] [DecidableEq V] (pairs : List (V × V))
    (bound : ∀ x, (pins pairs).count x ≤ 2) (w : V) (hw : (pins pairs).count w = 1) :
    ∃ z, z ≠ w ∧ (pins pairs).count z = 1 ∧ ∃ S : Set V,
      (∀ p ∈ pairs, p.1 ∈ S ↔ p.2 ∈ S) ∧
      ∀ x, (pins pairs).count x = 1 → (x ∈ S ↔ x = w ∨ x = z) := by
  let mate (d : Fin pairs.length × Bool) := (d.1, !d.2)
  obtain ⟨z, hne, hz, S, hp, hs⟩ := select_pairs (pinAt pairs) mate
    (by rintro ⟨i,b⟩; cases b <;> rfl)
    (by rintro ⟨i,b⟩; cases b <;> simp [mate]) _ (fun x => (pin_fiber pairs x).symm)
    bound w hw
  refine ⟨z, hne, hz, S, ?_, hs⟩
  intro p h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact hp (⟨i, hi⟩, true)



open Multiset

variable {V : Type*} [DecidableEq V]

abbrev Family (V : Type*) := Multiset (Cycle (completeGraph V))

def covered (P : Family V) : Multiset (Sym2 V) :=
  P.bind fun C => (C.edges : Multiset (Sym2 V))

private theorem family_pairs {u v : V} (hne : u ≠ v) (P : Family V) :
    ∃ ps : List (V × V), (∀ x, (pins ps).count x = incidence u v x (covered P)) ∧
      ∀ (S : Set V) (f : Sym2 V → Sym2 V), EdgeRule u v S f → compatible S ps →
        ∃ P' : Family V, P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
          covered P' = (covered P).map f := by
  induction P using Multiset.induction_on with
  | empty => exact ⟨[], by simp [pins, incidence, covered], fun _ _ _ _ => ⟨0, by simp, by simp [covered]⟩⟩
  | cons C P ih =>
    obtain ⟨ps, hc, sc⟩ := cycle_pairs hne C
    obtain ⟨qs, hp, sp⟩ := ih
    refine ⟨ps ++ qs, ?_, ?_⟩
    · intro x
      simp only [covered, cons_bind, incidence_add, ← hc, show incidence u v x
        (P.bind fun c => (c.edges : Multiset (Sym2 V))) = (pins qs).count x from (hp x).symm]
      simp [pins]
    · intro S f rule comp
      obtain ⟨C', hC', eC'⟩ := sc S f rule (fun p h => comp p (List.mem_append_left _ h))
      obtain ⟨P', hP', eP'⟩ := sp S f rule (fun p h => comp p (List.mem_append_right _ h))
      exact ⟨C' ::ₘ P', by simp [hC', hP'], by
        simp only [covered, cons_bind, Multiset.map_add] at *
        rw [eC', eP']⟩

noncomputable def edgeSwap (u v : V) (S : Set V) (e : Sym2 V) : Sym2 V := by
  classical
  exact if ∃ x ∈ e, Outside u v x ∧ x ∈ S then e.map (Equiv.swap u v) else e

theorem edgeSwap_rule (u v : V) (S : Set V) : EdgeRule u v S (edgeSwap u v S) := by
  classical
  constructor
  · intro a b h
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp [edgeSwap, Equiv.swap_apply_of_ne_of_ne ha.1 ha.2, Equiv.swap_apply_of_ne_of_ne hb.1 hb.2]
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [edgeSwap, Outside]
  · intro a x ha hx hs
    rw [edgeSwap, if_pos ⟨x, Sym2.mem_mk_right .., hx, hs⟩, Sym2.map_mk,
      Equiv.swap_apply_of_ne_of_ne hx.1 hx.2]
  · intro a x ha hx hs
    rw [edgeSwap, if_neg]
    rintro ⟨t, ht, ht', st⟩
    rcases Sym2.mem_iff.mp ht with rfl | rfl
    · rcases ha with rfl | rfl <;> simp [Outside] at ht'
    · exact hs st

theorem edgeSwap_involutive (u v : V) (S : Set V) :
    Function.Involutive (edgeSwap u v S) := by
  classical
  let g := Equiv.swap u v
  have outside (x : V) : Outside u v (g x) ↔ Outside u v x := by
    by_cases e : x = u
    · simp [g, e, Outside]
    by_cases e' : x = v
    · simp [g, e', Outside]
    simp [g, Equiv.swap_apply_of_ne_of_ne e e']
  intro e
  let sel (e : Sym2 V) := ∃ x ∈ e, Outside u v x ∧ x ∈ S
  have he : sel (e.map g) ↔ sel e := by
    constructor
    · rintro ⟨x, hx, ho, hs⟩
      obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.mp hx
      have h := (outside y).mp ho
      exact ⟨y, hy, h, by simpa [g, Equiv.swap_apply_of_ne_of_ne h.1 h.2] using hs⟩
    · rintro ⟨x, hx, ho, hs⟩
      exact ⟨x, Sym2.mem_map.mpr ⟨x, hx, Equiv.swap_apply_of_ne_of_ne ho.1 ho.2⟩, ho, hs⟩
  by_cases h : sel e
  · have step : edgeSwap u v S e = e.map g := if_pos h
    rw [step, edgeSwap, if_pos (he.mpr h)]
    induction e using Sym2.ind with
    | h a b => simp [g]
  · have step : edgeSwap u v S e = e := if_neg h
    rw [step, step]

theorem switch_count {u v : V} (S : Set V) (E : Multiset (Sym2 V)) (e : Sym2 V) :
    (E.map (edgeSwap u v S)).count e = E.count (edgeSwap u v S e) := by
  let f := edgeSwap u v S
  have inv := edgeSwap_involutive u v S
  exact (congrArg (fun k => (E.map f).count k) (inv e)).symm.trans
    (count_map_eq_count' f E inv.injective (f e))

private theorem equal_swap_image {u v : V} (E : Multiset (Sym2 V)) (hE : E.Nodup)
    (S T : Set V) (same : ∀ x, incidence u v x E = 1 → (x ∈ S ↔ x ∈ T)) :
    E.map (edgeSwap u v S) = E.map (edgeSwap u v T) := by
  classical
  let rS := edgeSwap_rule u v S
  let rT := edgeSwap_rule u v T
  have cross (a x : V) (ha : a = u ∨ a = v) (hx : Outside u v x) :
      E.count (edgeSwap u v S s(a,x)) = E.count (edgeSwap u v T s(a,x)) := by
    by_cases e : incidence u v x E = 1
    · by_cases h : x ∈ S
      · rw [rS.flip _ _ ha hx h, rT.flip _ _ ha hx ((same x e).mp h)]
      · rw [rS.keep _ _ ha hx h, rT.keep _ _ ha hx (fun h' => h ((same x e).mpr h'))]
    · have h₁ := nodup_iff_count_le_one.mp hE s(u,x)
      have h₂ := nodup_iff_count_le_one.mp hE s(v,x)
      simp [incidence, hx] at e
      have eq : E.count s(u,x) = E.count s(v,x) := by omega
      by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;>
        simp only [rS.flip _ _ ha hx, rT.flip _ _ ha hx, rS.keep _ _ ha hx,
          rT.keep _ _ ha hx, hs, ht, not_false_eq_true] <;>
        rcases ha with rfl | rfl <;> simp_all
  ext e
  rw [switch_count, switch_count]
  induction e using Sym2.ind with
  | h a b =>
    by_cases ha : Outside u v a <;> by_cases hb : Outside u v b
    · rw [rS.fixed _ _ (Or.inl ⟨ha,hb⟩), rT.fixed _ _ (Or.inl ⟨ha,hb⟩)]
    · rw [Sym2.eq_swap (a := a)]
      exact cross b a (by unfold Outside at hb; tauto) ha
    · exact cross a b (by unfold Outside at ha; tauto) hb
    · have both : (a = u ∨ a = v) ∧ (b = u ∨ b = v) := by unfold Outside at *; tauto
      rw [rS.fixed _ _ (Or.inr both), rT.fixed _ _ (Or.inr both)]

/-- The packing switch. At an external vertex, incidence one means that exactly
one of its two edges to the poles belongs to the packing. The new packing
exchanges those two edges at the prescribed vertex and at one other such vertex. -/
theorem packing_switch [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (pack : (covered P).Nodup) (w : V) (hw : incidence u v w (covered P) = 1) :
    ∃ z, z ≠ w ∧ incidence u v z (covered P) = 1 ∧
      ∃ P' : Family V, (covered P').Nodup ∧ P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
        covered P' = (covered P).map (edgeSwap u v {w,z}) := by
  obtain ⟨ps, hc, hp⟩ := family_pairs hne P
  have bound (x : V) : (pins ps).count x ≤ 2 := by
    rw [hc, incidence]
    have h₁ := nodup_iff_count_le_one.mp pack s(u,x)
    have h₂ := nodup_iff_count_le_one.mp pack s(v,x)
    split <;> omega
  obtain ⟨z, hzw, hz, S, comp, ends⟩ := select_from_list ps bound w ((hc w).trans hw)
  obtain ⟨P', hl, he⟩ := hp S _ (edgeSwap_rule u v S) comp
  refine ⟨z, hzw, (hc z).symm.trans hz, P', ?_, hl, he.trans ?_⟩
  · rw [he, nodup_map_iff_of_injective (edgeSwap_involutive u v S).injective]
    exact pack
  · apply equal_swap_image _ pack
    intro x hx
    simpa using ends x ((hc x).trans hx)

end OMA.AlspachSwitch
end

section
/- # Removing cycles, switching the leave, and restoring a decomposition -/

namespace OMA.AlspachSwitch

open Multiset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev allEdges (V : Type*) [Fintype V] [DecidableEq V] : Multiset (Sym2 V) :=
  (completeGraph V).edgeFinset.val

private theorem full_count (a b : V) :
    (allEdges V).count s(a,b) = if a = b then 0 else 1 := by
  by_cases h : a = b
  · simp [allEdges, h]
  · rw [if_neg h]
    exact nodup_iff_count_eq_one.mp (completeGraph V).edgeFinset.nodup _ (mem_edgeFinset.mpr h)

private theorem full_swap (u v : V) (S : Set V) : (allEdges V).map (edgeSwap u v S) = allEdges V := by
  classical
  apply Multiset.ext.mpr
  intro e
  rw [switch_count]
  induction e using Sym2.ind with
  | h a b =>
    rw [edgeSwap]
    split
    · simp [Sym2.map_mk, full_count]
    · rfl

/-- Perform a switch directly on the leave, described by an edge multiset. -/
theorem switch_leave {u v : V} (hne : u ≠ v) (P : Family V) (E : Multiset (Sym2 V))
    (full : covered P + E = allEdges V) (w : V) (hw : incidence u v w E = 1) :
    ∃ z, z ≠ w ∧ incidence u v z E = 1 ∧ ∃ P' : Family V,
      P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧ covered P' + E.map (edgeSwap u v {w,z}) = allEdges V := by
  have pack : (covered P).Nodup :=
    by
      apply nodup_iff_count_le_one.mpr
      intro e
      have h := nodup_iff_count_le_one.mp (completeGraph V).edgeFinset.nodup e
      change (allEdges V).count e ≤ 1 at h
      rw [← full, count_add] at h
      omega
  have diff (x : V) : incidence u v x E = 1 ↔ incidence u v x (covered P) = 1 := by
    by_cases hx : Outside u v x
    · have h := congrArg (incidence u v x) full
      rw [incidence_add] at h
      have ht : incidence u v x (allEdges V) = 2 := by
        simp [incidence, hx, full_count, Ne.symm hx.1, Ne.symm hx.2]
      omega
    · simp [incidence, hx]
  obtain ⟨z, hz, h1, P', _, hl, hp⟩ := packing_switch hne P pack w ((diff w).mp hw)
  exact ⟨z, hz, (diff z).mpr h1, P', hl, by rw [hp, ← Multiset.map_add, full, full_swap]⟩

end OMA.AlspachSwitch
end

section
/- # A one-switch construction for the four-cycle flower

The two cycles have words 0123 and 04567 followed by an arbitrary return
path from 7 to 0. Poles 2 and 6 are outside that return path. This finite
certificate checks the edges on the named vertices for every possible partner.
-/

namespace OMA.AlspachSwitch

open Multiset

/-- A decidable version of the switch on explicit pairs, used by the kernel
to check a finite configuration. -/
def pairSwitch {V : Type*} [DecidableEq V] (u v w z : V) : Sym2 V → Sym2 V :=
  Sym2.lift ⟨fun a b =>
    if a = w ∨ a = z ∨ b = w ∨ b = z then s(Equiv.swap u v a, Equiv.swap u v b) else s(a,b),
    fun a b => by
      dsimp only
      by_cases h : a = w ∨ a = z ∨ b = w ∨ b = z
      · rw [if_pos h, if_pos (by tauto), Sym2.eq_swap]
      · rw [if_neg h, if_neg (by tauto), Sym2.eq_swap]⟩

theorem map_route {V W : Type*} (f : V → W) (a b : V) (xs : List V) :
    (route a xs b).map (Sym2.map f) = route (f a) (xs.map f) (f b) := by
  induction xs generalizing a with
  | nil => simp [route]
  | cons x xs ih => simp [route, ih]

theorem pairSwitch_embed {V W : Type*} [DecidableEq V] [DecidableEq W] (f : V ↪ W)
    (u v w z : V) (E : Multiset (Sym2 V)) :
    (E.map (Sym2.map f)).map (pairSwitch (f u) (f v) (f w) (f z)) =
      (E.map (pairSwitch u v w z)).map (Sym2.map f) := by
  have natural (x : V) : (Equiv.swap (f u) (f v)) (f x) = f (Equiv.swap u v x) := by
    by_cases hx : x = u <;> by_cases hy : x = v <;> simp [Equiv.swap_apply_def, hx, hy, f.injective.eq_iff]
  simp only [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro e _
  induction e using Sym2.ind with
  | h a b =>
    simp only [Function.comp_apply, Sym2.map_mk, pairSwitch, Sym2.lift_mk,
      f.injective.eq_iff]
    split <;> simp [natural]

end OMA.AlspachSwitch
end

section
/- # Switching on a finite labelled part of a leave -/

namespace OMA.AlspachSwitch

open Multiset SimpleGraph

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

theorem incidence_embed (f : V ↪ W) (u v x : V) (E : Multiset (Sym2 V)) :
    incidence (f u) (f v) (f x) (E.map (Sym2.map f)) = incidence u v x E := by
  have out : Outside (f u) (f v) (f x) ↔ Outside u v x := by
    simp [Outside]
  unfold incidence
  simp only [out]
  split <;> try rfl
  exact congrArg₂ (· + ·)
    (count_map_eq_count' _ E (Sym2.map.injective f.injective) s(u,x))
    (count_map_eq_count' _ E (Sym2.map.injective f.injective) s(v,x))

omit [DecidableEq V] in
theorem no_incidence_off_image (f : V ↪ W) (u v : V) (x : W) (hx : x ∉ Set.range f)
    (E : Multiset (Sym2 V)) :
    incidence (f u) (f v) x (E.map (Sym2.map f)) = 0 := by
  have no (a : V) : s(f a,x) ∉ E.map (Sym2.map f) := by
    rintro h
    obtain ⟨e, _, he⟩ := Multiset.mem_map.mp h
    have hm : x ∈ e.map f := he ▸ Sym2.mem_mk_right ..
    obtain ⟨b, _, e⟩ := Sym2.mem_map.mp hm
    exact hx ⟨b,e⟩
  simp [incidence, count_eq_zero_of_notMem (no u), count_eq_zero_of_notMem (no v)]

theorem pairSwitch_eq {u v w z : V} (hw : Outside u v w) (hz : Outside u v z) :
    edgeSwap u v {w,z} = pairSwitch u v w z := by
  funext e
  induction e using Sym2.ind with
  | h a b =>
    simp only [edgeSwap, Sym2.mem_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      pairSwitch, Sym2.lift_mk, Sym2.map_mk]
    split <;> split <;> first | rfl | grind

theorem route_avoids_poles {u v a b : V} (xs : List V) (ha : Outside u v a)
    (hb : Outside u v b) (hx : ∀ t ∈ xs, Outside u v t) :
    (∀ x, incidence u v x (route a xs b) = 0) ∧
      ∀ S : Set V, (route a xs b).map (edgeSwap u v S) = route a xs b := by
  have one (i j : V) (hi : Outside u v i) (hj : Outside u v j) (x : V) :
      incidence u v x {s(i,j)} = 0 := by
    simp [incidence, Outside, count_singleton]
    unfold Outside at hi hj
    grind
  induction xs generalizing a with
  | nil =>
    exact ⟨one _ _ ha hb, fun S => by simp [route, (edgeSwap_rule u v S).fixed a b (Or.inl ⟨ha,hb⟩)]⟩
  | cons c cs ih =>
    have hc := hx c (by simp)
    obtain ⟨h₁, h₂⟩ := ih hc (fun t ht => hx t (List.mem_cons_of_mem _ ht))
    refine ⟨fun x => ?_, fun S => ?_⟩
    · rw [route, ← singleton_add, incidence_add, one _ _ ha hc, h₁, zero_add]
    · rw [route, map_cons, (edgeSwap_rule u v S).fixed _ _ (Or.inl ⟨ha,hc⟩), h₂]

/-- Switch a finite core. The untouched remainder has no incidence at either
pole. Hence every possible partner lies in the embedded copy. -/
theorem embedded_switch [Fintype W] (f : V ↪ W) (u v w : V) (hne : u ≠ v)
    (E : Multiset (Sym2 V)) (hw : incidence u v w E = 1) (D : Multiset (Sym2 W))
    (clear : ∀ t, incidence (f u) (f v) t D = 0)
    (fixed : ∀ S, D.map (edgeSwap (f u) (f v) S) = D)
    (P : Family W) (full : covered P + (E.map (Sym2.map f) + D) = allEdges W) :
    ∃ z, z ≠ w ∧ incidence u v z E = 1 ∧ ∃ P' : Family W,
      P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered P' + ((E.map (pairSwitch u v w z)).map (Sym2.map f) + D) = allEdges W := by
  have h (t : V) : incidence (f u) (f v) (f t) (E.map (Sym2.map f) + D) = incidence u v t E := by
    rw [incidence_add, clear, incidence_embed, Nat.add_zero]
  obtain ⟨x, hne', hx, P', hl, hf⟩ := switch_leave (fun e => hne (f.injective e)) P _ full (f w)
    ((h w).trans hw)
  have inside : x ∈ Set.range f := by
    by_contra off
    rw [incidence_add, clear, no_incidence_off_image f u v x off E] at hx
    omega
  obtain ⟨z, rfl⟩ := inside
  have hz := (h z).symm.trans hx
  have out (t : V) (ht : incidence u v t E = 1) : Outside (f u) (f v) (f t) := by
    have base : Outside u v t := by
      by_contra bad
      simp [incidence, bad] at ht
    exact ⟨fun e => base.1 (f.injective e), fun e => base.2 (f.injective e)⟩
  refine ⟨z, fun e => hne' (congrArg f e), hz, P', hl, ?_⟩
  rwa [Multiset.map_add, fixed, pairSwitch_eq (out w hw) (out z hz), pairSwitch_embed] at hf

end OMA.AlspachSwitch
end

section
/- # Equalising two cycle lengths or shifting a shared vertex -/

namespace OMA.AlspachSwitch

open Multiset SimpleGraph

/-- The smaller cycle uses 2,0,3 and the larger uses 4,0,1,5.
The remaining two paths may have arbitrary length and may intersect. -/
private abbrev shiftCore : Multiset (Sym2 (Fin 6)) :=
  route 2 [0] 3 + route 4 [0,1] 5

theorem shift_or_equalise {n : ℕ} (f : Fin 6 ↪ Fin n) (A B : List (Fin n))
    (ndA : (f 2 :: f 0 :: f 3 :: A).Nodup) (fresh : f 1 ∉ A)
    (ndB : (f 4 :: f 0 :: f 1 :: f 5 :: B).Nodup)
    (P : Family (Fin n))
    (full : covered P + (shiftCore.map (Sym2.map f) +
      (route (f 3) A (f 2) + route (f 5) B (f 4))) = allEdges (Fin n)) :
    (∃ C : Family (Fin n), covered C = allEdges (Fin n) ∧
      C.map SimpleGraph.Cycle.length = (A.length+4) ::ₘ (B.length+3) ::ₘ P.map SimpleGraph.Cycle.length) ∨
    (∃ Q : Family (Fin n), Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered Q + ((route (2 : Fin 6) [1] 3 + route 4 [0,1] 5).map (Sym2.map f) +
        (route (f 3) A (f 2) + route (f 5) B (f 4))) = allEdges (Fin n)) := by
  have ha : f 0 ∉ A := fun h => (List.nodup_cons.mp (List.nodup_cons.mp ndA).2).1 (by simp [h])
  have hb : f 0 ∉ B := fun h => (List.nodup_cons.mp (List.nodup_cons.mp ndB).2).1 (by simp [h])
  have hb' : f 1 ∉ B := fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp ndB).2).2).1 (by simp [h])
  have ext (i : Fin 6) (h₁ : i ≠ 0) (h₂ : i ≠ 1) : Outside (f 0) (f 1) (f i) :=
    ⟨fun e => h₁ (f.injective e),fun e => h₂ (f.injective e)⟩
  obtain ⟨a₀,a₁⟩ := route_avoids_poles A (ext 3 (by decide) (by decide))
    (ext 2 (by decide) (by decide)) (fun t ht => ⟨fun e => ha (e ▸ ht),fun e => fresh (e ▸ ht)⟩)
  obtain ⟨b₀,b₁⟩ := route_avoids_poles B (ext 5 (by decide) (by decide))
    (ext 4 (by decide) (by decide)) (fun t ht => ⟨fun e => hb (e ▸ ht),fun e => hb' (e ▸ ht)⟩)
  obtain ⟨z,hz,hi,Q,lQ,hQ⟩ := embedded_switch f 0 1 2 (by decide) shiftCore (by decide) _
    (fun t => by rw [incidence_add,a₀,b₀,zero_add])
    (fun S => by rw [Multiset.map_add,a₁,b₁]) P full
  have partners : ∀ i : Fin 6, i ≠ 2 → incidence 0 1 i shiftCore = 1 → i=3 ∨ i=4 ∨ i=5 := by decide
  rcases partners z hz hi with h|h
  · subst z
    right
    exact ⟨Q,lQ,(show shiftCore.map (pairSwitch 0 1 2 3) = route 2 [1] 3 + route 4 [0,1] 5 by decide) ▸ hQ⟩
  · left
    obtain ⟨s,hs,he⟩ : ∃ s : Fin 6, (s=0 ∨ s=1) ∧ shiftCore.map (pairSwitch 0 1 2 z) =
        route 2 [1,0] 3 + route 4 [s] 5 := by
      rcases h with rfl|rfl
      · exact ⟨1,Or.inr rfl,by decide⟩
      · exact ⟨0,Or.inl rfl,by decide⟩
    have n₁ : (f 2 :: f 1 :: f 0 :: f 3 :: A).Nodup := by
      simp_all [List.nodup_cons]
    have n₂ : (f 4 :: f s :: f 5 :: B).Nodup := by
      rcases hs with rfl|rfl <;> simp_all [List.nodup_cons]
    obtain ⟨C,hC,eC⟩ := realize_polygon (f 2) (f 1 :: f 0 :: f 3 :: A) n₁ (by simp)
    obtain ⟨D,hD,eD⟩ := realize_polygon (f 4) (f s :: f 5 :: B) n₂ (by simp)
    refine ⟨C ::ₘ D ::ₘ Q,?_,?_⟩
    · rw [he,Multiset.map_add,map_route,map_route] at hQ
      simp only [covered,cons_bind] at hQ ⊢
      rw [eC,eD,show route (f 2) (f 1 :: f 0 :: f 3 :: A) (f 2) =
        route (f 2) [f 1,f 0] (f 3) + route (f 3) A (f 2) from route_split (f 2) (f 3) (f 2) [f 1,f 0] A,
        show route (f 4) (f s :: f 5 :: B) (f 4) =
        route (f 4) [f s] (f 5) + route (f 5) B (f 4) from route_split (f 4) (f 5) (f 4) [f s] B]
      simp only [List.map_cons,List.map_nil] at hQ
      convert hQ using 1
      ac_rfl
    · simp [hC,hD,lQ]

end OMA.AlspachSwitch
end

section
namespace OMA.AlspachSwitch

open Multiset SimpleGraph

/-- Slide a common vertex of the two polygons one position along the second
polygon, or equalise immediately. Only the new vertex must be private.
The neighbors from the two words need not be distinct from each other. -/
theorem adjacent_slide {n : ℕ} (p u q b v w : Fin n) (A B : List (Fin n))
    (ndA : (p :: u :: q :: A).Nodup) (ndB : (b :: u :: v :: w :: B).Nodup)
    (fresh : v ∉ p :: u :: q :: A) (P : Family (Fin n))
    (full : covered P + (route p (u :: q :: A) p + route b (u :: v :: w :: B) b) =
      allEdges (Fin n)) :
    (∃ C : Family (Fin n), covered C = allEdges (Fin n) ∧ C.map SimpleGraph.Cycle.length =
      (A.length + 4) ::ₘ (B.length + 3) ::ₘ P.map SimpleGraph.Cycle.length) ∨
    (∃ Q : Family (Fin n), Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered Q + (route p (v :: q :: A) p + route b (u :: v :: w :: B) b) = allEdges (Fin n)) := by
  have ndB' : (b :: u :: w :: B).Nodup := by simp_all [List.nodup_cons]
  have direct (xs : List (Fin n)) (nd : (p :: xs).Nodup) (sz : xs.length = A.length + 3)
      (edges : route p xs p + route b (u :: w :: B) b =
        route p (u :: q :: A) p + route b (u :: v :: w :: B) b) :
      ∃ C : Family (Fin n), covered C = allEdges (Fin n) ∧ C.map SimpleGraph.Cycle.length =
        (A.length + 4) ::ₘ (B.length + 3) ::ₘ P.map SimpleGraph.Cycle.length := by
    obtain ⟨C,lc,ec⟩ := realize_polygon p xs nd (by omega)
    obtain ⟨D,ld,ed⟩ := realize_polygon b (u :: w :: B) ndB' (by simp)
    refine ⟨C ::ₘ D ::ₘ P,?_,by simp [lc,ld,sz]⟩
    simp only [covered,cons_bind]
    rw [ec,ed]
    convert full using 1
    rw [←edges]
    ac_rfl
  by_cases wp : w = p
  · subst w
    left
    apply direct (v :: u :: q :: A) (by simp_all [List.nodup_cons]; grind) (by simp)
    simp only [route,← singleton_add]
    rw [show s(p,v) = s(v,p) from Sym2.eq_swap,show s(v,u) = s(u,v) from Sym2.eq_swap,
      show s(p,u) = s(u,p) from Sym2.eq_swap]
    ac_rfl
  by_cases wq : w = q
  · subst w
    left
    apply direct (u :: v :: q :: A) (by simp_all [List.nodup_cons]; grind) (by simp)
    simp only [route,← singleton_add]
    ac_rfl
  have separate (t) (ht : t = p ∨ t = q) : b ≠ t := by
    intro eq
    have bound := nodup_iff_count_le_one.mp (completeGraph (Fin n)).edgeFinset.nodup s(b,u)
    change (allEdges _).count s(b,u) ≤ 1 at bound
    rw [←full,count_add,count_add] at bound
    have h₁ : s(b,u) ∈ route p (u :: q :: A) p := by
      rcases ht with rfl|rfl <;> simp [eq,route,Sym2.eq_swap]
    have h₂ : s(b,u) ∈ route b (u :: v :: w :: B) b := by simp [route]
    have := count_pos.mpr h₁
    have := count_pos.mpr h₂
    omega
  have labels : [u,v,p,q,b,w].Nodup := by
    have := separate p (Or.inl rfl)
    have := separate q (Or.inr rfl)
    simp [List.nodup_cons] at *; grind
  let f : Fin 6 ↪ Fin n := ⟨[u,v,p,q,b,w].get,labels.injective_get⟩
  have form (t) : route p (t :: q :: A) p = route p [t] q + route q A p :=
    route_split p q p [t] A
  have formB : route b (u :: v :: w :: B) b = route b [u,v] w + route w B b :=
    route_split b w b [u,v] B
  rw [form,formB] at full
  have input : covered P + ((route (2 : Fin 6) [0] 3 + route 4 [0,1] 5).map (Sym2.map f) +
      (route (f 3) A (f 2) + route (f 5) B (f 4))) = allEdges (Fin n) := by
    rw [Multiset.map_add,map_route,map_route]
    change covered P + ((route p [u] q + route b [u,v] w) + (route q A p + route w B b)) = _
    convert full using 1; ac_rfl
  obtain done|⟨Q,lQ,hQ⟩ := shift_or_equalise f A B ndA (by simpa [f] using
    (show v ∉ A from fun h => fresh (by simp [h]))) ndB P input
  · exact Or.inl done
  · refine Or.inr ⟨Q,lQ,?_⟩
    rw [Multiset.map_add,map_route,map_route] at hQ
    change covered Q + ((route p [v] q + route b [u,v] w) + (route q A p + route w B b)) = _ at hQ
    rw [form,formB]
    convert hQ using 1; ac_rfl

end OMA.AlspachSwitch
end

section
/- # Sliding a shared vertex in an actual decomposition -/

namespace OMA.AlspachSwitch

open Multiset SimpleGraph

private theorem split_ends {V : Type*} (L : List V) (h : 2 ≤ L.length) :
    ∃ q M p, L = q :: (M ++ [p]) := by
  obtain ⟨q,W,rfl⟩ := List.exists_cons_of_ne_nil (show L ≠ [] by rintro rfl; simp at h)
  obtain ⟨p,M,e⟩ := List.exists_cons_of_ne_nil (show W.reverse ≠ [] by simp; rintro rfl; simp at h)
  exact ⟨q,M.reverse,p,by simpa using congrArg (fun w => q :: w.reverse) e⟩

private theorem rotate_word {V} (u p : V) (L : List V) :
    route u (L ++ [p]) u = route p (u :: L) p := by
  rw [route_split u p u L [],route,route,←singleton_add,add_comm]

private theorem touches {V} (x y u v : V) (L : List V) (he : s(u,v) ∈ route x L y) :
    u ∈ x :: (L ++ [y]) := by
  induction L generalizing x with
  | nil => simp [route] at he ⊢; grind
  | cons t L ih =>
    rcases Multiset.mem_cons.mp he with h|h
    · simp at h ⊢; grind
    · exact List.mem_cons_of_mem _ (ih _ h)

private theorem orient_at {n} (C : Cycle (completeGraph (Fin n))) (u v : Fin n)
    (he : s(u,v) ∈ C.edges) :
    ∃ q M, (u :: v :: (M ++ [q])).Nodup ∧
      (C.edges : Multiset (Sym2 (Fin n))) = route u (v :: (M ++ [q])) u ∧
      C.length = M.length + 3 := by
  obtain ⟨L,nd,sz,len,edges,_⟩ := read_polygon C u (C.walk.fst_mem_support_of_mem_edges he)
  obtain ⟨i,M,j,rfl⟩ := split_ends L sz
  have mem : s(u,v) ∈ route u (i :: (M ++ [j])) u := edges ▸ he
  rw [route,route_split i j u M []] at mem
  have ne : u ≠ i ∧ u ≠ j ∧ u ∉ M := by simp [List.nodup_cons] at nd; grind
  have choose : v = i ∨ v = j := by
    rcases Multiset.mem_cons.mp mem with eq|h
    · simp at eq; grind
    · rcases mem_add.mp h with h|h
      · have := touches _ _ _ _ _ h
        simp_all
      · simp [route] at h; grind
  rcases choose with rfl|rfl
  · exact ⟨j,M,nd,edges,by simp at len; omega⟩
  · refine ⟨i,M.reverse,?_,?_,by simp at len ⊢; omega⟩
    · simp [List.nodup_cons,List.nodup_append] at nd ⊢; grind
    · rw [edges]
      simpa [List.reverse_cons,List.append_assoc] using (route_reverse u u (i :: (M ++ [v]))).symm
      
/-- If `uv` is an edge of the larger cycle, `u` is shared, and `v` is
private, either the requested unit transfer succeeds or the smaller cycle's
edges are relabeled by swapping `u` and `v`. The larger cycle stays fixed. -/
theorem cycle_adjacent_slide {n} (P : Family (Fin n)) (A B : Cycle (completeGraph (Fin n)))
    (full : covered (A ::ₘ B ::ₘ P) = allEdges (Fin n)) (u v : Fin n)
    (hu : u ∈ A.walk.support) (hv : v ∉ A.walk.support)
    (edge : s(u,v) ∈ B.edges) (lb : 4 ≤ B.length) :
    (∃ C : Family (Fin n), covered C = allEdges (Fin n) ∧
      C.map SimpleGraph.Cycle.length = (A.length+1) ::ₘ (B.length-1) ::ₘ P.map SimpleGraph.Cycle.length) ∨
    (∃ Q : Family (Fin n), Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered Q + ((A.edges : Multiset (Sym2 (Fin n))).map (Sym2.map (Equiv.swap u v)) +
        (B.edges : Multiset (Sym2 (Fin n)))) = allEdges (Fin n)) := by
  obtain ⟨L,nd,sz,len,edges,hits⟩ := read_polygon A u hu
  obtain ⟨q,M,p,rfl⟩ := split_ends L sz
  obtain ⟨b,W,nb,eb,lenB⟩ := orient_at B u v edge
  obtain ⟨w,N,rfl⟩ := List.exists_cons_of_ne_nil (show W ≠ [] by rintro rfl; simp at lenB; omega)
  have ea : (A.edges : Multiset _) = route p (u :: q :: M) p := by
    rw [edges]; exact rotate_word u p (q :: M)
  have eb' : (B.edges : Multiset _) = route b (u :: v :: w :: N) b := by
    rw [eb]; exact rotate_word u b (v :: w :: N)
  have nda : (p :: u :: q :: M).Nodup := (List.perm_append_singleton p (u :: q :: M)).nodup_iff.mp nd
  have ndb : (b :: u :: v :: w :: N).Nodup := (List.perm_append_singleton b (u :: v :: w :: N)).nodup_iff.mp nb
  have fresh : v ∉ p :: u :: q :: M := by
    have h := mt (hits v).1 hv
    simp at h ⊢; grind
  have row : covered P + (route p (u :: q :: M) p + route b (u :: v :: w :: N) b) = allEdges (Fin n) := by
    simp only [covered,cons_bind] at full
    rw [ea,eb'] at full
    unfold covered
    convert full using 1
    ac_rfl
  obtain ⟨C,l,c⟩|⟨Q,lQ,hQ⟩ := adjacent_slide p u q b v w M N nda ndb fresh P row
  · left
    refine ⟨C,l,?_⟩
    have la : A.length+1 = M.length+4 := by simp at len; omega
    have lb' : B.length-1 = N.length+3 := by simp at lenB; omega
    simpa [la,lb'] using c
  · right
    refine ⟨Q,lQ,?_⟩
    have fix (t : Fin n) (h : t ∈ p :: q :: M) : Equiv.swap u v t = t := by
      apply Equiv.swap_apply_of_ne_of_ne <;> simp [List.nodup_cons] at nda fresh h <;> grind
    have mapM : M.map (Equiv.swap u v) = M := by
      conv_rhs => rw [←List.map_id M]
      exact List.map_congr_left (fun t h => fix t (by simp [h]))
    rw [ea,eb',map_route]
    simpa [fix p (by simp),fix q (by simp),mapM] using hQ

end OMA.AlspachSwitch
end

section
namespace OMA.AlspachTransfer

open SimpleGraph AlspachConjecture Multiset

abbrev Realizes (n : ℕ) (m : Multiset ℕ) : Prop :=
  ∃ C : Multiset (Cycle (completeGraph (Fin n))),
    IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = m

abbrev KCycle (n : ℕ) := Cycle (completeGraph (Fin n))

def vertices {n : ℕ} (c : KCycle n) : Finset (Fin n) :=
  c.walk.support.tail.toFinset

@[simp] theorem card_vertices {n : ℕ} (c : KCycle n) : (vertices c).card = c.length := by
  rw [vertices, List.toFinset_card_of_nodup c.isCycle.support_nodup,
    List.length_tail, c.walk.length_support, Nat.add_sub_cancel]
  rfl

abbrev Decomposes {n : ℕ} := IsCycleDecomposition (completeGraph (Fin n))

end OMA.AlspachTransfer
end

section
/- # Removing cycles, switching the leave, and restoring a decomposition -/

namespace OMA.AlspachSwitch

open Multiset SimpleGraph AlspachConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem decomposes_iff_covered (P : Family V) :
    IsCycleDecomposition (completeGraph V) P ↔ covered P = allEdges V := by
  classical
  have cnt (e : Sym2 V) (Q : Family V) :
      (covered Q).count e = (Q.filter fun c => e ∈ c.edges).card := by
    induction Q using Multiset.induction_on with
    | empty => simp [covered]
    | cons C Q ih =>
      rw [show covered (C ::ₘ Q) = (C.edges : Multiset (Sym2 V)) + covered Q by simp [covered]]
      rw [count_add, ih]
      by_cases h : e ∈ C.edges
      · have nd : (C.edges : Multiset (Sym2 V)).Nodup := C.isCycle.isTrail.edges_nodup
        rw [nodup_iff_count_eq_one.mp nd e h]
        simp [h, Nat.add_comm]
      · simp [h]
  constructor
  · intro hd
    apply Multiset.ext.mpr
    intro e
    by_cases he : e ∈ (completeGraph V).edgeFinset
    · rw [cnt, hd e he]
      exact (nodup_iff_count_eq_one.mp (completeGraph V).edgeFinset.nodup e he).symm
    · have hnone (c : Cycle (completeGraph V)) : e ∉ c.edges :=
        fun h => he (mem_edgeFinset.mpr (c.walk.edges_subset_edgeSet h))
      rw [count_eq_zero_of_notMem (show e ∉ allEdges V from he), cnt]
      simp [hnone]
  · intro eq e he
    rw [← cnt, eq]
    exact nodup_iff_count_eq_one.mp (completeGraph V).edgeFinset.nodup e he

end OMA.AlspachSwitch
end

section
/- # Keeping a labeled smaller cycle after an adjacent slide -/

namespace OMA.AlspachSwitch

open SimpleGraph Multiset AlspachConjecture OMA.AlspachTransfer

def relabelCycle {n} (e : Equiv.Perm (Fin n)) (C : KCycle n) : KCycle n :=
  let f := (Iso.completeGraph e).toHom
  ⟨e C.base, C.walk.map f, C.isCycle.map (f := f) e.injective⟩

theorem relabelCycle_edges {n} (e : Equiv.Perm (Fin n)) (C : KCycle n) :
    (relabelCycle e C).edges = C.edges.map (Sym2.map e) := by
  apply Walk.edges_map

theorem relabelCycle_support {n} (e : Equiv.Perm (Fin n)) (C : KCycle n) :
    (relabelCycle e C).walk.support = C.walk.support.map e := by
  apply Walk.support_map

theorem relabelCycle_length {n} (e : Equiv.Perm (Fin n)) (C : KCycle n) :
    (relabelCycle e C).length = C.length := by
  apply Walk.length_map

theorem slide_decomposition {n} (P : Family (Fin n)) (A B : KCycle n)
    (hd : Decomposes (A ::ₘ B ::ₘ P)) (u v : Fin n)
    (hu : u ∈ A.walk.support) (hv : v ∉ A.walk.support)
    (edge : s(u,v) ∈ B.edges) (lb : 4 ≤ B.length) :
    Realizes n ((A.length+1) ::ₘ (B.length-1) ::ₘ lengths P) ∨
    ∃ Q : Family (Fin n), lengths Q = lengths P ∧
      Decomposes (relabelCycle (Equiv.swap u v) A ::ₘ B ::ₘ Q) := by
  obtain ⟨C,full,h⟩ | ⟨Q,h,full⟩ := cycle_adjacent_slide P A B
    ((decomposes_iff_covered _).mp hd) u v hu hv edge lb
  · exact Or.inl ⟨C,(decomposes_iff_covered _).mpr full,h⟩
  · refine Or.inr ⟨Q,h,(decomposes_iff_covered _).mpr ?_⟩
    rw [←full]
    simp only [covered,cons_bind,relabelCycle_edges,← Multiset.map_coe]
    ac_rfl

end OMA.AlspachSwitch
end

section
/- # Cutting a cycle into arcs between marked vertices -/

namespace OMA.AlspachSwitch

open SimpleGraph Multiset OMA.AlspachTransfer

variable {V : Type*}

def blockWord (B : List (V × List V)) := B.flatMap (fun p => p.1 :: p.2)

private theorem split_blocks [DecidableEq V] (J : Finset V) (xs : List V) :
    ∃ (L : List V) (B : List (V × List V)), xs = L ++ blockWord B ∧
      (∀ x ∈ L, x ∉ J) ∧ ∀ p ∈ B, p.1 ∈ J ∧ ∀ x ∈ p.2, x ∉ J := by
  induction xs with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨L,B,rfl,priv,rest⟩ := ih
    by_cases hx : x ∈ J
    · exact ⟨[],(x,L)::B,rfl,by simp,by simpa using And.intro (And.intro hx priv) rest⟩
    · exact ⟨x::L,B,rfl,by simpa using And.intro hx priv,rest⟩

private theorem block_heads {B : List (V × List V)} (nd : (blockWord B).Nodup) :
    (B.map Prod.fst).Nodup := by
  induction B with
  | nil => simp
  | cons p B ih =>
    simp only [blockWord,List.flatMap_cons,List.cons_append,List.nodup_cons,
      List.nodup_append,List.mem_append,not_or] at nd
    simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists]
    refine ⟨?_,ih nd.2.2.1⟩
    rintro t ⟨ht,eq⟩
    exact nd.1.2 (List.mem_flatMap.mpr ⟨t,ht,by simp [eq]⟩)

private theorem block_private_sublist (B : List (V × List V)) :
    (B.flatMap Prod.snd).Sublist (blockWord B) := by
  induction B with
  | nil => exact .slnil
  | cons p B ih =>
    exact List.Sublist.cons _ (ih.append_left p.2)

private theorem block_size (B : List (V × List V)) :
    (blockWord B).length = B.length + (B.map (fun p => p.2.length)).sum := by
  induction B with
  | nil => rfl
  | cons p B ih =>
    simp only [blockWord,List.flatMap_cons,List.length_append,List.length_cons,List.map_cons,
      List.sum_cons] at *
    omega

private theorem block_head_mem [DecidableEq V] (J : Finset V) (B : List (V × List V))
    (valid : ∀ p ∈ B, p.1 ∈ J ∧ ∀ x ∈ p.2, x ∉ J) (x : V) :
    x ∈ B.map Prod.fst ↔ x ∈ blockWord B ∧ x ∈ J := by
  simp only [List.mem_map,blockWord,List.mem_flatMap,List.mem_cons]
  constructor
  · rintro ⟨p,h,rfl⟩
    exact ⟨⟨p,h,Or.inl rfl⟩,(valid p h).1⟩
  · rintro ⟨⟨p,h,eq|mem⟩,hx⟩
    · exact ⟨p,h,eq.symm⟩
    · exact False.elim ((valid p h).2 _ mem hx)

private theorem vertex_support {n} (C : KCycle n) (x : Fin n) :
    x ∈ vertices C ↔ x ∈ C.walk.support := by
  simp only [vertices,List.mem_toFinset]
  constructor
  · exact List.mem_of_mem_tail
  · intro h
    rw [← C.walk.cons_tail_support,List.mem_cons] at h
    rcases h with rfl|h
    · rw [← C.walk.support_tail_of_not_nil C.isCycle.not_nil]
      exact C.walk.tail.end_mem_support
    · exact h

structure CycleBlocks {n : ℕ} (C : KCycle n) (J : Finset (Fin n)) where
  first : Fin n
  interior : List (Fin n)
  rest : List (Fin n × List (Fin n))
  first_mem : first ∈ J
  valid : ∀ p ∈ (first,interior) :: rest, p.1 ∈ J ∧ ∀ x ∈ p.2, x ∉ J
  simple : (first :: (interior ++ blockWord rest)).Nodup
  support_eq : ∀ x, x ∈ first :: (interior ++ blockWord rest) ↔ x ∈ vertices C
  edges_eq : (C.edges : Multiset _) = route first (interior ++ blockWord rest) first
  length_eq : C.length = (interior ++ blockWord rest).length + 1

theorem extract_cycle_blocks {n} (C : KCycle n) {J : Finset (Fin n)} (sub : J ⊆ vertices C)
    {x} (hx : x ∈ J) : ∃ D : CycleBlocks C J, D.first = x := by
  obtain ⟨xs,nd,_,len,edges,hits⟩ := read_polygon C x ((vertex_support C x).mp (sub hx))
  obtain ⟨L,B,rfl,priv,valid⟩ := split_blocks J xs
  exact ⟨⟨x,L,B,hx,by simpa using And.intro (And.intro hx priv) valid,nd,
    fun v => (hits v).trans (vertex_support C v).symm,edges,len⟩,rfl⟩

private theorem route_block_sum (p : V × List V) (B : List (V × List V)) (z : V) :
    route p.1 (p.2 ++ blockWord B) z = ∑ i : Fin (p::B).length,
      route ((p::B).get i).1 ((p::B).get i).2 (((p::B)[i.val+1]?).elim z Prod.fst) := by
  induction B generalizing p with
  | nil => simp [blockWord]
  | cons q B ih =>
    conv_rhs => change ∑ i : Fin ((q :: B).length+1), _
    rw [Fin.sum_univ_succ]
    change route p.1 (p.2 ++ q.1 :: (q.2 ++ blockWord B)) z = _
    rw [route_split,ih q]
    rfl

namespace CycleBlocks

variable {n} {C : KCycle n} {J : Finset (Fin n)} (D : CycleBlocks C J)

def blocks := (D.first,D.interior) :: D.rest

def privateWord := D.blocks.flatMap Prod.snd

theorem private_nodup : D.privateWord.Nodup :=
  D.simple.sublist (block_private_sublist D.blocks)

theorem private_vertex (x) (hx : x ∈ D.privateWord) : x ∈ vertices C ∧ x ∉ J := by
  obtain ⟨p,hp,hx'⟩ := List.mem_flatMap.mp hx
  exact ⟨(D.support_eq x).mp ((block_private_sublist D.blocks).subset hx),
    (D.valid p hp).2 x hx'⟩

theorem edges_by_block : (C.edges : Multiset _) = ∑ i : Fin D.blocks.length,
    route (D.blocks.get i).1 (D.blocks.get i).2
      ((D.blocks[i.val+1]?).elim D.first Prod.fst) :=
  D.edges_eq.trans (route_block_sum (D.first,D.interior) D.rest D.first)

theorem heads_eq (sub : J ⊆ vertices C) : (D.blocks.map Prod.fst).toFinset = J := by
  ext x
  rw [List.mem_toFinset,block_head_mem J D.blocks D.valid]
  change (x ∈ D.first :: (D.interior ++ blockWord D.rest) ∧ _) ↔ _
  rw [D.support_eq]
  exact ⟨And.right,fun h => ⟨sub h,h⟩⟩

theorem block_count (sub : J ⊆ vertices C) : D.blocks.length = J.card := by
  have sz := congrArg Finset.card (D.heads_eq sub)
  simpa only [List.toFinset_card_of_nodup (block_heads (B := D.blocks) D.simple),List.length_map] using sz

def bins : Multiset (Fin D.blocks.length) :=
  Finset.univ.val.bind (fun i => replicate (D.blocks.get i).2.length i)

theorem length_bins : C.length = D.blocks.length + D.bins.card := by
  have size := block_size D.blocks
  have eval : D.bins.card = (D.blocks.map (fun p => p.2.length)).sum := by
    simp only [bins,card_bind,Function.comp_def,card_replicate]
    change ∑ i : Fin D.blocks.length, (D.blocks.get i).2.length = _
    rw [← List.sum_ofFn]
    congr 1
    exact List.ext_getElem (by simp) (by simp)
  rw [eval,←size]
  simpa [blocks,blockWord] using D.length_eq

noncomputable def order (sub : J ⊆ vertices C) : Fin D.blocks.length ≃ J := by
  let f : Fin D.blocks.length → J := fun i =>
    ⟨(D.blocks.get i).1,(D.valid _ (D.blocks.get_mem i)).1⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    have nd := (block_heads (B := D.blocks) D.simple).injective_get
    have eq := congrArg Subtype.val h
    have H := nd (a₁ := i.cast ((List.length_map Prod.fst).symm)) (a₂ := j.cast ((List.length_map Prod.fst).symm))
    have eq' := H (by simpa [List.get_eq_getElem] using (show (D.blocks.get i).1 = (D.blocks.get j).1 from eq))
    exact Fin.ext (congrArg (fun t : Fin (D.blocks.map Prod.fst).length => t.val) eq')
  · intro x
    obtain ⟨x,h⟩ := x
    rw [← D.heads_eq sub,List.mem_toFinset,List.mem_map] at h
    obtain ⟨p,h,e⟩ := h
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
    exact ⟨i,Subtype.ext e⟩

end CycleBlocks

theorem both_private_nodup {n} {A B : KCycle n}
    (D : CycleBlocks A (vertices A ∩ vertices B))
    (E : CycleBlocks B (vertices A ∩ vertices B)) :
    (D.privateWord ++ E.privateWord).Nodup := by
  rw [List.nodup_append]
  refine ⟨D.private_nodup,E.private_nodup,?_⟩
  rintro x hx y hy rfl
  have h := D.private_vertex x hx
  exact h.2 (Finset.mem_inter.mpr ⟨h.1,(E.private_vertex x hy).1⟩)

/-- The two orders use the same labels for the shared vertices. Each bin occurs
once for each private vertex between its head and the next shared vertex. -/
theorem extract_two_orders {n} (A B : KCycle n)
    (hit : 2 ≤ (vertices A ∩ vertices B).card) (gap : A.length + 2 ≤ B.length) :
    let J := vertices A ∩ vertices B
    ∃ (s : ℕ) (_ : Nonempty (Fin s)) (D : CycleBlocks A J) (E : CycleBlocks B J)
      (d : D.blocks.length = s+1) (e : E.blocks.length = s+1)
      (label : Option (Fin s) ≃ J)
      (ao bo : Fin (s+1) ≃ Option (Fin s)),
      (∀ i, (label (ao (Fin.cast d i))).val = (D.blocks.get i).1) ∧
      (∀ i, (label (bo (Fin.cast e i))).val = (E.blocks.get i).1) ∧
      (D.bins.map (Fin.cast d)).card + 2 ≤ (E.bins.map (Fin.cast e)).card := by
  classical
  let J := vertices A ∩ vertices B
  change 2 ≤ J.card at hit
  let s := J.card - 1
  have size : J.card = s+1 := by dsimp [s]; omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
  obtain ⟨D,_⟩ := extract_cycle_blocks A (J := J) Finset.inter_subset_left hx
  obtain ⟨E,_⟩ := extract_cycle_blocks B (J := J) Finset.inter_subset_right hx
  have d := (D.block_count Finset.inter_subset_left).trans size
  have e := (E.block_count Finset.inter_subset_right).trans size
  let tag : J ≃ Option (Fin s) := (Fintype.equivFinOfCardEq (by simpa using size)).trans (finSuccEquiv s)
  let ao := ((finCongr d.symm).trans (D.order Finset.inter_subset_left)).trans tag
  let bo := ((finCongr e.symm).trans (E.order Finset.inter_subset_right)).trans tag
  refine ⟨s,⟨⟨0,by omega⟩⟩,D,E,d,e,tag.symm,ao,bo,?_,?_,?_⟩
  · intro i; simp [ao,CycleBlocks.order]
  · intro i; simp [bo,CycleBlocks.order]
  · simp only [card_map]
    have := D.length_bins
    have := E.length_bins
    omega

end OMA.AlspachSwitch
end

section
/- # Sliding the boundary between consecutive private-vertex lists -/

namespace OMA.AlspachSwitch

open SimpleGraph Multiset OMA.AlspachTransfer AlspachConjecture

variable {V : Type*}

private theorem head_in_word {v : V} {S : List (V × List V)} (h : v ∈ S.map Prod.fst) :
    v ∈ blockWord S := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  exact List.mem_flatMap.mpr ⟨p,hp,by simp⟩

private theorem cut_labels {S : List (V × List V)} {X Y : List (V × List V)}
    {p u v : V} {L M : List V} (old : S = X ++ (p,L) :: (u,v::M) :: Y)
    (nd : (blockWord S).Nodup) [DecidableEq V] :
    ((X ++ (p,L++[u]) :: (v,M) :: Y).map Prod.fst) =
      (S.map Prod.fst).map (Equiv.swap u v) := by
  subst S
  simp only [blockWord,List.flatMap_append,List.flatMap_cons,List.cons_append,
    List.nodup_append,List.nodup_cons,List.mem_cons,List.mem_append] at nd
  have fixX (x) (hx : x ∈ X.map Prod.fst) : Equiv.swap u v x = x := by
    have h := head_in_word hx
    change x ∈ X.flatMap _ at h
    apply Equiv.swap_apply_of_ne_of_ne <;> grind
  have fixY (x) (hx : x ∈ Y.map Prod.fst) : Equiv.swap u v x = x := by
    have h := head_in_word hx
    change x ∈ Y.flatMap _ at h
    apply Equiv.swap_apply_of_ne_of_ne <;> grind
  have same {xs : List V} (h : ∀ x ∈ xs, Equiv.swap u v x = x) :
      xs.map (Equiv.swap u v) = xs := by
    conv_rhs => rw [← List.map_id xs]
    exact List.map_congr_left h
  have hp : Equiv.swap u v p = p := by apply Equiv.swap_apply_of_ne_of_ne <;> grind
  simp only [List.map_append,List.map_cons,Equiv.swap_apply_left,
    same fixX,same fixY,hp]

private theorem adjacent_in_blocks {V : Type*} (x y z : V) (X Y : List V) :
    s(x,y) ∈ route z (X ++ x :: y :: Y) z := by
  rw [route_split z x z X (y::Y)]
  simp [route]

/-- Both lists of blocks describe the same large cycle. The changed boundary
is its edge from u to v. In the second outcome the packing contains the
smaller cycle relabeled by precisely the permutation of the shared heads. -/
theorem slide_at_cut {n} (P : Family (Fin n)) (A B : KCycle n)
    (hd : Decomposes (A ::ₘ B ::ₘ P)) (lb : 4 ≤ B.length)
    {J : Finset (Fin n)} (D : CycleBlocks B J)
    (X Y : List (Fin n × List (Fin n))) (p u v : Fin n) (L M : List (Fin n))
    (row : D.blocks = X ++ (p,L) :: (u,v::M) :: Y)
    (shared : u ∈ A.walk.support) (privateV : v ∉ A.walk.support) :
    let newBlocks := X ++ (p,L++[u]) :: (v,M) :: Y
    blockWord newBlocks = blockWord D.blocks ∧
    newBlocks.map Prod.fst = (D.blocks.map Prod.fst).map (Equiv.swap u v) ∧
    (Realizes n ((A.length+1) ::ₘ (B.length-1) ::ₘ lengths P) ∨
      ∃ Q : Family (Fin n), lengths Q = lengths P ∧
        Decomposes (relabelCycle (Equiv.swap u v) A ::ₘ B ::ₘ Q)) := by
  intro newBlocks
  refine ⟨?_,cut_labels row D.simple,?_⟩
  · simp [newBlocks,row,blockWord,List.append_assoc]
  apply slide_decomposition P A B hd u v shared privateV _ lb
  have eqw := congrArg blockWord row
  let pre := blockWord X ++ p :: L
  let post := M ++ blockWord Y
  have split : D.first :: (D.interior ++ blockWord D.rest) = pre ++ u :: v :: post := by
    simpa [pre,post,CycleBlocks.blocks,blockWord,List.append_assoc] using eqw
  obtain ⟨q,W,eq⟩ := List.exists_cons_of_ne_nil (show pre ≠ [] by simp [pre])
  rw [eq] at split
  have tail := (List.cons.inj split).2
  change s(u,v) ∈ (B.edges : Multiset (Sym2 (Fin n)))
  rw [D.edges_eq,tail]
  exact adjacent_in_blocks u v D.first W post

/-- The inverse boundary move moves the last interior vertex of the left
block into the shared position and places its former head in the right block. -/
theorem slide_before_cut {n} (P : Family (Fin n)) (A B : KCycle n)
    (hd : Decomposes (A ::ₘ B ::ₘ P)) (lb : 4 ≤ B.length)
    {J : Finset (Fin n)} (D : CycleBlocks B J)
    (X Y : List (Fin n × List (Fin n))) (p u v : Fin n) (L M : List (Fin n))
    (row : D.blocks = X ++ (p,L++[v]) :: (u,M) :: Y)
    (shared : u ∈ A.walk.support) (privateV : v ∉ A.walk.support) :
    let newBlocks := X ++ (p,L) :: (v,u::M) :: Y
    blockWord newBlocks = blockWord D.blocks ∧
    newBlocks.map Prod.fst = (D.blocks.map Prod.fst).map (Equiv.swap u v) ∧
    (Realizes n ((A.length+1) ::ₘ (B.length-1) ::ₘ lengths P) ∨
      ∃ Q : Family (Fin n), lengths Q = lengths P ∧
        Decomposes (relabelCycle (Equiv.swap u v) A ::ₘ B ::ₘ Q)) := by
  intro newBlocks
  have sameWord : blockWord newBlocks = blockWord D.blocks := by
    simp [newBlocks,row,blockWord,List.append_assoc]
  refine ⟨sameWord,?_,?_⟩
  · have eq := cut_labels (S := newBlocks) (X := X) (Y := Y) (p := p) (u := v) (v := u)
      (L := L) (M := M) rfl (sameWord ▸ D.simple)
    rw [←row,Equiv.swap_comm v u] at eq
    rw [eq,List.map_map]
    simp
  apply slide_decomposition P A B hd u v shared privateV _ lb
  let pre := blockWord X ++ p :: L
  let post := M ++ blockWord Y
  have split : D.first :: (D.interior ++ blockWord D.rest) = pre ++ v :: u :: post := by
    simpa [newBlocks,pre,post,CycleBlocks.blocks,blockWord,List.append_assoc] using sameWord.symm
  obtain ⟨q,W,eq⟩ := List.exists_cons_of_ne_nil (show pre ≠ [] by simp [pre])
  rw [eq] at split
  change s(u,v) ∈ (B.edges : Multiset (Sym2 (Fin n)))
  rw [D.edges_eq,(List.cons.inj split).2,Sym2.eq_swap]
  exact adjacent_in_blocks v u D.first W post

end OMA.AlspachSwitch
end

section
/- # Recovering marked cycles from their words after moving a boundary -/

namespace OMA.AlspachSwitch

open Multiset SimpleGraph OMA.AlspachTransfer

variable {V : Type*}

private theorem block_perm (S : List (V × List V)) :
    (blockWord S).Perm (S.map Prod.fst ++ S.flatMap Prod.snd) := by
  induction S with
  | nil => rfl
  | cons p S ih =>
    simp only [blockWord,List.flatMap_cons,List.cons_append,List.map_cons] at ih ⊢
    apply List.Perm.cons
    exact (ih.append_left p.2).trans (by
      rw [←List.append_assoc,←List.append_assoc]
      exact List.perm_append_comm.append_right _)

theorem reblock_cycle {n} {C : KCycle n} {J J' : Finset (Fin n)} (D : CycleBlocks C J)
    (S : List (Fin n × List (Fin n))) (word : blockWord S = blockWord D.blocks)
    (heads : (S.map Prod.fst).toFinset = J') :
    ∃ E : CycleBlocks C J', E.blocks = S := by
  have simple : (blockWord S).Nodup := word ▸ D.simple
  have both := List.nodup_append.mp ((block_perm S).nodup_iff.mp simple)
  have valid (p) (hp : p ∈ S) : p.1 ∈ J' ∧ ∀ x ∈ p.2, x ∉ J' := by
    constructor
    · rw [←heads]; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩)
    · intro x hx h
      rw [←heads,List.mem_toFinset] at h
      exact both.2.2 x h x (List.mem_flatMap.mpr ⟨p,hp,hx⟩) rfl
  cases S with
  | nil => change [] = D.first :: _ at word; cases word
  | cons p S =>
    have eq : p.1 :: (p.2 ++ blockWord S) = D.first :: (D.interior ++ blockWord D.rest) := word
    obtain ⟨first,tail⟩ := List.cons.inj eq
    refine ⟨⟨p.1,p.2,S,(valid _ (List.mem_cons_self ..)).1,valid,simple,?_,?_,?_⟩,?_⟩
    · intro x; rw [eq]; exact D.support_eq x
    · rw [first,tail]; exact D.edges_eq
    · rw [tail]; exact D.length_eq
    · cases p; rfl

def relabelBlock {V W : Type*} (f : V → W) (p : V × List V) := (f p.1,p.2.map f)

private theorem blockWord_relabel {V W : Type*} (f : V → W) (S : List (V × List V)) :
    blockWord (S.map (relabelBlock f)) = (blockWord S).map f := by
  induction S with
  | nil => rfl
  | cons p S ih =>
    simp only [blockWord,List.map_cons,List.flatMap_cons,List.map_append,List.map_cons,
      List.cons_append,relabelBlock] at ih ⊢
    rw [ih]

theorem relabel_cycle_blocks {n} {C : KCycle n} {J : Finset (Fin n)} (D : CycleBlocks C J)
    (e : Equiv.Perm (Fin n)) :
    ∃ E : CycleBlocks (relabelCycle e C) (J.map e.toEmbedding),
      E.blocks = D.blocks.map (relabelBlock e) := by
  let R := D.rest.map (relabelBlock e)
  have tail : D.interior.map e ++ blockWord R = (D.interior ++ blockWord D.rest).map e := by
    rw [List.map_append,←blockWord_relabel]
  have verts (x : Fin n) :
      x ∈ vertices (relabelCycle e C) ↔ e.symm x ∈ vertices C := by
    change x ∈ (relabelCycle e C).walk.support.tail.toFinset ↔ _
    rw [relabelCycle_support,←List.map_tail]
    simp only [vertices,List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩; simpa using hy
    · intro h; exact ⟨e.symm x,h,e.apply_symm_apply x⟩
  have valid (p) (hp : p ∈ D.blocks.map (relabelBlock e)) :
      p.1 ∈ J.map e.toEmbedding ∧ ∀ x ∈ p.2, x ∉ J.map e.toEmbedding := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have h := D.valid q hq
    refine ⟨Finset.mem_map.mpr ⟨_,h.1,rfl⟩,?_⟩
    intro x hx hJ
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨w,hw,he⟩ := Finset.mem_map.mp hJ
    exact (h.2 y hy) (e.injective he ▸ hw)
  refine ⟨⟨e D.first,D.interior.map e,R,Finset.mem_map.mpr ⟨_,D.first_mem,rfl⟩,valid,?_,?_,?_,?_⟩,rfl⟩
  · rw [tail]; exact D.simple.map e.injective
  · intro x; rw [tail,verts,←D.support_eq]
    change x ∈ (D.first :: (D.interior ++ blockWord D.rest)).map e ↔ _
    rw [List.mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩; simpa using hy
    · intro h; exact ⟨_,h,e.apply_symm_apply x⟩
  · rw [relabelCycle_edges,←Multiset.map_coe,D.edges_eq,map_route,tail]
  · rw [relabelCycle_length,tail,List.length_map,D.length_eq]

end OMA.AlspachSwitch
end

section
/- # Tracking private vertices by the position of their arc -/

namespace OMA.AlspachSwitch
open Multiset
variable {V : Type*}

def numberedBins : ℕ → List (V × List V) → Multiset ℕ
  | _, [] => 0
  | k, p :: S => replicate p.2.length k + numberedBins (k+1) S

theorem numbered_append (k : ℕ) (X Y : List (V × List V)) :
    numberedBins k (X ++ Y) = numberedBins k X + numberedBins (k+X.length) Y := by
  induction X generalizing k with
  | nil => simp [numberedBins]
  | cons p X ih => simp [numberedBins,ih,add_assoc,add_comm 1]

theorem numbered_move (k : ℕ) (X Y : List (V × List V)) (p u v : V) (L M : List V) :
    let old := X ++ (p,L) :: (u,v::M) :: Y
    let new := X ++ (p,L++[u]) :: (v,M) :: Y
    (k+X.length) ::ₘ numberedBins k old = (k+X.length+1) ::ₘ numberedBins k new := by
  intro old new
  simp [old,new,numbered_append,numberedBins,replicate_succ,←singleton_add,
    add_comm,add_assoc,add_left_comm]

theorem numbered_count (k : ℕ) (S : List (V × List V)) (i : ℕ) (hi : i < S.length) :
    (numberedBins k S).count (k+i) = S[i].2.length := by
  have below (j m : ℕ) (h : j < m) (R : List (V × List V)) :
      (numberedBins m R).count j = 0 := by
    induction R generalizing m with
    | nil => simp [numberedBins]
    | cons p R ih => simp [numberedBins,count_replicate,show m ≠ j by omega,ih (m+1) (by omega)]
  induction S generalizing k i with
  | nil => simp at hi
  | cons p S ih =>
    cases i with
    | zero => simp [numberedBins,below k (k+1) (by omega)]
    | succ i =>
      have lt : i < S.length := by simpa using hi
      have ne : k ≠ k+1+i := by omega
      simpa [numberedBins,count_replicate,ne,show k+(i+1) = k+1+i by omega] using
        (show (numberedBins (k+1) S).count (k+1+i) = S[i].2.length from ih (k+1) i lt)

theorem numbered_relabel {W : Type*} (f : V → W) (k : ℕ) (S : List (V × List V)) :
    numberedBins k (S.map (fun p => (f p.1,p.2.map f))) = numberedBins k S := by
  induction S generalizing k with
  | nil => rfl
  | cons p S ih => simp [numberedBins,ih]

end OMA.AlspachSwitch
end

section
/- # The packing invariant for redistribution on consecutive arcs -/

namespace OMA.AlspachSwitch

open SimpleGraph Multiset AlspachConjecture OMA.AlspachTransfer

structure Placement {n : ℕ} (H K : List (Fin n)) (a b : ℕ) (r red blue : Multiset ℕ) where
  small : KCycle n
  large : KCycle n
  packing : Family (Fin n)
  full : Decomposes (small ::ₘ large ::ₘ packing)
  lenSmall : small.length = a
  lenLarge : large.length = b
  lenPacking : lengths packing = r
  D : CycleBlocks small (vertices small ∩ vertices large)
  E : CycleBlocks large (vertices small ∩ vertices large)
  labels : Equiv.Perm (Fin n)
  smallHeads : D.blocks.map Prod.fst = H.map labels
  largeHeads : E.blocks.map Prod.fst = K.map labels
  smallBins : numberedBins 0 D.blocks = red
  largeBins : numberedBins 0 E.blocks = blue

private theorem support_set {n} (A : KCycle n) (v : Fin n) :
    v ∈ vertices A ↔ v ∈ A.walk.support := by
  simp only [vertices,List.mem_toFinset]
  constructor
  · exact List.mem_of_mem_tail
  · intro h
    rw [← A.walk.cons_tail_support,List.mem_cons] at h
    rcases h with rfl|h
    · rw [← A.walk.support_tail_of_not_nil A.isCycle.not_nil]
      exact A.walk.tail.end_mem_support
    · exact h

private theorem transport_blocks {n} {A : KCycle n} {J J' : Finset (Fin n)}
    (h : J = J') (D : CycleBlocks A J) : (h ▸ D : CycleBlocks A J').blocks = D.blocks := by
  subst J'; rfl

private theorem swapped_inter {n} (A B : KCycle n) (u v : Fin n)
    (ub : u ∈ vertices B) (vb : v ∈ vertices B) :
    (vertices A ∩ vertices B).map (Equiv.swap u v).toEmbedding =
      vertices (relabelCycle (Equiv.swap u v) A) ∩ vertices B := by
  let e := Equiv.swap u v
  have stable (x) : e x ∈ vertices B ↔ x ∈ vertices B := by
    by_cases h : x = u
    · subst x; simp [e,ub,vb]
    by_cases h' : x = v
    · subst x; simp [e,ub,vb]
    simp [e,Equiv.swap_apply_of_ne_of_ne h h']
  ext x
  simp only [Finset.mem_map,Finset.mem_inter,Equiv.coe_toEmbedding]
  rw [support_set (relabelCycle _ A),relabelCycle_support,List.mem_map]
  constructor
  · rintro ⟨x,⟨ha,hb⟩,rfl⟩
    exact ⟨⟨x,(support_set A x).mp ha,rfl⟩,(stable x).mpr hb⟩
  · rintro ⟨⟨x,ha,rfl⟩,hb⟩
    exact ⟨x,⟨(support_set A x).mpr ha,(stable x).mp hb⟩,rfl⟩

namespace Placement

variable {n a b} {H K : List (Fin n)} {r red blue : Multiset ℕ}
variable (W : Placement H K a b r red blue)

private theorem refresh (u v : Fin n) (S : List (Fin n × List (Fin n)))
    (ub : u ∈ vertices W.large) (vb : v ∈ vertices W.large)
    (word : blockWord S = blockWord W.E.blocks)
    (heads : S.map Prod.fst = (W.E.blocks.map Prod.fst).map (Equiv.swap u v))
    (Q : Family (Fin n)) (len : lengths Q = lengths W.packing)
    (hd : Decomposes (relabelCycle (Equiv.swap u v) W.small ::ₘ W.large ::ₘ Q)) :
    Nonempty (Placement H K a b r red (numberedBins 0 S)) := by
  let e := Equiv.swap u v
  let J := vertices W.small ∩ vertices W.large
  have eqJ := swapped_inter W.small W.large u v ub vb
  have headSet : (S.map Prod.fst).toFinset = J.map e.toEmbedding := by
    have old : (W.E.blocks.map Prod.fst).toFinset = J := W.E.heads_eq Finset.inter_subset_right
    rw [heads,←old]
    ext x
    simp only [List.mem_toFinset,List.mem_map,Finset.mem_map,Equiv.coe_toEmbedding]
    rfl
  obtain ⟨D,d⟩ := relabel_cycle_blocks W.D e
  obtain ⟨E,hE⟩ := reblock_cycle W.E S word headSet
  change J.map e.toEmbedding = _ at eqJ
  refine ⟨⟨_,_,Q,hd,(relabelCycle_length e _).trans W.lenSmall,W.lenLarge,len.trans W.lenPacking,
    eqJ ▸ D,eqJ ▸ E,W.labels.trans e,?_,?_,?_,by rw [transport_blocks,hE]⟩⟩
  · rw [transport_blocks,d,List.map_map]
    change W.D.blocks.map (e ∘ Prod.fst) = _
    rw [←List.map_map,W.smallHeads,List.map_map]
    rfl
  · rw [transport_blocks,hE,heads,W.largeHeads,List.map_map]; rfl
  · rw [transport_blocks,d]; exact (numbered_relabel e 0 W.D.blocks).trans W.smallBins

private theorem marked (q : Fin n × List (Fin n)) (mem : q ∈ W.E.blocks) :
    (q.1 ∈ W.small.walk.support ∧ q.1 ∈ vertices W.large) ∧
      ∀ v ∈ q.2, v ∉ W.small.walk.support ∧ v ∈ vertices W.large := by
  have h := W.E.valid q mem
  have m := Finset.mem_inter.mp h.1
  refine ⟨⟨(support_set ..).mp m.1,m.2⟩,?_⟩
  intro v hv
  have vb := (W.E.support_eq v).mp (show v ∈ blockWord W.E.blocks from
    List.mem_flatMap.mpr ⟨q,mem,by simp [hv]⟩)
  exact ⟨fun ha => (h.2 v hv) (Finset.mem_inter.mpr ⟨(support_set ..).mpr ha,vb⟩),vb⟩

private theorem two_at {α : Type*} (S : List α) (i : ℕ) (hi : i+1 < S.length) :
    ∃ X p q Y, S = X ++ p :: q :: Y ∧ X.length = i := by
  refine ⟨S.take i,S[i],S[i+1],S.drop (i+2),?_,by simp; omega⟩
  calc S = S.take i ++ S.drop i := (List.take_append_drop i S).symm
       _ = _ := by rw [List.drop_eq_getElem_cons (show i < S.length by omega), List.drop_eq_getElem_cons hi]

theorem slide {i j : ℕ} {Z : Multiset ℕ} (W : Placement H K a b r red (i ::ₘ Z))
    (adj : i+1=j ∨ j+1=i) (hi : i < K.length) (hj : j < K.length) (lb : 4 ≤ b) :
    Realizes n ((a+1) ::ₘ (b-1) ::ₘ r) ∨ Nonempty (Placement H K a b r red (j ::ₘ Z)) := by
  have lenB := W.lenLarge
  have size : W.E.blocks.length = K.length := by simpa using congrArg List.length W.largeHeads
  have cnt := numbered_count 0 W.E.blocks i (by omega)
  simp only [zero_add,W.largeBins,count_cons_self] at cnt
  have pos : 0 < W.E.blocks[i].2.length := by omega
  have finish (u v) (ub : u ∈ vertices W.large) (vb : v ∈ vertices W.large)
      (S : List (Fin n × List (Fin n))) (word : blockWord S = blockWord W.E.blocks)
      (heads : S.map Prod.fst = (W.E.blocks.map Prod.fst).map (Equiv.swap u v))
      (shift : i ::ₘ numberedBins 0 S = j ::ₘ numberedBins 0 W.E.blocks)
      (outcome : Realizes n ((W.small.length+1) ::ₘ (W.large.length-1) ::ₘ lengths W.packing) ∨
        ∃ Q, lengths Q = lengths W.packing ∧
          Decomposes (relabelCycle (Equiv.swap u v) W.small ::ₘ W.large ::ₘ Q)) :
      Realizes n ((a+1) ::ₘ (b-1) ::ₘ r) ∨ Nonempty (Placement H K a b r red (j ::ₘ Z)) := by
    rcases outcome with done|⟨Q,len,hd⟩
    · exact Or.inl (by simpa [W.lenSmall,W.lenLarge,W.lenPacking] using done)
    rw [W.largeBins,cons_swap j i,cons_inj_right] at shift
    rw [←shift]
    exact Or.inr (W.refresh u v S ub vb word heads Q len hd)
  rcases adj with rfl|rfl
  · obtain ⟨X,⟨p,L⟩,⟨u,M⟩,Y,row,sx⟩ := two_at W.E.blocks i (by omega)
    have lpos : 0 < L.length := by
      simpa [row,←sx,List.getElem_append_right] using pos
    obtain ⟨v,L',eq⟩ := List.exists_cons_of_ne_nil (show L.reverse ≠ [] by simp; rintro rfl; simp at lpos)
    have leq : L = L'.reverse ++ [v] := by simpa using congrArg List.reverse eq
    subst L
    have hu := (W.marked (u,M) (by simp [row])).1
    have hv := (W.marked (p,L'.reverse ++ [v]) (by simp [row])).2 v (by simp)
    obtain ⟨word,heads,out⟩ := slide_before_cut W.packing W.small W.large W.full
      (by omega) W.E X Y p u v L'.reverse M row hu.1 hv.1
    apply finish u v hu.2 hv.2 _ word heads _ out
    simpa [zero_add,sx,row] using numbered_move 0 X Y p v u L'.reverse M
  · obtain ⟨X,⟨p,L⟩,⟨u,M⟩,Y,row,sx⟩ := two_at W.E.blocks j (by omega)
    have mpos : 0 < M.length := by simpa [row,←sx,List.getElem_append_right] using pos
    obtain ⟨v,M,rfl⟩ := List.exists_cons_of_ne_nil (show M ≠ [] by rintro rfl; simp at mpos)
    have hu := (W.marked (u,v::M) (by simp [row])).1
    have hv := (W.marked (u,v::M) (by simp [row])).2 v (by simp)
    obtain ⟨word,heads,out⟩ := slide_at_cut W.packing W.small W.large W.full
      (by omega) W.E X Y p u v L M row hu.1 hv.1
    apply finish u v hu.2 hv.2 _ word heads _ out
    simpa [zero_add,sx,row] using (numbered_move 0 X Y p u v L M).symm

end Placement
end OMA.AlspachSwitch
end

section
/- # Indexed edges and private vertices of a marked cycle -/

namespace OMA.AlspachSwitch.CycleBlocks

open SimpleGraph Multiset OMA.AlspachTransfer

variable {n s : ℕ} {C : KCycle n} {J : Finset (Fin n)} (D : CycleBlocks C J)

def row (h : D.blocks.length = s+1) (i : Fin (s+1)) : Fin n × List (Fin n) :=
  D.blocks.get (Fin.cast h.symm i)

theorem row_ofFn (h : D.blocks.length = s+1) : List.ofFn (D.row h) = D.blocks := by
  apply List.ext_getElem (by simp [h])
  intro i hi hi'
  rw [List.getElem_ofFn]; rfl

theorem row_edges (h : D.blocks.length = s+1) :
    (C.edges : Multiset _) = ∑ i, route (D.row h i).1 (D.row h i).2
      (D.row h (finRotate (s+1) i)).1 := by
  rw [D.edges_by_block,← (finCongr h.symm).sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  induction i using Fin.lastCases with
  | last =>
    rw [finRotate_last]
    have none : D.blocks[s+1]? = none := List.getElem?_eq_none (by omega)
    change (D.blocks[s+1]?).elim D.first Prod.fst = _
    rw [none]
    rfl
  | cast i =>
    rw [show finRotate (s+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]
    change (D.blocks[i.val+1]?).elim D.first Prod.fst = _
    rw [List.getElem?_eq_getElem (by have := i.isLt; omega)]
    rfl

theorem row_private (h : D.blocks.length = s+1) :
    ∑ i : Fin (s+1), ((D.row h i).2 : Multiset (Fin n)) = (D.privateWord : Multiset (Fin n)) := by
  let inner := fun p : Fin n × List (Fin n) => (p.2 : Multiset (Fin n))
  have flat (S : List (Fin n × List (Fin n))) :
      (S.map inner).sum = (S.flatMap Prod.snd : Multiset (Fin n)) := by
    induction S with
    | nil => rfl
    | cons p S ih => simp [inner] at ih ⊢; rw [ih]; rfl
  calc _ = ((List.ofFn (D.row h)).map inner).sum := by rw [List.map_ofFn,List.sum_ofFn]; rfl
       _ = _ := by rw [D.row_ofFn h,flat]; rfl

private theorem numbered_sum {V : Type*} (S : List (V × List V)) (k : ℕ) :
    numberedBins k S = ∑ i : Fin S.length, replicate (S.get i).2.length (k+i.val) := by
  induction S generalizing k with
  | nil => simp [numberedBins]
  | cons p S ih =>
    change _ = ∑ i : Fin (S.length+1), _
    rw [Fin.sum_univ_succ]
    simp only [numberedBins,ih,Fin.val_zero,add_zero,List.get_eq_getElem,
      List.getElem_cons_zero,Fin.val_succ,List.getElem_cons_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1; omega

theorem numbered_from_bins (h : D.blocks.length = s+1) :
    numberedBins 0 D.blocks = (D.bins.map (Fin.cast h)).map Fin.val := by
  rw [numbered_sum,Multiset.map_map]
  simp only [bins,Multiset.map_bind,Multiset.map_replicate,zero_add,Function.comp_apply,Fin.val_cast]
  rfl

theorem row_degrees (h : D.blocks.length = s+1) (sub : J ⊆ vertices C) :
    (∑ i, ({(D.row h i).1,(D.row h (finRotate _ i)).1} : Multiset (Fin n))) = J.val+J.val := by
  let F := (finCongr h.symm).trans (D.order sub)
  have first : (∑ i, ({(D.row h i).1} : Multiset (Fin n))) = J.val := by
    change ∑ i, ({(F i).val} : Multiset (Fin n)) = J.val
    rw [F.sum_comp (fun j : J => ({j.val} : Multiset (Fin n))),Finset.sum_coe_sort]
    induction J using Finset.induction with
    | empty => simp
    | insert v J hv ih => simp [hv]
  have pair (i) : ({(D.row h i).1,(D.row h (finRotate _ i)).1} : Multiset (Fin n)) =
      {(D.row h i).1} + {(D.row h (finRotate _ i)).1} := (singleton_add ..).symm
  simp only [pair,Finset.sum_add_distrib,Equiv.sum_comp (finRotate (s+1)) (fun i => ({(D.row h i).1} : Multiset _)),first]

theorem row_lengths (h : D.blocks.length = s+1)
    (Z : Multiset (Fin (s+1))) (eq : numberedBins 0 D.blocks = Z.map Fin.val) (i : Fin (s+1)) :
    (D.row h i).2.length = Z.count i := by
  have c := numbered_count 0 D.blocks i.val (by have := i.isLt; omega)
  rw [eq,zero_add,count_map_eq_count' Fin.val Z Fin.val_injective] at c
  exact c.symm

end OMA.AlspachSwitch.CycleBlocks
end

section
/- # A determinant identity for the parity of complementary trees

Delete one row from the signed vertex-edge incidence matrix. Stack this
matrix above a copy in which an entry for one end of an edge is weighted
by the variable of its opposite end. The resulting square matrix is singular.
Vertex `none` indexes the deleted row. Edges have separate labels, allowing
parallel edges after suppressing the private paths of a pair of cycles. -/

namespace OMA.AlspachSwitch

open Matrix

variable {V R : Type*} [DecidableEq V] [Fintype V] [CommRing R] [IsDomain R]

private def entry (i : V) (x : Option V) : R := if some i = x then 1 else 0

omit [IsDomain R] in
private theorem sum_entry (f : V → R) (x : Option V) :
    ∑ i, f i * entry i x = x.elim 0 f := by
  cases x with
  | none => simp [entry]
  | some x => simp [entry,mul_ite]

/-- The upper rows are signed incidences; the lower rows carry the opposite
endpoint weight. The columns index labeled edges, including parallel edges. -/
def treePairMatrix (w : Option V → R) (x y : V ⊕ V → Option V) :
    Matrix (V ⊕ V) (V ⊕ V) R :=
  fun row e => match row with
    | .inl i => entry i (x e) - entry i (y e)
    | .inr i => entry i (x e) * w (y e) - entry i (y e) * w (x e)

theorem treePair_det_zero (w : Option V → R) (x y : V ⊕ V → Option V)
    (nonconstant : ∃ i, w (some i) ≠ w none) : (treePairMatrix w x y).det = 0 := by
  classical
  let a (i : V) := w none * (w none - w (some i))
  let b (i : V) := w (some i) - w none
  let coeff : V ⊕ V → R := Sum.elim a b
  apply Matrix.exists_vecMul_eq_zero_iff.mp
  refine ⟨coeff,?_,?_⟩
  · obtain ⟨i,hi⟩ := nonconstant
    intro eq
    exact hi (sub_eq_zero.mp (congrFun eq (Sum.inr i)))
  · funext e
    change ∑ i, coeff i * treePairMatrix w x y i e = 0
    rw [Fintype.sum_sum_type]
    change (∑ i, a i * (entry i (x e) - entry i (y e))) +
      (∑ i, b i * (entry i (x e) * w (y e) - entry i (y e) * w (x e))) = 0
    simp only [mul_sub,Finset.sum_sub_distrib,←mul_assoc,←Finset.sum_mul,sum_entry]
    cases hx : x e <;> cases hy : y e <;> simp [a,b] <;> ring

/-- Transposed incidence blocks. A chosen edge uses the lower block, and
every other edge uses the upper block. -/
def splitIncidence (x y : V ⊕ V → Option V) (S : Finset (V ⊕ V)) :
    Matrix (V ⊕ V) (V ⊕ V) R := fun e row =>
  match row with
  | .inl i => if e ∈ S then 0 else entry i (x e) - entry i (y e)
  | .inr i => if e ∈ S then entry i (x e) - entry i (y e) else 0

omit [Fintype V] [IsDomain R] in
theorem map_splitIncidence {K : Type*} [CommRing K] (f : R →+* K)
    (x y : V ⊕ V → Option V) (S : Finset (V ⊕ V)) :
    (splitIncidence x y S : Matrix _ _ R).map f = splitIncidence x y S := by
  ext e row
  cases row with
  | inl i =>
    by_cases h : e ∈ S <;> by_cases l : some i = x e <;> by_cases r : some i = y e <;>
      simp [Matrix.map_apply,splitIncidence,entry,h,l,r]
  | inr i =>
    by_cases h : e ∈ S <;> by_cases l : some i = x e <;> by_cases r : some i = y e <;>
      simp [Matrix.map_apply,splitIncidence,entry,h,l,r]

omit [IsDomain R] in
/-- A potential in the kernel is constant along every edge, separately in
each color. The two potentials are zero at the root. -/
theorem splitIncidence_mulVec (x y : V ⊕ V → Option V) (S : Finset (V ⊕ V))
    (f : V ⊕ V → R) (e : V ⊕ V) :
    (splitIncidence x y S).mulVec f e = if e ∈ S then
      (x e).elim 0 (f ∘ Sum.inr) - (y e).elim 0 (f ∘ Sum.inr) else
      (x e).elim 0 (f ∘ Sum.inl) - (y e).elim 0 (f ∘ Sum.inl) := by
  change (∑ i, splitIncidence x y S e i * f i) = _
  rw [Fintype.sum_sum_type]
  by_cases h : e ∈ S <;>
    simp [splitIncidence,h,mul_comm,Function.comp_def] <;>
    simp only [mul_sub,Finset.sum_sub_distrib,sum_entry]

/-- Signed generating identity for complementary incidence bases, weighted
by the endpoints of every edge in the second class. -/
theorem treePair_generating_sum (w : Option V → R) (x y : V ⊕ V → Option V)
    (nonconstant : ∃ i, w (some i) ≠ w none) :
    ∑ S : Finset (V ⊕ V), (∏ e ∈ S, (w (x e) * w (y e))) *
      (splitIncidence x y S : Matrix _ _ R).det = 0 := by
  classical
  let light : Matrix (V ⊕ V) (V ⊕ V) R := splitIncidence x y ∅
  let heavy : Matrix (V ⊕ V) (V ⊕ V) R := fun e i =>
    (w (x e) * w (y e)) * splitIncidence x y Finset.univ e i
  let scale : V ⊕ V → R := Sum.elim (fun _ => 1) (fun i => w (some i))
  have factor : (heavy + light).transpose = Matrix.diagonal scale * treePairMatrix w x y := by
    ext row e
    rw [Matrix.diagonal_mul]
    cases row with
    | inl i =>
      change heavy e (.inl i) + light e (.inl i) = 1 * (entry i (x e) - entry i (y e))
      simp [heavy,light,splitIncidence]
    | inr i =>
      change heavy e (.inr i) + light e (.inr i) = w (some i) *
        (entry i (x e) * w (y e) - entry i (y e) * w (x e))
      simp only [heavy,light,splitIncidence,Finset.mem_univ,Finset.notMem_empty,
        ite_true,ite_false,add_zero]
      unfold entry
      split_ifs <;> grind
  have z : (heavy + light).det = 0 := by
    rw [←Matrix.det_transpose,factor,Matrix.det_mul,treePair_det_zero _ _ _ nonconstant,mul_zero]
  have expand := (Matrix.detRowAlternating (n := V ⊕ V) (R := R)).toMultilinearMap.map_add_univ heavy light
  change (heavy + light).det = ∑ S : Finset (V ⊕ V), Matrix.det (S.piecewise heavy light) at expand
  rw [←z,expand]
  apply Finset.sum_congr rfl
  intro S _
  let g (e : V ⊕ V) := if e ∈ S then w (x e) * w (y e) else 1
  have eq : S.piecewise heavy light =
      Matrix.diagonal g * (splitIncidence x y S : Matrix _ _ R) := by
    ext e row
    rw [Matrix.diagonal_mul]
    by_cases h : e ∈ S <;> cases row <;>
      simp [Finset.piecewise,heavy,light,g,splitIncidence,h]
  rw [eq,Matrix.det_mul,Matrix.det_diagonal]
  congr 1
  simp [g,Finset.prod_ite_mem]

end OMA.AlspachSwitch
end

section
/- # A second partition with the same vertex degrees

A partition into two rooted incidence bases cannot be unique for its degree
sequence. The coefficients of the weighted determinant enforce this statement
over the integers, so an existence proof needs no sign convention for trees. -/

namespace OMA.AlspachSwitch

open Matrix MvPolynomial

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def endpointDegrees (x y : V ⊕ V → Option V) (S : Finset (V ⊕ V)) : Option V →₀ ℕ :=
  ∑ e ∈ S, (Finsupp.single (x e) 1 + Finsupp.single (y e) 1)

theorem endpointDegrees_sum (x y : V ⊕ V → Option V) (S : Finset (V ⊕ V)) :
    ∑ v, endpointDegrees x y S v = 2 * S.card := by
  classical
  induction S using Finset.induction with
  | empty => simp [endpointDegrees]
  | insert e S he ih =>
    simp only [endpointDegrees,Finset.sum_insert he,Finsupp.add_apply,
      Finset.sum_add_distrib,Finsupp.single_apply,Finset.sum_ite_eq,Finset.mem_univ,
      ite_true,Finset.card_insert_of_notMem he] at *
    omega

omit [Fintype V] in
private theorem monomial_form (x y : V ⊕ V → Option V) (S : Finset (V ⊕ V)) (a : ℤ) :
    (∏ e ∈ S, (X (x e) * X (y e) : MvPolynomial (Option V) ℤ)) * C a =
      monomial (endpointDegrees x y S) a := by
  induction S using Finset.induction with
  | empty => simp [endpointDegrees]
  | insert e S he ih =>
    rw [Finset.prod_insert he,mul_assoc,ih]
    simp [X,monomial_mul,endpointDegrees,Finset.sum_insert he]

/-- Two different partitions with the same degree sequence and nonsingular
incidence matrices. Edges may be parallel; their labels are retained. -/
theorem exists_second_incidence_partition [Nonempty V] (x y : V ⊕ V → Option V)
    (S : Finset (V ⊕ V)) (good : (splitIncidence x y S : Matrix _ _ ℤ).det ≠ 0) :
    ∃ T : Finset (V ⊕ V), T ≠ S ∧ endpointDegrees x y T = endpointDegrees x y S ∧
      (splitIncidence x y T : Matrix _ _ ℤ).det ≠ 0 := by
  classical
  let P := MvPolynomial (Option V) ℤ
  have z := treePair_generating_sum (X : Option V → P) x y
    (show ∃ i : V, (X (some i) : P) ≠ X none from
      ⟨Classical.arbitrary V,by exact X_injective.ne (by simp)⟩)
  have eq (T : Finset (V ⊕ V)) :
      (splitIncidence x y T : Matrix _ _ P).det = C (splitIncidence x y T : Matrix _ _ ℤ).det := by
    rw [RingHom.map_det]
    exact congrArg Matrix.det (map_splitIncidence C x y T).symm
  simp only [eq,monomial_form] at z
  let d := endpointDegrees x y S
  have co := congrArg (coeff d) z
  simp only [coeff_sum,coeff_zero,coeff_monomial] at co
  by_contra! unique
  apply good
  have single : (∑ T : Finset (V ⊕ V), if endpointDegrees x y T = d then
      (splitIncidence x y T : Matrix _ _ ℤ).det else 0) =
      (splitIncidence x y S : Matrix _ _ ℤ).det := by
    rw [Finset.sum_eq_single S]
    · simp [d]
    · intro T _ ne
      split_ifs with h
      · exact unique T ne h
      · rfl
    · simp
  simpa [←single,eq_comm] using co

/-- Undirected reachability using only the specified labeled edges. -/
def edgeConnected (x y : V ⊕ V → Option V) (S : Finset (V ⊕ V)) : Prop :=
  ∀ v, Relation.EqvGen (fun a b => ∃ e ∈ S, x e = a ∧ y e = b) none v

omit [Fintype V] [DecidableEq V] in
private theorem edgeConnected_iff (x y : V ⊕ V → Option V) (S : Finset (V ⊕ V)) :
    edgeConnected x y S ↔ ∀ f : V → ℤ,
      (∀ e ∈ S, (x e).elim 0 f = (y e).elim 0 f) → ∀ i, f i = 0 := by
  classical
  constructor
  · intro reach f equal i
    have lift (u v) (h : Relation.EqvGen (fun a b => ∃ e ∈ S, x e = a ∧ y e = b) u v) :
        u.elim 0 f = v.elim 0 f := by
      induction h with
      | rel _ _ h => obtain ⟨e,he,rfl,rfl⟩ := h; exact equal e he
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
    exact (lift _ _ (reach (some i))).symm
  · intro potentials
    let rel := Relation.EqvGen (fun a b => ∃ e ∈ S, x e = a ∧ y e = b)
    let f (v : V) : ℤ := if rel none (some v) then 0 else 1
    have eval (t : Option V) : t.elim 0 f = if rel none t then 0 else 1 := by
      cases t with
      | none => simp [rel,Relation.EqvGen.refl]
      | some => rfl
    have eq (e) (h : e ∈ S) : rel none (x e) ↔ rel none (y e) := by
      have edge : rel (x e) (y e) := .rel _ _ ⟨e,h,rfl,rfl⟩
      exact ⟨fun a => .trans _ _ _ a edge,fun a => .trans _ _ _ a (.symm _ _ edge)⟩
    have zero := potentials f (fun e h => by rw [eval,eval,eq e h])
    intro v
    cases v with
    | none => exact .refl _
    | some v =>
      by_contra h
      have := zero v
      simp [f,show ¬rel none (some v) from h] at this

theorem splitIncidence_regular_iff (x y : V ⊕ V → Option V) (S : Finset (V ⊕ V)) :
    (splitIncidence x y S : Matrix _ _ ℤ).det ≠ 0 ↔
      edgeConnected x y S ∧ edgeConnected x y Sᶜ := by
  classical
  rw [edgeConnected_iff,edgeConnected_iff,ne_eq,←Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · intro regular
    constructor
    · intro f h i
      by_contra nz
      let g : V ⊕ V → ℤ := Sum.elim (fun _ => 0) f
      apply regular
      refine ⟨g,fun z => nz (congrFun z (Sum.inr i)),?_⟩
      funext e
      rw [splitIncidence_mulVec]
      by_cases he : e ∈ S
      · exact (if_pos he).trans (sub_eq_zero.mpr (h e he))
      · rw [if_neg he]; cases x e <;> cases y e <;> simp [g]
    · intro f h i
      by_contra nz
      let g : V ⊕ V → ℤ := Sum.elim f (fun _ => 0)
      apply regular
      refine ⟨g,fun z => nz (congrFun z (Sum.inl i)),?_⟩
      funext e
      rw [splitIncidence_mulVec]
      by_cases he : e ∈ S
      · rw [if_pos he]; cases x e <;> cases y e <;> simp [g]
      · exact (if_neg he).trans (sub_eq_zero.mpr (h e (by simpa using he)))
  · rintro ⟨blue,red⟩ ⟨g,ne,eq⟩
    apply ne
    have per (e) := (splitIncidence_mulVec x y S g e).symm.trans (congrFun eq e)
    funext i
    cases i with
    | inr i => exact blue (g ∘ Sum.inr) (fun e h => sub_eq_zero.mp ((if_pos h).symm.trans (per e))) i
    | inl i => exact red (g ∘ Sum.inl) (fun e h =>
        sub_eq_zero.mp ((if_neg (Finset.mem_compl.mp h)).symm.trans (per e))) i

/-- Berman's exchange for two complementary spanning trees, expressed using
labeled edges so that it applies to the suppressed multigraph. -/
theorem complementary_tree_exchange [Nonempty V] (x y : V ⊕ V → Option V)
    (S : Finset (V ⊕ V)) (blue : edgeConnected x y S) (red : edgeConnected x y Sᶜ) :
    ∃ T : Finset (V ⊕ V), T ≠ S ∧ endpointDegrees x y T = endpointDegrees x y S ∧
      edgeConnected x y T ∧ edgeConnected x y Tᶜ := by
  obtain ⟨T,ne,degrees,ok⟩ := exists_second_incidence_partition x y S
    ((splitIncidence_regular_iff x y S).mpr ⟨blue,red⟩)
  exact ⟨T,ne,degrees,(splitIncidence_regular_iff x y T).mp ok⟩

/-- Cut the closing edge of each of two Hamilton polygons. The two
remaining spanning paths always have a different connected edge partition
with identical endpoint degrees. Restoring the two fixed closing edges
therefore gives two connected 2-regular spanning edge sets again. -/
theorem exchange_two_orders {s : ℕ} [Nonempty (Fin s)]
    (A B : Fin (s+1) ≃ Option (Fin s)) :
    let left : Fin s ⊕ Fin s → Option (Fin s) :=
      Sum.elim (fun i => A i.castSucc) (fun i => B i.castSucc)
    let right : Fin s ⊕ Fin s → Option (Fin s) :=
      Sum.elim (fun i => A i.succ) (fun i => B i.succ)
    let blue := Finset.univ.map (Function.Embedding.inr (α := Fin s) (β := Fin s))
    ∃ T : Finset (Fin s ⊕ Fin s), T ≠ blue ∧
      endpointDegrees left right T = endpointDegrees left right blue ∧
      edgeConnected left right T ∧ edgeConnected left right Tᶜ ∧
      (∃ i : Fin s, Sum.inr i ∉ T) ∧ (∃ j : Fin s, Sum.inl j ∈ T) := by
  intro left right blue
  suffices both : edgeConnected left right blue ∧ edgeConnected left right blueᶜ by
    obtain ⟨T,ne,d,connected,complement⟩ := complementary_tree_exchange left right blue both.1 both.2
    have card : T.card = blue.card := by
      have h := endpointDegrees_sum left right T
      rw [d,endpointDegrees_sum] at h
      omega
    refine ⟨T,ne,d,connected,complement,?_,?_⟩
    · by_contra! all
      apply ne
      apply Eq.symm
      apply Finset.eq_of_subset_of_card_le _ card.le
      intro e he
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
      exact all i
    · by_contra! none
      apply ne
      apply Finset.eq_of_subset_of_card_le _ card.ge
      rintro (i|i) hi
      · exact False.elim (none i hi)
      · simp [blue]
  constructor
  all_goals rw [edgeConnected_iff]; intro f he i
  · have along (j : Fin s) : (B j.castSucc).elim 0 f = (B j.succ).elim 0 f :=
      he (.inr j) (by simp [blue])
    have all (j : Fin (s+1)) : (B 0).elim 0 f = (B j).elim 0 f := by
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih => exact ih.trans (along j)
    simpa using (all (B.symm (some i))).symm.trans (all (B.symm none))
  · have along (j : Fin s) : (A j.castSucc).elim 0 f = (A j.succ).elim 0 f :=
      he (.inl j) (by simp [blue])
    have all (j : Fin (s+1)) : (A 0).elim 0 f = (A j).elim 0 f := by
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih => exact ih.trans (along j)
    simpa using (all (A.symm (some i))).symm.trans (all (A.symm none))

end OMA.AlspachSwitch
end

section
namespace OMA.AlspachSwitch

open SimpleGraph Multiset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertex occurrences counted at both ends of every edge of the leave. -/
def leaveEnds (E : Multiset (Sym2 V)) : Multiset V := E.bind Sym2.toMultiset

end OMA.AlspachSwitch
end

section
/- # Reading a connected collection of degree-two vertices as a packing cycle -/

namespace OMA.AlspachSwitch

open SimpleGraph Multiset

theorem read_connected_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (deg : G.IsCycles) (v : V)
    (active : (G.neighborSet v).Nonempty) (reachable : ∀ a b, G.Adj a b → G.Reachable v a) :
    ∃ C : Cycle (completeGraph V), C.length = G.edgeFinset.card ∧
      (C.edges : Multiset (Sym2 V)) = G.edgeFinset.val := by
  classical
  let K := G.connectedComponentMk v
  obtain ⟨p,hp,verts⟩ := deg.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := K) (v := v) rfl active
  have mem (e : Sym2 V) : e ∈ p.edges ↔ e ∈ G.edgeFinset := by
    constructor
    · exact fun h => mem_edgeFinset.mpr (p.edges_subset_edgeSet h)
    · intro h
      induction e using Sym2.ind with
      | h a b =>
        have adj := mem_edgeFinset.mp h
        have va : a ∈ p.toSubgraph.verts := by
          rw [verts]
          exact ConnectedComponent.sound (reachable a b adj).symm
        have := (hp.adj_toSubgraph_iff_of_isCycles deg va b).mpr adj
        exact p.mem_edges_toSubgraph.mp this
  have edges : (p.edges : Multiset (Sym2 V)) = G.edgeFinset.val := by
    apply Multiset.ext.mpr
    intro e
    by_cases h : e ∈ p.edges
    · exact (nodup_iff_count_eq_one.mp (show (p.edges : Multiset (Sym2 V)).Nodup from hp.isTrail.edges_nodup) _ h).trans
        (nodup_iff_count_eq_one.mp G.edgeFinset.nodup _ ((mem e).mp h)).symm
    · exact (count_eq_zero.mpr h).trans (count_eq_zero.mpr (fun h' => h ((mem e).mpr h'))).symm
  have sub (e) (he : e ∈ p.edges) : e ∈ (completeGraph V).edgeSet := by
    induction e using Sym2.ind with
    | h a b => exact (show G.Adj a b from p.edges_subset_edgeSet he).ne
  let q := p.transfer (completeGraph V) sub
  have hc : q.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    have orig := Walk.isCycle_iff_isPath_tail_and_le_length.mp hp
    refine ⟨?_,by simpa [q] using orig.2⟩
    rw [Walk.isPath_def, q.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by simp [q]; have := hp.three_le_length; omega))]
    simpa [q] using hp.support_nodup
  refine ⟨⟨v,q,hc⟩,?_,?_⟩
  · have sz := congrArg Multiset.card edges
    change q.length = _
    simpa [q] using sz
  · change (q.edges : Multiset (Sym2 V)) = _
    simpa [q] using edges

private theorem count_incident_sum {V : Type*} [DecidableEq V] [Fintype V]
    (E : Multiset (Sym2 V)) (simple : ∀ z, s(z,z) ∉ E) (x : V) :
    (∑ y, E.count s(x,y)) = (leaveEnds E).count x := by
  induction E using Multiset.induction_on with
  | empty => simp [leaveEnds]
  | cons e E ih =>
    induction e using Sym2.ind with
    | h a b =>
      have ne : a ≠ b := by rintro rfl; exact simple a (by simp)
      have tail (z : V) : s(z,z) ∉ E := fun h => simple z (by simp [h])
      have ends : leaveEnds (s(a,b) ::ₘ E) = a ::ₘ b ::ₘ leaveEnds E := by
        rw [leaveEnds,cons_bind]
        change ({a,b} : Multiset V) + E.bind Sym2.toMultiset = _
        simp [leaveEnds]
      simp only [count_cons,Finset.sum_add_distrib,ih tail,ends]
      by_cases xa : x = a
      · subst x
        have eq (y : V) : s(a,y) = s(a,b) ↔ y = b := by simp [ne]
        simp [eq,ne]
      by_cases xb : x = b
      · subst x
        have eq (y : V) : s(b,y) = s(a,b) ↔ y = a := by simp [xa]
        simp [eq,xa]
      · have eq (y : V) : s(x,y) ≠ s(a,b) := by simp [xa,xb]
        simp [eq,xa,xb]

/-- A nonempty simple leave is a single cycle if its active vertices have
degree two and all its edges are in the same connected component. -/
theorem read_cycle_edges {V : Type*} [DecidableEq V] [Fintype V]
    (E : Multiset (Sym2 V)) (nd : E.Nodup) (simple : ∀ z, s(z,z) ∉ E)
    (degrees : ∀ x ∈ leaveEnds E, (leaveEnds E).count x = 2)
    (v w : V) (start : s(v,w) ∈ E)
    (connected : ∀ x y, s(x,y) ∈ E → Relation.ReflTransGen (fun a b => s(a,b) ∈ E) v x) :
    ∃ C : Cycle (completeGraph V), C.length = E.card ∧ (C.edges : Multiset _) = E := by
  classical
  let G : SimpleGraph V := {
    Adj := fun a b => s(a,b) ∈ E
    symm := ⟨fun a b h => Sym2.eq_swap ▸ h⟩
    loopless := ⟨simple⟩ }
  have mem (e : Sym2 V) : e ∈ G.edgeFinset ↔ e ∈ E := by
    induction e using Sym2.ind with
    | h a b => exact mem_edgeFinset
  have edges : G.edgeFinset.val = E := by
    apply Multiset.ext.mpr
    intro e
    by_cases h : e ∈ E
    · exact (nodup_iff_count_eq_one.mp G.edgeFinset.nodup e ((mem e).mpr h)).trans
        (nodup_iff_count_eq_one.mp nd e h).symm
    · exact (count_eq_zero.mpr (fun he => h ((mem e).mp he))).trans (count_eq_zero.mpr h).symm
  have deg : G.IsCycles := by
    intro x active
    obtain ⟨a,ha⟩ := active
    have hx : x ∈ leaveEnds E := mem_bind.mpr
      ⟨s(x,a),ha,Sym2.mem_toMultiset.mpr (Sym2.mem_mk_left ..)⟩
    have neighbors : G.neighborFinset x = Finset.univ.filter (fun y => s(x,y) ∈ E) := by
      ext y; simp only [mem_neighborFinset,Finset.mem_filter,Finset.mem_univ,true_and]; rfl
    have count (y : V) : E.count s(x,y) = if s(x,y) ∈ E then 1 else 0 := by
      split_ifs with h
      · exact nodup_iff_count_eq_one.mp nd _ h
      · exact count_eq_zero.mpr h
    have eq := count_incident_sum E simple x
    simp_rw [count] at eq
    rw [←Finset.card_filter,←neighbors,degrees x hx] at eq
    rw [Set.ncard_eq_toFinset_card,←eq]
    congr 1
    ext y; simp
  have reach (x y : V) (h : G.Adj x y) : G.Reachable v x := by
    have rt := connected x y h
    clear h
    induction rt with
    | refl => exact .rfl
    | tail _ last ih => exact ih.trans (show G.Adj _ _ from last).reachable
  obtain ⟨C,l,e⟩ := read_connected_cycle G deg v ⟨w,start⟩ reach
  exact ⟨C,l.trans (congrArg Multiset.card edges),e.trans edges⟩

end OMA.AlspachSwitch
end

section
/- # Reading a connected labeled cycle after subdividing its edges -/

namespace OMA.AlspachSwitch

open Multiset SimpleGraph

variable {V D : Type*} [DecidableEq V] [DecidableEq D]

def arcEdges (S : Finset D) (a b : D → V) (L : D → List V) :=
  ∑ e ∈ S, route (a e) (L e) (b e)

def arcEnds (S : Finset D) (a b : D → V) : Multiset V :=
  ∑ e ∈ S, ({a e,b e} : Multiset V)

def arcInterior (S : Finset D) (L : D → List V) : Multiset V :=
  ∑ e ∈ S, (L e : Multiset V)

omit [DecidableEq V] [DecidableEq D] in
private theorem route_vertex_sum (a b : V) (L : List V) :
    leaveEnds (route a L b) = a ::ₘ b ::ₘ ((L : Multiset V) + L) := by
  induction L generalizing a with
  | nil => simp [route,leaveEnds]; rfl
  | cons t L ih =>
    change leaveEnds (s(a,t) ::ₘ route t L b) = _
    rw [leaveEnds,cons_bind]
    change ({a,t} : Multiset V) + leaveEnds (route t L b) = _
    rw [ih,show ({a,t} : Multiset V) = {a} + {t} from (singleton_add ..).symm]
    simp only [←Multiset.cons_coe,←singleton_add]; ac_rfl

omit [DecidableEq V] in
private theorem arc_vertex_sum (S : Finset D) (a b : D → V) (L : D → List V) :
    leaveEnds (arcEdges S a b L) = arcEnds S a b + arcInterior S L + arcInterior S L := by
  induction S using Finset.induction with
  | empty => simp [arcEdges,arcEnds,arcInterior,leaveEnds]
  | insert t S ht ih =>
    simp only [arcEdges,arcEnds,arcInterior,Finset.sum_insert ht] at ih ⊢
    rw [show ∀ E F : Multiset (Sym2 V), leaveEnds (E+F) = leaveEnds E + leaveEnds F
      from fun E F => add_bind E F Sym2.toMultiset,route_vertex_sum,ih]
    rw [show ({a t,b t} : Multiset V) = {a t} + {b t} from (singleton_add ..).symm]
    simp only [←singleton_add]; ac_rfl

omit [DecidableEq V] [DecidableEq D] in
private theorem path_through (E : Multiset (Sym2 V)) (a b : V) (L : List V)
    (sub : ∀ e ∈ route a L b, e ∈ E) :
    ∀ t ∈ a :: (L ++ [b]), Relation.ReflTransGen (fun i j => s(i,j) ∈ E) a t := by
  induction L generalizing a with
  | nil =>
    intro t ht
    simp at ht
    rcases ht with rfl|rfl
    · exact .refl
    · exact .single (sub _ (by simp [route]))
  | cons w L ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl|h
    · exact .refl
    · exact (.single (sub _ (by simp [route])) : Relation.ReflTransGen _ a w).trans
        (ih w (fun e he => sub e (by simp [route,he])) t h)

omit [DecidableEq V] [DecidableEq D] in
private theorem vertex_on_route (a b t u : V) (L : List V) (h : s(t,u) ∈ route a L b) :
    t ∈ a :: (L ++ [b]) := by
  induction L generalizing a with
  | nil => simp [route] at h ⊢; grind
  | cons w L ih =>
    rcases Multiset.mem_cons.mp h with eq|tail
    · simp at eq ⊢; grind
    · exact List.mem_cons_of_mem _ (ih w tail)

omit [DecidableEq V] in
private theorem arc_card (S : Finset D) (a b : D → V) (L : D → List V) :
    (arcEdges S a b L).card = ∑ e ∈ S, ((L e).length+1) := by
  have size (x y : V) (K : List V) : (route x K y).card = K.length + 1 := by
    induction K generalizing x with
    | nil => simp [route]
    | cons v K ih => simp [route,ih]
  change (arcEdges S a b L).card = _
  induction S using Finset.induction with
  | empty => simp [arcEdges]
  | insert i S hi ih =>
    unfold arcEdges at ih ⊢
    rw [Finset.sum_insert hi,card_add,size,ih,Finset.sum_insert hi]

/-- A connected 2-regular skeleton with disjoint private interiors yields a
packing cycle whenever its expanded edges are simple and loopless. -/
theorem realize_subdivided_cycle [Fintype V] (S : Finset D) (a b : D → V) (L : D → List V)
    (nd : (arcEdges S a b L).Nodup) (loopless : ∀ z, s(z,z) ∉ arcEdges S a b L)
    (deg : ∀ z ∈ arcEnds S a b, (arcEnds S a b).count z = 2)
    (privateND : (arcInterior S L).Nodup) (disj : Disjoint (arcEnds S a b) (arcInterior S L))
    (e₀ : D) (inS : e₀ ∈ S)
    (conn : ∀ e ∈ S, Relation.EqvGen (fun u v => ∃ i ∈ S, a i = u ∧ b i = v) (a e₀) (a e)) :
    ∃ C : Cycle (completeGraph V), (C.edges : Multiset _) = arcEdges S a b L ∧
      C.length = ∑ e ∈ S, ((L e).length+1) := by
  classical
  let E := arcEdges S a b L
  let rt := Relation.ReflTransGen (fun i j => s(i,j) ∈ E)
  have sub (i) (hi : i ∈ S) (k) (hk : k ∈ route (a i) (L i) (b i)) : k ∈ E :=
    Multiset.mem_of_le (Finset.single_le_sum (f := fun i => route (a i) (L i) (b i))
      (fun _ _ => zero_le _) hi) hk
  have symm (u v : V) (h : rt u v) : rt v u := by
    induction h with
    | refl => exact .refl
    | tail prev last ih => exact (.single (Sym2.eq_swap ▸ last) : rt _ _).trans ih
  have lift (u v : V) (h : Relation.EqvGen (fun u v => ∃ i ∈ S, a i = u ∧ b i = v) u v) :
      rt u v := by
    induction h with
    | rel _ _ h =>
      obtain ⟨i,hi,rfl,rfl⟩ := h
      exact path_through E _ _ _ (sub i hi) _ (by simp)
    | refl => exact .refl
    | symm _ _ _ ih => exact symm _ _ ih
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  have within (x y : V) (h : s(x,y) ∈ E) : rt (a e₀) x := by
    have member (S' : Finset D) (m : s(x,y) ∈ arcEdges S' a b L) :
        ∃ i ∈ S', s(x,y) ∈ route (a i) (L i) (b i) := by
      induction S' using Finset.induction with
      | empty => simp [arcEdges] at m
      | insert i S' hi ih =>
        simp only [arcEdges,Finset.sum_insert hi,mem_add] at m
        rcases m with h|h
        · exact ⟨i,Finset.mem_insert_self ..,h⟩
        · obtain ⟨j,hj,jh⟩ := ih h
          exact ⟨j,Finset.mem_insert_of_mem hj,jh⟩
    obtain ⟨i,hi,h⟩ := member S h
    exact (lift _ _ (conn i hi)).trans
      (path_through _ _ _ _ (sub i hi) _ (vertex_on_route _ _ _ _ _ h))
  have degrees (t : V) (h : t ∈ leaveEnds E) : (leaveEnds E).count t = 2 := by
    change t ∈ leaveEnds (arcEdges S a b L) at h
    rw [arc_vertex_sum] at h
    change (leaveEnds (arcEdges S a b L)).count t = _
    rw [arc_vertex_sum,count_add,count_add]
    by_cases he : t ∈ arcEnds S a b
    · have np : t ∉ arcInterior S L := Multiset.disjoint_left.mp disj he
      simp [deg _ he,count_eq_zero.mpr np]
    · have mem : t ∈ arcInterior S L := by simpa [he] using h
      simp [count_eq_zero.mpr he,nodup_iff_count_eq_one.mp privateND _ mem]
  have first : ∃ w, s(a e₀,w) ∈ E := by
    cases h : L e₀ with
    | nil => exact ⟨b e₀,sub _ inS _ (by simp [h,route])⟩
    | cons t ts => exact ⟨t,sub _ inS _ (by simp [h,route])⟩
  obtain ⟨w,hw⟩ := first
  obtain ⟨C,l,e⟩ := read_cycle_edges E nd loopless degrees _ _ hw within
  refine ⟨C,e,l.trans ?_⟩
  exact arc_card S a b L

/-- Realize both colors simultaneously. Each color traverses every common
vertex twice in its endpoint multiset. The same packing supplies simplicity,
and the private vertices only need to be checked once for the whole diagram. -/
theorem reassemble_two_colors [Fintype V] (S T : Finset D) (sub : T ⊆ S)
    (a b : D → V) (L : D → List V) (J : Multiset V) (ndJ : J.Nodup)
    (total : arcEnds S a b = (J+J)+(J+J)) (blue : arcEnds T a b = J+J)
    (ndL : (arcInterior S L).Nodup) (priv : Disjoint J (arcInterior S L))
    (P : Family V) (full : covered P + arcEdges S a b L = allEdges V)
    (connected : ∀ U ∈ [T,S \ T], ∃ e₀ ∈ U, ∀ e ∈ U,
      Relation.EqvGen (fun u v => ∃ i ∈ U, a i = u ∧ b i = v) (a e₀) (a e)) :
    ∃ C : Family V, covered C = allEdges V ∧ C.map SimpleGraph.Cycle.length =
      (∑ e ∈ T, ((L e).length+1)) ::ₘ (∑ e ∈ S \ T, ((L e).length+1)) ::ₘ
        P.map SimpleGraph.Cycle.length := by
  classical
  have opposite : arcEnds (S \ T) a b = J+J := by
    apply add_right_cancel (b := arcEnds T a b)
    change (∑ i ∈ S \ T, ({a i,b i} : Multiset V)) + _ = _
    rw [show arcEnds T a b = ∑ i ∈ T, ({a i,b i} : Multiset V) by rfl,Finset.sum_sdiff sub]
    exact total.trans (congrArg ((J+J)+·) blue.symm)
  have realize (U : Finset D) (mem : U ∈ [T,S \ T]) (le : U ⊆ S)
      (count : arcEnds U a b = J+J) :
      ∃ C : Cycle (completeGraph V), (C.edges : Multiset _) = arcEdges U a b L ∧
        C.length = ∑ i ∈ U, ((L i).length+1) := by
    have es : arcEdges U a b L ≤ allEdges V := by
      rw [←full]
      exact (Finset.sum_le_sum_of_subset_of_nonneg le (fun _ _ _ => zero_le _)).trans
        (Multiset.le_add_left ..)
    have ls : arcInterior U L ≤ arcInterior S L :=
      Finset.sum_le_sum_of_subset_of_nonneg le (fun _ _ _ => zero_le _)
    have nod {α} [DecidableEq α] {A B : Multiset α} (ab : A ≤ B) (h : B.Nodup) : A.Nodup :=
      nodup_iff_count_le_one.mpr (fun e => (le_iff_count.mp ab e).trans (nodup_iff_count_le_one.mp h e))
    obtain ⟨e,he,hconn⟩ := connected U mem
    apply realize_subdivided_cycle U a b L (nod es (completeGraph V).edgeFinset.nodup) _ _
      (nod ls ndL) _ e he hconn
    · intro z h; exact (show z ≠ z from mem_edgeFinset.mp (mem_of_le es h)) rfl
    · intro z hz
      rw [count] at hz ⊢
      have h := nodup_iff_count_eq_one.mp ndJ z ((mem_add.mp hz).elim id id)
      simp [h]
    · apply Multiset.disjoint_left.mpr
      intro z hz other
      rw [count] at hz
      exact Multiset.disjoint_left.mp priv ((mem_add.mp hz).elim id id) (mem_of_le ls other)
  obtain ⟨A,eA,lA⟩ := realize T (by simp) sub blue
  obtain ⟨B,eB,lB⟩ := realize (S \ T) (by simp) Finset.sdiff_subset opposite
  refine ⟨A ::ₘ B ::ₘ P,?_,by simp [lA,lB]⟩
  simp only [covered,cons_bind] at full ⊢
  rw [eA,eB]
  rw [show arcEdges S a b L = arcEdges (S \ T) a b L + arcEdges T a b L from
    (Finset.sum_sdiff sub).symm] at full
  convert full using 1
  ac_rfl

end OMA.AlspachSwitch
end

section
/- # Transporting the second partition's vertex degrees to subdivided paths -/

namespace OMA.AlspachSwitch

open Multiset

private theorem arcEnds_count {D V : Type*} [DecidableEq D] [DecidableEq V]
    (S : Finset D) (x y : D → V) (v : V) :
    (arcEnds S x y).count v =
      ∑ e ∈ S, ((if v = x e then 1 else 0) + (if v = y e then 1 else 0)) := by
  induction S using Finset.induction with
  | empty => simp [arcEnds]
  | insert e S he ih =>
    unfold arcEnds at ih ⊢
    rw [Finset.sum_insert he,Finset.sum_insert he,count_add,ih]
    congr 1
    change count v (x e ::ₘ {y e}) = _
    simp [count_cons,count_singleton,add_comm]

theorem arcEnds_exchange {V W : Type*} [DecidableEq V] [DecidableEq W]
    (x y : V ⊕ V → Option V) (label : Option V → W) (S T : Finset (V ⊕ V))
    (equal : endpointDegrees x y S = endpointDegrees x y T) :
    arcEnds S (label ∘ x) (label ∘ y) = arcEnds T (label ∘ x) (label ∘ y) := by
  classical
  have before : arcEnds S x y = arcEnds T x y := by
    ext v
    have eval (U : Finset (V ⊕ V)) : endpointDegrees x y U v = (arcEnds U x y).count v := by
      rw [arcEnds_count]
      induction U using Finset.induction with
      | empty => simp [endpointDegrees]
      | insert e U he ih =>
        unfold endpointDegrees at ih ⊢
        rw [Finset.sum_insert he,Finset.sum_insert he,Finsupp.add_apply,ih,Finsupp.add_apply]
        simp only [Finsupp.single_apply,eq_comm]
    exact (eval S).symm.trans ((congrArg (fun f : Option V →₀ ℕ => f v) equal).trans (eval T))
  have mapped (U : Finset (V ⊕ V)) : (arcEnds U x y).map label =
      arcEnds U (label ∘ x) (label ∘ y) := by
    induction U using Finset.induction with
    | empty => simp [arcEnds]
    | insert e U he ih =>
      unfold arcEnds at ih ⊢
      simp only [Finset.sum_insert he,map_add,ih]
      rfl
  rw [←mapped,←mapped,before]

end OMA.AlspachSwitch
end

section
/- # Restoring each closing arc after exchanging the two spanning paths -/

namespace OMA.AlspachSwitch

open Multiset SimpleGraph

variable {s : ℕ}

def withClosing {D : Type*} [DecidableEq D] (T : Finset D) (side : Bool) : Finset (D ⊕ Bool) :=
  insert (.inr side) (T.map Function.Embedding.inl)

private theorem oppositeClosing {D : Type*} [Fintype D] [DecidableEq D] (T : Finset D) :
    Finset.univ \ withClosing T true = withClosing Tᶜ false := by
  ext i; cases i with
  | inl e => simp [withClosing]
  | inr b => cases b <;> simp [withClosing]

private theorem closingEnds {D V : Type*} [DecidableEq D] [DecidableEq V]
    (T : Finset D) (b : Bool) (l r : D ⊕ Bool → V) :
    arcEnds (withClosing T b) l r =
      {l (.inr b),r (.inr b)} + arcEnds T (l ∘ Sum.inl) (r ∘ Sum.inl) := by
  simp [arcEnds,withClosing,Finset.sum_map]

private theorem closingConnected {V : Type*} [DecidableEq V]
    (x y : Fin s ⊕ Fin s → Option (Fin s)) (f : Option (Fin s) → V)
    (cl cr : Bool → Option (Fin s)) (T : Finset (Fin s ⊕ Fin s)) (b : Bool)
    (h : edgeConnected x y T) :
    let l := f ∘ Sum.elim x cl
    let r := f ∘ Sum.elim y cr
    ∃ e₀ ∈ withClosing T b, ∀ e ∈ withClosing T b,
      Relation.EqvGen (fun u v => ∃ i ∈ withClosing T b, l i = u ∧ r i = v) (l e₀) (l e) := by
  intro l r
  let rel := fun u v => ∃ i ∈ withClosing T b, l i = u ∧ r i = v
  have lift (a d) (path : Relation.EqvGen (fun u v => ∃ i ∈ T, x i = u ∧ y i = v) a d) :
      Relation.EqvGen rel (f a) (f d) := by
    induction path with
    | rel u v step =>
      obtain ⟨i,mem,rfl,rfl⟩ := step
      exact .rel _ _ ⟨.inl i,by simp [withClosing,mem],rfl,rfl⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh
  refine ⟨.inr b,Finset.mem_insert_self ..,fun e _ => ?_⟩
  exact .trans _ _ _ (.symm _ _ (lift _ _ (h (cl b)))) (lift _ _ (h (Sum.elim x cl e)))

/-- The two exchanged paths can be read out in the actual packing after adding
their original closing arcs. The original blue endpoints, and the total of
both colors, determine the degree constraints for the exchanged colors. -/
theorem read_exchanged_paths {V : Type*} [Fintype V] [DecidableEq V]
    (x y : Fin s ⊕ Fin s → Option (Fin s)) (f : Option (Fin s) → V)
    (cl cr : Bool → Option (Fin s)) (T initial : Finset (Fin s ⊕ Fin s))
    (degree : endpointDegrees x y T = endpointDegrees x y initial)
    (conn : edgeConnected x y T) (other : edgeConnected x y Tᶜ)
    (L : (Fin s ⊕ Fin s) ⊕ Bool → List V) (J : Multiset V) (ndJ : J.Nodup)
    (P : Family V) :
    let l := f ∘ Sum.elim x cl
    let r := f ∘ Sum.elim y cr
    let U := withClosing T true
    arcEnds Finset.univ l r = (J+J)+(J+J) →
    arcEnds (withClosing initial true) l r = J+J →
    (arcInterior Finset.univ L).Nodup → Disjoint J (arcInterior Finset.univ L) →
    covered P + arcEdges Finset.univ l r L = allEdges V →
    ∃ C : Family V, covered C = allEdges V ∧ C.map SimpleGraph.Cycle.length =
      (∑ e ∈ U, ((L e).length+1)) ::ₘ (∑ e ∈ withClosing Tᶜ false, ((L e).length+1)) ::ₘ
        P.map SimpleGraph.Cycle.length := by
  intro l r U total blue ndL priv full
  have newBlue : arcEnds U l r = J+J := by
    rw [←blue,closingEnds,closingEnds]
    exact congrArg (_ + ·) (arcEnds_exchange x y f T initial degree)
  have opp : Finset.univ \ U = withClosing Tᶜ false := oppositeClosing T
  rw [←opp]
  apply reassemble_two_colors Finset.univ U (Finset.subset_univ _) l r L J ndJ
    total newBlue ndL priv P full
  intro W h
  simp [opp] at h
  rcases h with rfl|rfl
  · exact closingConnected x y f cl cr T true conn
  · exact closingConnected x y f cl cr Tᶜ false other

end OMA.AlspachSwitch
end

section
namespace OMA.AlspachSwitch

open Multiset

/-- A multiset records one bin index for each private vertex of the longer
polygon. An adjacent slide moves a single occurrence to the neighboring bin. -/
theorem redistribute_subdivisions {s : ℕ} (R : Multiset (Fin s) → Prop)
    (step : ∀ (i j : Fin s) X, (i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      R (i ::ₘ X) → R (j ::ₘ X))
    (X Y : Multiset (Fin s)) (sz : X.card = Y.card) (init : R X) : R Y := by
  have forward (i j : Fin s) (Z) (ij : i.val ≤ j.val) :
      R (i ::ₘ Z) ↔ R (j ::ₘ Z) := by
    obtain ⟨k,hk⟩ := j
    induction k with
    | zero =>
      have eq : i = ⟨0,hk⟩ := Fin.ext (by simpa using ij)
      rw [eq]
    | succ k ih =>
      by_cases e : i = ⟨k+1,hk⟩
      · rw [e]
      · have ne : i.val ≠ k+1 := fun h => e (Fin.ext h)
        have lk : k < s := by omega
        have lt : i.val ≤ k := by change i.val ≤ k+1 at ij; omega
        exact (ih lk lt).trans ⟨step ⟨k,lk⟩ _ _ (.inl rfl),step _ ⟨k,lk⟩ _ (.inr rfl)⟩
  have move (i j : Fin s) (Z) : R (i ::ₘ Z) → R (j ::ₘ Z) := by
    rcases le_total i.val j.val with h|h
    · exact (forward i j Z h).mp
    · exact (forward j i Z h).mpr
  have transport (U W K : Multiset (Fin s)) (len : U.card = W.card) :
      R (U + K) → R (W + K) := by
    induction U using Multiset.induction_on generalizing W K with
    | empty =>
      have eq : W = 0 := card_eq_zero.mp (by simpa using len.symm)
      simp [eq]
    | cons i U ih =>
      obtain ⟨j,hj⟩ := card_pos_iff_exists_mem.mp (show 0 < W.card by simp at len; omega)
      obtain ⟨W,rfl⟩ := exists_cons_of_mem hj
      intro h
      have h' := move i j (U + K) (by simpa using h)
      have next := ih W (j ::ₘ K) (by simpa using len) (by simpa using h')
      simpa using next
  exact add_zero Y ▸ transport X Y 0 sz (by simpa using init)

/-- For a mixed second decomposition, let `base` count the shorter target
cycle's edges before adding the blue subdivisions. Assign just enough
subdivisions to a selected blue arc, and all others to an unselected arc.
A switch which finishes early also proves the goal. -/
theorem equalise_mixed_interpolation {s : ℕ} (G : Prop) (R : Multiset (Fin s) → Prop)
    (sel : Finset (Fin s)) (yes no : Fin s) (hy : yes ∈ sel) (hn : no ∉ sel)
    (X : Multiset (Fin s)) (base target : ℕ)
    (lo : base ≤ target) (hi : target ≤ base + X.card) (start : R X)
    (slide : ∀ (i j : Fin s) Z, (i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      R (i ::ₘ Z) → G ∨ R (j ::ₘ Z))
    (readout : ∀ Z, R Z → base + (Z.filter (· ∈ sel)).card = target → G) : G := by
  classical
  by_contra h
  let nt := target - base
  let Y := replicate nt yes + replicate (X.card - nt) no
  have le : nt ≤ X.card := by dsimp [nt]; omega
  have sz : X.card = Y.card := by simp [Y]; omega
  apply h
  apply readout Y (redistribute_subdivisions R
    (fun i j Z adj hz => (slide i j Z adj hz).resolve_left h) X Y sz start)
  have inside (k : ℕ) : ((replicate k yes).filter (· ∈ sel)).card = k := by
    induction k with
    | zero => simp
    | succ k ih => simp [replicate_succ,hy,ih]
  have outside (k : ℕ) : ((replicate k no).filter (· ∈ sel)).card = 0 := by
    induction k with
    | zero => simp
    | succ k ih => simp [replicate_succ,hn,ih]
  simp [Y,inside,outside,nt]
  omega

end OMA.AlspachSwitch
end

section
/- # Reaching the equalised lengths on two cyclic orders

Indices below the last index represent the path edges. The last index
represents the closing edge, which stays in its original color. -/

namespace OMA.AlspachSwitch

open Multiset

def selectedBins {s : ℕ} (T : Finset (Fin s ⊕ Fin s)) (side : Fin s → Fin s ⊕ Fin s) :
    Finset (Fin (s+1)) := (Finset.univ.filter (fun i => side i ∈ T)).image Fin.castSucc

/-- For arbitrary cyclic orders and private-vertex counts, take the second
partition and interpolate to the target. The only geometric premises are the
adjacent packing switch and the ability to read the colored, subdivided cycles. -/
theorem equalise_on_skeleton {s : ℕ} [Nonempty (Fin s)]
    (A B : Fin (s+1) ≃ Option (Fin s)) (red blue : Multiset (Fin (s+1)))
    (gap : red.card+2 ≤ blue.card) (G : Prop) (R : Multiset (Fin (s+1)) → Prop)
    (start : R blue)
    (slide : ∀ (i j : Fin (s+1)) Z, (i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      R (i ::ₘ Z) → G ∨ R (j ::ₘ Z))
    (readout :
      let l : Fin s ⊕ Fin s → Option (Fin s) :=
        Sum.elim (fun i => A i.castSucc) (fun i => B i.castSucc)
      let r : Fin s ⊕ Fin s → Option (Fin s) :=
        Sum.elim (fun i => A i.succ) (fun i => B i.succ)
      let initial := Finset.univ.map (Function.Embedding.inr (α := Fin s) (β := Fin s))
      ∀ T : Finset (Fin s ⊕ Fin s), endpointDegrees l r T = endpointDegrees l r initial →
        edgeConnected l r T → edgeConnected l r Tᶜ → ∀ Z, R Z →
        (red.filter (· ∈ selectedBins T Sum.inl)).card +
          (Z.filter (· ∈ insert (Fin.last s) (selectedBins T Sum.inr))).card = red.card+1 → G) : G := by
  classical
  obtain ⟨T,_,deg,c₁,c₂,⟨j,off⟩,_⟩ := exchange_two_orders A B
  have missing : j.castSucc ∉ insert (Fin.last s) (selectedBins T Sum.inr) := by
    intro h
    rcases Finset.mem_insert.mp h with e|h
    · have eq := congrArg Fin.val e
      have := j.isLt
      simp at eq
      omega
    · obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp h
      have e : i = j := Fin.ext (congrArg (fun z : Fin (s+1) => z.val) eq)
      exact off (e ▸ (Finset.mem_filter.mp hi).2)
  have bound : (red.filter (· ∈ selectedBins T Sum.inl)).card ≤ red.card :=
    Multiset.card_le_card (Multiset.filter_le ..)
  exact equalise_mixed_interpolation G R _ (Fin.last s) j.castSucc (Finset.mem_insert_self ..)
    missing blue _ (red.card+1) (by omega) (by omega) start slide (readout T deg c₁ c₂)

end OMA.AlspachSwitch
end

section
/- # Length and degree formulas for two cyclic orders -/

namespace OMA.AlspachSwitch
open Multiset SimpleGraph

variable {s : ℕ}

abbrev ArcKey (s : ℕ) := (Fin s ⊕ Fin s) ⊕ Bool

def arcField {α : Type*} (A B : Fin (s+1) → α) : ArcKey s → α
  | .inl (.inl i) => A i.castSucc
  | .inl (.inr i) => B i.castSucc
  | .inr false => A (Fin.last s)
  | .inr true => B (Fin.last s)

theorem sum_arcField {α : Type*} [AddCommMonoid α] (A B : Fin (s+1) → α) :
    (∑ e, arcField A B e) = (∑ i, A i) + ∑ i, B i := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_bool,
    Fin.sum_univ_castSucc A,Fin.sum_univ_castSucc B]
  simp only [arcField]
  ac_rfl

private theorem sum_chosen (T : Finset (Fin s ⊕ Fin s)) (R B : Fin (s+1) → ℕ) :
    ∑ e ∈ withClosing T true, arcField R B e =
      (∑ i ∈ selectedBins T Sum.inl, R i) +
        ∑ i ∈ insert (Fin.last s) (selectedBins T Sum.inr), B i := by
  classical
  have missing : Fin.last s ∉ selectedBins T Sum.inr := by
    rintro h
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp h
    exact Fin.castSucc_ne_last i e
  rw [Finset.sum_insert missing]
  have separate : (Sum.inr true : ArcKey s) ∉ T.map Function.Embedding.inl := by simp
  simp only [selectedBins,Finset.sum_image (fun a _ b _ h => Fin.castSucc_injective _ h),
    withClosing,Finset.sum_insert separate,Finset.sum_map,Function.Embedding.inl_apply,
    Finset.sum_filter]
  have split : (∑ e ∈ T, arcField R B (.inl e)) =
      (∑ i : Fin s, if Sum.inl i ∈ T then R i.castSucc else 0) +
       ∑ i : Fin s, if Sum.inr i ∈ T then B i.castSucc else 0 := by
    classical
    rw [←Finset.sum_filter,←Finset.sum_filter]
    have eq : T = (Finset.univ.filter (fun e : Fin s ⊕ Fin s => e ∈ T)) := by ext; simp
    conv_lhs => rw [eq,Finset.sum_filter,Fintype.sum_sum_type]
    simp [Finset.sum_filter,arcField]
  rw [split]
  change B _ + _ = _
  omega

theorem selected_private_count (T : Finset (Fin s ⊕ Fin s))
    (red blue : Multiset (Fin (s+1))) :
    ∑ e ∈ withClosing T true, arcField (fun i => red.count i) (fun i => blue.count i) e =
      (red.filter (· ∈ selectedBins T Sum.inl)).card +
      (blue.filter (· ∈ insert (Fin.last s) (selectedBins T Sum.inr))).card := by
  rw [sum_chosen]
  have count (U : Finset (Fin (s+1))) (Z : Multiset (Fin (s+1))) :
      ∑ i ∈ U, Z.count i = (Z.filter (· ∈ U)).card := by
    induction Z using Multiset.induction_on with
    | empty => simp
    | cons v Z ih =>
      by_cases h : v ∈ U <;> simp [count_cons,Finset.sum_add_distrib,ih,h]
  rw [count,count]

end OMA.AlspachSwitch
end

section
/- # Realizing the exchanged partition of two indexed cyclic orders -/

namespace OMA.AlspachSwitch
open SimpleGraph Multiset

variable {s : ℕ} {V : Type*} [DecidableEq V] [Fintype V]

private theorem field_map {α β : Type*} (f : α → β) (A B : Fin (s+1) → α) (e : ArcKey s) :
    f (arcField A B e) = arcField (f ∘ A) (f ∘ B) e := by
  rcases e with (i|i)|b
  · rfl
  · rfl
  · cases b <;> rfl

private theorem path_sum {α : Type*} [AddCommMonoid α] (B : Fin (s+1) → α) (A : Fin (s+1) → α) :
    ∑ e ∈ withClosing (Finset.univ.map (Function.Embedding.inr (α := Fin s) (β := Fin s))) true,
      arcField A B e = ∑ i, B i := by
  let T := Finset.univ.map (Function.Embedding.inr (α := Fin s) (β := Fin s))
  have sep : (Sum.inr true : ArcKey s) ∉ T.map Function.Embedding.inl := by simp
  change ∑ e ∈ withClosing T true, _ = _
  rw [withClosing,Finset.sum_insert sep,Finset.sum_map,Fin.sum_univ_castSucc B]
  unfold T
  rw [Finset.sum_map]
  simp [arcField,add_comm]

theorem realize_orders (A B : Fin (s+1) ≃ Option (Fin s)) (f : Option (Fin s) → V)
    (red blue : Multiset (Fin (s+1))) (R S : Fin (s+1) → List V)
    (sizeR : ∀ i, (R i).length = red.count i) (sizeS : ∀ i, (S i).length = blue.count i)
    (J : Multiset V) (ndJ : J.Nodup)
    (dA : (∑ i, ({f (A i),f (A (finRotate _ i))} : Multiset V)) = J+J)
    (dB : (∑ i, ({f (B i),f (B (finRotate _ i))} : Multiset V)) = J+J)
    (intND : ((∑ i, (R i : Multiset V)) + ∑ i, (S i : Multiset V)).Nodup)
    (priv : Disjoint J ((∑ i, (R i : Multiset V)) + ∑ i, (S i : Multiset V)))
    (P : Family V)
    (full : covered P + ((∑ i, route (f (A i)) (R i) (f (A (finRotate _ i)))) +
      ∑ i, route (f (B i)) (S i) (f (B (finRotate _ i)))) = allEdges V) :
    let x : Fin s ⊕ Fin s → Option (Fin s) := Sum.elim (fun i => A i.castSucc) (fun i => B i.castSucc)
    let y : Fin s ⊕ Fin s → Option (Fin s) := Sum.elim (fun i => A i.succ) (fun i => B i.succ)
    let initial := Finset.univ.map (Function.Embedding.inr (α := Fin s) (β := Fin s))
    ∀ T, endpointDegrees x y T = endpointDegrees x y initial →
      edgeConnected x y T → edgeConnected x y Tᶜ →
      (red.filter (· ∈ selectedBins T Sum.inl)).card +
        (blue.filter (· ∈ insert (Fin.last s) (selectedBins T Sum.inr))).card = red.card+1 →
      ∃ C : Family V, covered C = allEdges V ∧ C.map SimpleGraph.Cycle.length =
        ((s+1)+red.card+1) ::ₘ ((s+1)+blue.card-1) ::ₘ P.map SimpleGraph.Cycle.length := by
  intro x y initial T degree conn other counts
  let cl := fun b : Bool => if b then B (Fin.last s) else A (Fin.last s)
  let cr := fun b : Bool => if b then B 0 else A 0
  let l := f ∘ Sum.elim x cl
  let r := f ∘ Sum.elim y cr
  let L := arcField R S
  let endsA := fun i => ({f (A i),f (A (finRotate _ i))} : Multiset V)
  let endsB := fun i => ({f (B i),f (B (finRotate _ i))} : Multiset V)
  have calcFields {α} (g : V → List V → V → α) (i : ArcKey s) :
      g (l i) (L i) (r i) = arcField (fun i => g (f (A i)) (R i) (f (A (finRotate _ i))))
        (fun i => g (f (B i)) (S i) (f (B (finRotate _ i)))) i := by
    rcases i with (i|i)|b
    · change _ = g _ _ (f (A (finRotate _ i.castSucc)))
      rw [show finRotate (s+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]; rfl
    · change _ = g _ _ (f (B (finRotate _ i.castSucc)))
      rw [show finRotate (s+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]; rfl
    · cases b <;> simp [l,r,x,y,cl,cr,L,arcField]
  have ends (i) : ({l i,r i} : Multiset V) = arcField endsA endsB i :=
    calcFields (fun a _ b => ({a,b} : Multiset V)) i
  have allEnds : arcEnds Finset.univ l r = (J+J)+(J+J) := by
    simp only [arcEnds,ends,sum_arcField,dA,dB,endsA,endsB]
  have original : arcEnds (withClosing initial true) l r = J+J := by
    simp only [arcEnds,ends,initial,path_sum]; exact dB
  have ints : arcInterior Finset.univ L = (∑ i, (R i : Multiset V)) + ∑ i, (S i : Multiset V) := by
    simp only [arcInterior,L,field_map (fun q : List V => (q : Multiset V)),sum_arcField,Function.comp_def]
  have packed : covered P + arcEdges Finset.univ l r L = allEdges V := by
    simp only [arcEdges,calcFields route,sum_arcField]; exact full
  obtain ⟨C,hC,hLen⟩ := read_exchanged_paths x y f cl cr T initial degree conn other
    L J ndJ P allEnds original (ints ▸ intND) (ints ▸ priv) packed
  have ucard : (withClosing T true).card = s+1 := by
    have h := endpointDegrees_sum x y T
    rw [degree,endpointDegrees_sum] at h
    simp [initial] at h
    simp [withClosing,h]
  have size (i) : (L i).length = arcField (fun i => red.count i) (fun i => blue.count i) i := by
    rcases i with (i|i)|b
    · exact sizeR _
    · exact sizeS _
    · cases b
      · exact sizeR _
      · exact sizeS _
  have sumCount (Z : Multiset (Fin (s+1))) : (∑ i, Z.count i) = Z.card :=
    Multiset.sum_count_eq_card (fun i _ => Finset.mem_univ i)
  have first : (∑ e ∈ withClosing T true, ((L e).length+1)) = (s+1)+red.card+1 := by
    simp only [Finset.sum_add_distrib,size,selected_private_count,counts,Finset.sum_const,
      nsmul_eq_mul,mul_one,ucard,Nat.cast_id]
    omega
  have all : (∑ e, ((L e).length+1)) = (s+1+red.card)+(s+1+blue.card) := by
    simp only [Finset.sum_add_distrib,size,sum_arcField,Finset.sum_const,Finset.card_univ,
      Fintype.card_sum,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,mul_one,
      sumCount,ArcKey,Nat.cast_id]
    omega
  have opp : Finset.univ \ withClosing T true = withClosing Tᶜ false := by
    ext i; rcases i with i|b
    · simp [withClosing]
    · cases b <;> simp [withClosing]
  have tot := Finset.sum_sdiff (s₁ := withClosing T true) (s₂ := Finset.univ)
    (f := fun e => (L e).length+1) (Finset.subset_univ _)
  rw [opp,first,all] at tot
  refine ⟨C,hC,?_⟩
  rw [hLen,first,show (∑ e ∈ withClosing Tᶜ false, ((L e).length+1)) = (s+1)+blue.card-1 by omega]

end OMA.AlspachSwitch
end

section
/- # A unit length transfer for two cycles with arbitrary overlap -/

namespace OMA.AlspachSwitch

open Multiset SimpleGraph AlspachConjecture OMA.AlspachTransfer

private theorem mapped_head {n s : ℕ} {U V : KCycle n} {I J : Finset (Fin n)}
    (D : CycleBlocks U I) (E : CycleBlocks V J) (d : D.blocks.length = s+1)
    (e : E.blocks.length = s+1) (f : Equiv.Perm (Fin n))
    (h : E.blocks.map Prod.fst = (D.blocks.map Prod.fst).map f) (i : Fin (s+1)) :
    (E.row e i).1 = f (D.row d i).1 := by
  have eq := congrArg (fun l : List (Fin n) => l[i.val]?) h
  simpa [CycleBlocks.row,List.get_eq_getElem,
    List.getElem?_eq_getElem (show i.val < D.blocks.length by omega),
    List.getElem?_eq_getElem (show i.val < E.blocks.length by omega)] using eq

theorem equalise_cycles {n} (P : Family (Fin n)) (A B : KCycle n)
    (hd : Decomposes (A ::ₘ B ::ₘ P)) (gap : A.length+2 ≤ B.length)
    (hit : 2 ≤ (vertices A ∩ vertices B).card) :
    Realizes n ((A.length+1) ::ₘ (B.length-1) ::ₘ lengths P) := by
  classical
  obtain ⟨s,inst,D,E,d,e,label,ao,bo,da,eb,gap'⟩ := extract_two_orders A B hit gap
  let red := D.bins.map (Fin.cast d)
  let blue := E.bins.map (Fin.cast e)
  let H := D.blocks.map Prod.fst
  let K := E.blocks.map Prod.fst
  let R := fun Z : Multiset (Fin (s+1)) => Nonempty
    (Placement H K A.length B.length (lengths P) (red.map Fin.val) (Z.map Fin.val))
  have start : R blue := ⟨⟨A,B,P,hd,rfl,rfl,rfl,D,E,Equiv.refl _,by simp [H],by simp [K],
    D.numbered_from_bins d,E.numbered_from_bins e⟩⟩
  apply equalise_on_skeleton ao bo red blue gap' _ R start
  · intro i j Z adj hW
    obtain ⟨W⟩ : Nonempty (Placement H K A.length B.length (lengths P) (red.map Fin.val)
        (i.val ::ₘ Z.map Fin.val)) := by simpa [R] using hW
    have bound : 4 ≤ B.length := by have := A.isCycle.three_le_length; change 3 ≤ A.length at this; omega
    simpa [R] using W.slide adj (by simpa only [K,List.length_map,e] using i.isLt)
      (by simpa only [K,List.length_map,e] using j.isLt) bound
  · intro x y initial T degree conn other Z ⟨W⟩ target
    let J := vertices W.small ∩ vertices W.large
    have d' : W.D.blocks.length = s+1 := by simpa [H,d] using congrArg List.length W.smallHeads
    have e' : W.E.blocks.length = s+1 := by simpa [K,e] using congrArg List.length W.largeHeads
    let f := fun i => W.labels (label i).val
    have ah (i) : f (ao i) = (W.D.row d' i).1 := by
      rw [mapped_head D W.D d d' W.labels W.smallHeads]
      exact congrArg W.labels (by simpa [CycleBlocks.row] using da (Fin.cast d.symm i))
    have bh (i) : f (bo i) = (W.E.row e' i).1 := by
      rw [mapped_head E W.E e e' W.labels W.largeHeads]
      exact congrArg W.labels (by simpa [CycleBlocks.row] using eb (Fin.cast e.symm i))
    let rs := fun i => (W.D.row d' i).2
    let bs := fun i => (W.E.row e' i).2
    have ints : (∑ i, (rs i : Multiset (Fin n))) + ∑ i, (bs i : Multiset (Fin n)) =
        ((W.D.privateWord ++ W.E.privateWord : List _) : Multiset _) := by
      rw [W.D.row_private d',W.E.row_private e']; rfl
    have priv : Disjoint J.val ((∑ i, (rs i : Multiset (Fin n))) + ∑ i, (bs i : Multiset (Fin n))) := by
      rw [ints]
      apply Multiset.disjoint_left.mpr
      intro z hz mem
      rcases List.mem_append.mp (show z ∈ W.D.privateWord ++ W.E.privateWord from mem) with h|h
      · exact (W.D.private_vertex z h).2 hz
      · exact (W.E.private_vertex z h).2 hz
    have packed := (decomposes_iff_covered _).mp W.full
    obtain ⟨C,full,len⟩ := realize_orders ao bo f red Z rs bs
      (W.D.row_lengths d' red W.smallBins) (W.E.row_lengths e' Z W.largeBins)
      J.val J.nodup (by simpa only [ah] using W.D.row_degrees d' Finset.inter_subset_left)
      (by simpa only [bh] using W.E.row_degrees e' Finset.inter_subset_right)
      (ints ▸ both_private_nodup W.D W.E) priv W.packing (by
        simp only [ah,bh,rs,bs,←W.D.row_edges d',←W.E.row_edges e']
        simp only [covered,cons_bind] at packed ⊢; convert packed using 1; ac_rfl)
      T degree conn other target
    have a : A.length = (s+1)+red.card := by simpa [red,d] using D.length_bins
    have b : B.length = (s+1)+Z.card := by
      have count := congrArg Multiset.card W.largeBins
      have sum := W.E.length_bins
      have bl := W.lenLarge
      rw [W.E.numbered_from_bins e'] at count
      simp only [card_map] at count
      omega
    refine ⟨C,(decomposes_iff_covered _).mpr full,?_⟩
    rw [a,b,←W.lenPacking]; exact len

end OMA.AlspachSwitch
end

open SimpleGraph Multiset AlspachConjecture OMA.AlspachTransfer OMA.AlspachSwitch

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_long_cycles_R2.H2 := by
  classical
  intro n _ _ R s t
  dsimp only
  intro hs apart _ _ _ old _
  obtain ⟨C, full, lens⟩ := old
  obtain ⟨A, ha, la, rest⟩ := (map_eq_cons SimpleGraph.Cycle.length C _ _).mpr lens
  obtain ⟨B, hb, lb, rem⟩ := (map_eq_cons SimpleGraph.Cycle.length (C.erase A) _ _).mpr rest
  let P := (C.erase A).erase B
  have hd : Decomposes (A ::ₘ B ::ₘ P) := by
    simpa only [P, cons_erase hb, cons_erase ha] using full
  have hu := Finset.card_le_univ (vertices A ∪ vertices B)
  have hi := Finset.card_union_add_card_inter (vertices A) (vertices B)
  simp only [Fintype.card_fin, card_vertices, la, lb] at hu hi
  have rr : lengths P = R := rem
  simpa only [la, lb, rr] using equalise_cycles P A B hd (by omega) (by omega)
