import OMAReductions.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1_H1_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Logic.Equiv.Fintype

/-! Ancestor lists with at most one Hamilton cycle. -/

/- BHPSwitch_PolygonSwitch -/
section
namespace OMA.AlspachSwitch

open SimpleGraph Multiset

variable {V : Type*}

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

/- BHPSwitch_PinList -/
section
namespace OMA.AlspachSwitch

def pins {V : Type*} (pairs : List (V × V)) : List V :=
  pairs.flatMap fun p => [p.1, p.2]

end OMA.AlspachSwitch
end

/- BHPSwitch_SwitchArcs -/
section
namespace OMA.AlspachSwitch

open Multiset SimpleGraph

variable {V : Type*} [DecidableEq V]

def Outside (u v x : V) : Prop := x ≠ u ∧ x ≠ v

instance (u v x : V) : Decidable (Outside u v x) := inferInstanceAs (Decidable (_ ∧ _))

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

/- BHPSwitch_SwitchEndpoints -/
section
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

theorem endpoint_pairing (bound : ∀ v, G.degree v ≤ 2) :
    ∃ partner : {v // G.degree v = 1} → {v // G.degree v = 1},
      Function.Involutive partner ∧ ∀ x, partner x ≠ x ∧
        ∃ p : G.Walk x.val (partner x).val, p.IsPath := by
  classical
  let mate (x : {v // G.degree v = 1}) := (unique_other_end G bound x.val x.property).exists.choose
  have spec (x : {v // G.degree v = 1}) :
      mate x ≠ x.val ∧ G.Reachable x.val (mate x) ∧ G.degree (mate x) = 1 :=
    (unique_other_end G bound x.val x.property).exists.choose_spec
  let partner (x : {v // G.degree v = 1}) : {v // G.degree v = 1} := ⟨mate x, (spec x).2.2⟩
  refine ⟨partner, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    exact (unique_other_end G bound (partner x).val (partner x).property).unique
      (spec (partner x)) ⟨(spec x).1.symm, (spec x).2.1.symm, x.property⟩
  · intro x
    exact ⟨fun e => (spec x).1 (congrArg Subtype.val e), (spec x).2.1.exists_isPath⟩

theorem toggle_component [DecidableEq V] (bound : ∀ v, G.degree v ≤ 2) (x : V) (hx : G.degree x = 1) :
    ∃ y : V, y ≠ x ∧ ∃ selected : Finset V, ∀ v,
      Odd ((G.neighborFinset v).filter (· ∈ selected)).card ↔ v = x ∨ v = y := by
  classical
  obtain ⟨y, ⟨hy, hxy, hy1⟩, unique⟩ := unique_other_end G bound x hx
  let selected := Finset.univ.filter (G.Reachable x)
  refine ⟨y, hy, selected, ?_⟩
  intro v
  by_cases hr : G.Reachable x v
  · have hf : (G.neighborFinset v).filter (· ∈ selected) = G.neighborFinset v := by
      apply Finset.filter_true_of_mem
      intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.trans ((G.mem_neighborFinset v w).mp hw).reachable⟩
    rw [hf, G.card_neighborFinset_eq_degree]
    constructor
    · rintro ⟨k, hk⟩
      by_cases hv : v = x
      · exact Or.inl hv
      · have := bound v
        exact Or.inr (unique v ⟨hv, hr, by omega⟩)
    · rintro (rfl | rfl) <;> simp [*]
  · have hf : (G.neighborFinset v).filter (· ∈ selected) = ∅ := by
      apply Finset.filter_false_of_mem
      intro w hw hw'
      have hreach := (Finset.mem_filter.mp hw').2
      exact hr (hreach.trans ((G.mem_neighborFinset v w).mp hw).symm.reachable)
    have hvx : v ≠ x := by rintro rfl; exact hr Reachable.rfl
    have hvy : v ≠ y := by rintro rfl; exact hr hxy
    simp [hf, hvx, hvy]

end OMA.AlspachSwitch
end

/- BHPSwitch_PackingSwitch -/
section
namespace OMA.AlspachSwitch

open SimpleGraph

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

theorem family_pairs {u v : V} (hne : u ≠ v) (P : Family V) :
    ∃ ps : List (V × V), (∀ x, (pins ps).count x = incidence u v x (covered P)) ∧
      ∀ (S : Set V) (f : Sym2 V → Sym2 V), EdgeRule u v S f → compatible S ps →
        ∃ P' : Family V, P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
          covered P' = (covered P).map f ∧
          P.Rel (fun C D => D.length = C.length ∧
            (D.edges : Multiset (Sym2 V)) = (C.edges : Multiset (Sym2 V)).map f) P' := by
  induction P using Multiset.induction_on with
  | empty => exact ⟨[], by simp [pins, incidence, covered], fun _ _ _ _ => ⟨0, by simp, by simp [covered], .zero⟩⟩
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
      obtain ⟨P', hP', eP', related⟩ := sp S f rule (fun p h => comp p (List.mem_append_right _ h))
      exact ⟨C' ::ₘ P', by simp [hC', hP'], by
        simp only [covered, cons_bind, Multiset.map_add] at *
        rw [eC', eP'], .cons ⟨hC',eC'⟩ related⟩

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

theorem equal_swap_image {u v : V} (E : Multiset (Sym2 V)) (hE : E.Nodup)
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

theorem packing_switch_tracked [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (pack : (covered P).Nodup) (w : V) (hw : incidence u v w (covered P) = 1) :
    ∃ z, z ≠ w ∧ incidence u v z (covered P) = 1 ∧
      ∃ P' : Family V, (covered P').Nodup ∧ P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
        covered P' = (covered P).map (edgeSwap u v {w,z}) ∧
        ∃ S : Set V, P.Rel (fun C D => D.length = C.length ∧
          (D.edges : Multiset (Sym2 V)) = (C.edges : Multiset (Sym2 V)).map (edgeSwap u v S)) P' := by
  obtain ⟨ps, hc, hp⟩ := family_pairs hne P
  have bound (x : V) : (pins ps).count x ≤ 2 := by
    rw [hc, incidence]
    have h₁ := nodup_iff_count_le_one.mp pack s(u,x)
    have h₂ := nodup_iff_count_le_one.mp pack s(v,x)
    split <;> omega
  obtain ⟨z, hzw, hz, S, comp, ends⟩ := select_from_list ps bound w ((hc w).trans hw)
  obtain ⟨P', hl, he, related⟩ := hp S _ (edgeSwap_rule u v S) comp
  refine ⟨z, hzw, (hc z).symm.trans hz, P', ?_, hl, he.trans ?_, S, related⟩
  · rw [he, nodup_map_iff_of_injective (edgeSwap_involutive u v S).injective]
    exact pack
  · apply equal_swap_image _ pack
    intro x hx
    simpa using ends x ((hc x).trans hx)

theorem packing_switch [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (pack : (covered P).Nodup) (w : V) (hw : incidence u v w (covered P) = 1) :
    ∃ z, z ≠ w ∧ incidence u v z (covered P) = 1 ∧
      ∃ P' : Family V, (covered P').Nodup ∧ P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
        covered P' = (covered P).map (edgeSwap u v {w,z}) := by
  obtain ⟨z,hz,hi,Q,nd,lQ,eQ,_⟩ := packing_switch_tracked hne P pack w hw
  exact ⟨z,hz,hi,Q,nd,lQ,eQ⟩

theorem packing_switch_avoiding [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (pack : (covered P).Nodup) (O F : Finset V) (cut : F.card < O.card)
    (sep : Disjoint O F) (odd : ∀ x ∈ O, incidence u v x (covered P) = 1) :
    ∃ w ∈ O, ∃ z ∉ F, z ≠ w ∧ incidence u v z (covered P) = 1 ∧
      ∃ P' : Family V, P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
        covered P' = (covered P).map (edgeSwap u v {w,z}) := by
  classical
  obtain ⟨ps,hc,hp⟩ := family_pairs hne P
  have bound (x : V) : (pins ps).count x ≤ 2 := by
    rw [hc,incidence]
    have h₁ := nodup_iff_count_le_one.mp pack s(u,x)
    have h₂ := nodup_iff_count_le_one.mp pack s(v,x)
    split <;> omega
  choose mate ne hm sel comp ends using
    (fun x : O => select_from_list ps bound x ((hc x).trans (odd x x.property)))
  have flip (x : O) (z : V) (S : Set V) (c : compatible S ps)
      (h : ∀ t, (pins ps).count t = 1 → (t ∈ S ↔ t = x.val ∨ t = z)) :
      ∃ P' : Family V, P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
        covered P' = (covered P).map (edgeSwap u v {x.val,z}) := by
    obtain ⟨P',lP,eP,_⟩ := hp S _ (edgeSwap_rule ..) c
    refine ⟨P',lP,eP.trans (equal_swap_image _ pack _ _ ?_)⟩
    intro t ht
    simpa using h t ((hc t).trans ht)
  by_cases h : ∃ x, mate x ∉ F
  · obtain ⟨x,hx⟩ := h
    exact ⟨x,x.property,mate x,hx,ne x,(hc _).symm.trans (hm x),flip x _ _ (comp x) (ends x)⟩
  push Not at h
  have collision : ¬ Function.Injective (fun x : O => (⟨mate x,h x⟩ : F)) := by
    intro inj
    have := Fintype.card_le_of_injective _ inj
    simp at this
    omega
  simp only [Function.Injective,Subtype.ext_iff] at collision
  push Not at collision
  obtain ⟨x,y,same,distinct⟩ := collision
  have outside := Finset.disjoint_left.mp sep y.property
  refine ⟨x,x.property,y,outside,Ne.symm distinct,odd y y.property,?_⟩
  let S := {t : V | ¬ (t ∈ sel x ↔ t ∈ sel y)}
  apply flip x y S
  · intro p hmem
    change (¬ (_ ↔ _)) ↔ (¬ (_ ↔ _))
    rw [comp x p hmem,comp y p hmem]
  · intro t ht
    change (¬ (_ ↔ _)) ↔ _
    rw [ends x _ ht,ends y _ ht]
    have mx := ne x
    have my := ne y
    grind

end OMA.AlspachSwitch
end

/- BHPSwitch_LeaveSwitch -/
section
namespace OMA.AlspachSwitch

open Multiset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev allEdges (V : Type*) [Fintype V] [DecidableEq V] : Multiset (Sym2 V) :=
  (completeGraph V).edgeFinset.val

theorem full_count (a b : V) :
    (allEdges V).count s(a,b) = if a = b then 0 else 1 := by
  by_cases h : a = b
  · simp [allEdges, h]
  · rw [if_neg h]
    exact nodup_iff_count_eq_one.mp (completeGraph V).edgeFinset.nodup _ (mem_edgeFinset.mpr h)

theorem full_swap (u v : V) (S : Set V) : (allEdges V).map (edgeSwap u v S) = allEdges V := by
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

theorem switch_leave_avoiding {u v : V} (hne : u ≠ v) (P : Family V) (E : Multiset (Sym2 V))
    (full : covered P + E = allEdges V) (O F : Finset V) (cut : F.card < O.card)
    (sep : Disjoint O F) (odd : ∀ x ∈ O, incidence u v x E = 1) :
    ∃ w ∈ O, ∃ z ∉ F, z ≠ w ∧ incidence u v z E = 1 ∧ ∃ P' : Family V,
      P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered P' + E.map (edgeSwap u v {w,z}) = allEdges V := by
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
  obtain ⟨w,hw,z,hz,ne,hi,Q,lQ,hQ⟩ := packing_switch_avoiding hne P pack O F cut sep
    (fun x hx => (diff x).mp (odd x hx))
  exact ⟨w,hw,z,hz,ne,(diff z).mpr hi,Q,lQ,by rw [hQ,← Multiset.map_add,full,full_swap]⟩

end OMA.AlspachSwitch
end

/- SwitchEquivalence -/
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch

def CycleAgreesOn {V : Type*} (U : Set V) (C D : Cycle (completeGraph V)) : Prop :=
  C.length = D.length ∧
  (∀ x ∈ U, x ∈ C.walk.support ↔ x ∈ D.walk.support) ∧
  (∀ x ∈ U, ∀ y ∈ U, s(x,y) ∈ C.edges ↔ s(x,y) ∈ D.edges)

private theorem vertex_preserved {V : Type*} [DecidableEq V] {u v x : V}
    (hx : Outside u v x) (S : Set V) (e : Sym2 V) : x ∈ edgeSwap u v S e ↔ x ∈ e := by
  classical
  rw [edgeSwap]
  split
  · rw [Sym2.mem_map]
    constructor
    · rintro ⟨y,hy,h⟩
      have fix := Equiv.swap_apply_of_ne_of_ne hx.1 hx.2
      exact (Equiv.swap u v).injective (h.trans fix.symm) ▸ hy
    · exact fun h => ⟨x,h,Equiv.swap_apply_of_ne_of_ne hx.1 hx.2⟩
  · rfl

theorem switched_cycle_agrees {V : Type*} [DecidableEq V] {u v : V} (S : Set V)
    (C D : Cycle (completeGraph V)) (hl : D.length = C.length)
    (he : (D.edges : Multiset (Sym2 V)) = (C.edges : Multiset (Sym2 V)).map (edgeSwap u v S)) :
    CycleAgreesOn {t | Outside u v t} C D := by
  refine ⟨hl.symm,?_,?_⟩
  · intro x hx
    rw [Walk.mem_support_iff_exists_mem_edges_of_not_nil C.isCycle.not_nil,
      Walk.mem_support_iff_exists_mem_edges_of_not_nil D.isCycle.not_nil]
    change (∃ e ∈ (C.edges : Multiset (Sym2 V)), x ∈ e) ↔ ∃ e ∈ (D.edges : Multiset (Sym2 V)), x ∈ e
    rw [he]
    constructor
    · rintro ⟨e,em,xe⟩
      exact ⟨_,mem_map_of_mem _ em,(vertex_preserved hx S e).mpr xe⟩
    · rintro ⟨e,em,xe⟩
      obtain ⟨i,hi,rfl⟩ := mem_map.mp em
      exact ⟨i,hi,(vertex_preserved hx S i).mp xe⟩
  · intro x hx y hy
    change s(x,y) ∈ (C.edges : Multiset (Sym2 V)) ↔ s(x,y) ∈ (D.edges : Multiset (Sym2 V))
    rw [he]
    have fix := (edgeSwap_rule u v S).fixed x y (.inl ⟨hx,hy⟩)
    constructor
    · intro h
      exact fix ▸ mem_map_of_mem _ h
    · intro h
      obtain ⟨e,he',eq⟩ := mem_map.mp h
      exact (edgeSwap_involutive u v S).injective (eq.trans fix.symm) ▸ he'

def CycleTrace {V : Type*} [DecidableEq V] (u v : V) (C D : SimpleGraph.Cycle (completeGraph V)) :=
  CycleAgreesOn {t | Outside u v t} C D ∧
  ∀ e ∈ D.edges, e ∈ C.edges ∨ e.map (Equiv.swap u v) ∈ C.edges

theorem switched_cycle_trace {V : Type*} [DecidableEq V] {u v : V} (S : Set V)
    (C D : SimpleGraph.Cycle (completeGraph V)) (hl : D.length = C.length)
    (he : (D.edges : Multiset (Sym2 V)) = (C.edges : Multiset (Sym2 V)).map (edgeSwap u v S)) :
    CycleTrace u v C D := by
  classical
  refine ⟨switched_cycle_agrees S C D hl he,?_⟩
  intro e hm
  change e ∈ (D.edges : Multiset (Sym2 V)) at hm
  rw [he] at hm
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hm
  rw [edgeSwap]
  split
  · right
    induction a using Sym2.ind with
    | h x y => simpa using ha
  · exact Or.inl ha

theorem packing_switch_equivalent {V : Type*} [Fintype V] [DecidableEq V] {u v : V}
    (hne : u ≠ v) (P : Family V) (pack : (covered P).Nodup) (w : V)
    (hw : incidence u v w (covered P) = 1) :
    ∃ z, z ≠ w ∧ incidence u v z (covered P) = 1 ∧ ∃ Q : Family V,
      (covered Q).Nodup ∧ covered Q = (covered P).map (edgeSwap u v {w,z}) ∧
      P.Rel (CycleTrace u v) Q := by
  obtain ⟨z,ne,hi,Q,nd,_,eQ,S,rel⟩ := packing_switch_tracked hne P pack w hw
  refine ⟨z,ne,hi,Q,nd,eQ,?_⟩
  exact rel.mono (fun _ _ _ _ step => switched_cycle_trace S _ _ step.1 step.2)

end BHP
end

/- MatchingSwitch -/
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch

variable {V : Type*} [DecidableEq V]

private theorem matching_pairs (u v : V) (M : Multiset (Sym2 V)) (mate : V → V)
    (inv : Function.Involutive mate) (free : ∀ a, mate a ≠ a)
    (edge : ∀ a b, M.count s(a,b) = if mate a = b then 1 else 0) :
    ∃ ps : List (V × V), (∀ t, (pins ps).count t = incidence u v t M) ∧
      ∀ S, compatible S ps →
        M.map (edgeSwap u v S) = M ∨ M.map (edgeSwap u v S) = M.map (Sym2.map (Equiv.swap u v)) := by
  classical
  let ps : List (V × V) := if mate u = v then [] else [(mate u,mate v)]
  have symm : mate u = v ↔ mate v = u := ⟨fun h => h ▸ inv u, fun h => h ▸ inv v⟩
  refine ⟨ps,?_,?_⟩
  · intro t
    by_cases h : mate u = v
    · simp [ps,h,pins,incidence,edge,symm.mp h,Outside]
      grind
    · have h' := mt symm.mpr h
      by_cases ht : Outside u v t
      · by_cases hu : mate u = t <;> by_cases hv : mate v = t <;> simp [ps,h,pins,incidence,ht,edge,hu,hv,ht.2]
      · unfold Outside at ht
        have hu := free u
        have hv := free v
        rcases (show t = u ∨ t = v by tauto) with rfl|rfl <;>
          simp [ps,h,pins,incidence,Outside,h',hu,hv]
  · intro S comp
    have agree : mate u ≠ v → (mate u ∈ S ↔ mate v ∈ S) := by
      intro h
      exact comp (mate u,mate v) (by simp [ps,h])
    let on := mate u ∈ S ∧ mate u ≠ v
    let perm : V ≃ V := if on then Equiv.swap u v else Equiv.refl V
    have cross (a x : V) (ha : a = u ∨ a = v) (hx : Outside u v x) (hm : s(a,x) ∈ M) :
        edgeSwap u v S s(a,x) = s(perm a,perm x) := by
      have hc := count_pos.mpr hm
      rw [edge] at hc
      have m : mate a = x := by split at hc <;> simp_all
      have h : mate u ≠ v := by rcases ha with rfl|rfl <;> grind [Outside]
      have iffS : x ∈ S ↔ on := by
        rcases ha with rfl|rfl <;> subst x <;> simp [on,h,agree h]
      have px : perm x = x := by
        dsimp [perm]; split <;> simp [Equiv.swap_apply_of_ne_of_ne hx.1 hx.2]
      rw [px]
      by_cases hon : on
      · rw [(edgeSwap_rule u v S).flip a x ha hx (iffS.mpr hon)]
        simp [perm,hon]
      · rw [(edgeSwap_rule u v S).keep a x ha hx (mt iffS.mp hon)]
        simp [perm,hon]
    have mapped : M.map (edgeSwap u v S) = M.map (Sym2.map perm) := by
      apply Multiset.map_congr rfl
      intro e hm
      induction e using Sym2.ind with
      | h a b =>
        rw [Sym2.map_mk]
        by_cases ha : Outside u v a <;> by_cases hb : Outside u v b
        · rw [(edgeSwap_rule ..).fixed _ _ (.inl ⟨ha,hb⟩)]
          dsimp [perm]; split <;> simp [Equiv.swap_apply_of_ne_of_ne ha.1 ha.2,
            Equiv.swap_apply_of_ne_of_ne hb.1 hb.2]
        · rw [Sym2.eq_swap (a := a)] at hm ⊢
          rw [Sym2.eq_swap (a := perm a)]
          exact cross b a (by unfold Outside at hb; tauto) ha hm
        · exact cross a b (by unfold Outside at ha; tauto) hb hm
        · have aa : a = u ∨ a = v := by unfold Outside at ha; tauto
          have bb : b = u ∨ b = v := by unfold Outside at hb; tauto
          rw [(edgeSwap_rule ..).fixed _ _ (.inr ⟨aa,bb⟩)]
          have ne : a ≠ b := by
            rintro rfl
            have := count_pos.mpr hm
            simp [edge,free] at this
          by_cases hon : on <;> rcases aa with rfl|rfl <;> rcases bb with rfl|rfl <;>
            simp_all [perm]
    by_cases h : on
    · exact Or.inr (by simpa [perm,h] using mapped)
    · exact Or.inl (by simpa [perm,h] using mapped)

theorem packing_switch_with_matching [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (M : Multiset (Sym2 V)) (mate : V → V) (inv : Function.Involutive mate)
    (free : ∀ a, mate a ≠ a) (edge : ∀ a b, M.count s(a,b) = if mate a = b then 1 else 0)
    (nd : (covered P + M).Nodup) (w : V) (hw : incidence u v w (covered P + M) = 1) :
    ∃ z, z ≠ w ∧ incidence u v z (covered P + M) = 1 ∧ ∃ Q N,
      P.Rel (CycleTrace u v) Q ∧
      (N = M ∨ N = M.map (Sym2.map (Equiv.swap u v))) ∧
      covered Q + N = (covered P + M).map (edgeSwap u v {w,z}) := by
  obtain ⟨cs,hc,changeC⟩ := family_pairs hne P
  obtain ⟨ms,hm,changeM⟩ := matching_pairs u v M mate inv free edge
  have counts (t) : (pins (cs ++ ms)).count t = incidence u v t (covered P + M) := by
    rw [incidence_add, ← hc, ← hm]
    simp [pins]
  have bound (t) : (pins (cs ++ ms)).count t ≤ 2 := by
    rw [counts,incidence]
    have h₁ := nodup_iff_count_le_one.mp nd s(u,t)
    have h₂ := nodup_iff_count_le_one.mp nd s(v,t)
    split <;> omega
  obtain ⟨z,zw,hz,S,comp,ends⟩ := select_from_list _ bound w ((counts w).trans hw)
  obtain ⟨Q,_,eq,rel⟩ := changeC S _ (edgeSwap_rule ..)
    (fun p hp => comp p (List.mem_append_left _ hp))
  refine ⟨z,zw,(counts z).symm.trans hz,Q,M.map (edgeSwap u v S),
    rel.mono (fun _ _ _ _ h => switched_cycle_trace S _ _ h.1 h.2),
    changeM S (fun p hp => comp p (List.mem_append_right _ hp)),?_⟩
  rw [eq, ← Multiset.map_add]
  apply equal_swap_image _ nd
  intro t ht
  simpa using ends t ((counts t).trans ht)

end BHP
end

/- MixedLeaveSwitch -/
section
namespace BHP
open Multiset SimpleGraph OMA.AlspachSwitch

variable {V : Type*} [DecidableEq V]

def MatchingOrEmpty (M : Multiset (Sym2 V)) : Prop :=
  M = 0 ∨ ∃ mate : V → V, Function.Involutive mate ∧ (∀ a, mate a ≠ a) ∧
    ∀ a b, M.count s(a,b) = if mate a = b then 1 else 0

theorem matchingOrEmpty_map {M : Multiset (Sym2 V)} (h : MatchingOrEmpty M) (g : V ≃ V) :
    MatchingOrEmpty (M.map (Sym2.map g)) := by
  rcases h with rfl|⟨m,hi,hf,he⟩
  · exact Or.inl (by simp)
  refine Or.inr ⟨fun x => g (m (g.symm x)),fun x => by simp [hi _],
    fun x h => hf (g.symm x) (g.eq_symm_apply.mpr h),?_⟩
  intro a b
  obtain ⟨a,rfl⟩ := g.surjective a
  obtain ⟨b,rfl⟩ := g.surjective b
  rw [← Sym2.map_mk g a b, count_map_eq_count' _ M (Sym2.map.injective g.injective),he]
  simp

theorem switch_mixed_leave [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (M E : Multiset (Sym2 V)) (matchOK : MatchingOrEmpty M)
    (full : (covered P + M) + E = allEdges V) (w : V) (hw : incidence u v w E = 1) :
    ∃ z, z ≠ w ∧ incidence u v z E = 1 ∧ ∃ Q N,
      Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      P.Rel (CycleTrace u v) Q ∧
      (N = M ∨ N = M.map (Sym2.map (Equiv.swap u v))) ∧
      (covered Q + N) + E.map (edgeSwap u v {w,z}) = allEdges V := by
  have nd : (covered P + M).Nodup :=
    nodup_of_le (show covered P + M ≤ allEdges V by rw [← full]; exact Multiset.le_add_right ..)
      (completeGraph V).edgeFinset.nodup
  have diff (x) : incidence u v x E = 1 ↔ incidence u v x (covered P + M) = 1 := by
    by_cases hx : Outside u v x
    · have h := congrArg (incidence u v x) full
      rw [incidence_add] at h
      have ht : incidence u v x (allEdges V) = 2 := by
        simp [incidence,hx,full_count,Ne.symm hx.1,Ne.symm hx.2]
      omega
    · simp [incidence,hx]
  have chooseSwitch : ∃ z, z ≠ w ∧ incidence u v z (covered P + M) = 1 ∧ ∃ Q N,
      P.Rel (CycleTrace u v) Q ∧
      (N = M ∨ N = M.map (Sym2.map (Equiv.swap u v))) ∧
      covered Q + N = (covered P + M).map (edgeSwap u v {w,z}) := by
    rcases matchOK with rfl|⟨m,inv,free,edge⟩
    · simp only [add_zero,Multiset.map_zero,or_self] at nd diff ⊢
      obtain ⟨z,zw,hz,Q,_,eq,rel⟩ := packing_switch_equivalent hne P nd w ((diff w).mp hw)
      exact ⟨z,zw,hz,Q,0,rel,rfl,by simpa using eq⟩
    · exact packing_switch_with_matching hne P M m inv free edge nd w ((diff w).mp hw)
  obtain ⟨z,hz,hi,Q,N,rel,hm,eq⟩ := chooseSwitch
  have lengths {A B : Family V} (h : A.Rel (CycleTrace u v) B) :
      B.map SimpleGraph.Cycle.length = A.map SimpleGraph.Cycle.length := by
    induction h with
    | zero => rfl
    | cons a _ ih => simp only [map_cons,a.1.1,ih]
  exact ⟨z,hz,(diff z).mpr hi,Q,N,lengths rel,rel,hm,
    by rw [eq,← Multiset.map_add,full,full_swap]⟩

end BHP
end

/- BHPSwitch_PairMap -/
section
namespace OMA.AlspachSwitch

open Multiset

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

/- BHPSwitch_EmbeddedSwitch -/
section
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

/- EmbeddedMatchingSwitch -/
section
namespace BHP
open Multiset SimpleGraph OMA.AlspachSwitch
variable {V W : Type*} [DecidableEq V] [DecidableEq W]

theorem embedded_mixed_switch [Fintype W] (f : V ↪ W) (u v w : V) (hne : u ≠ v)
    (E : Multiset (Sym2 V)) (hw : incidence u v w E = 1) (D : Multiset (Sym2 W))
    (clear : ∀ t, incidence (f u) (f v) t D = 0)
    (fixed : ∀ S, D.map (edgeSwap (f u) (f v) S) = D)
    (P : Family W) (M : Multiset (Sym2 W)) (hm : MatchingOrEmpty M)
    (full : (covered P + M) + (E.map (Sym2.map f) + D) = allEdges W) :
    ∃ z, z ≠ w ∧ incidence u v z E = 1 ∧ ∃ (P' : Family W) (N : Multiset (Sym2 W)),
      (N = M ∨ N = M.map (Sym2.map (Equiv.swap (f u) (f v)))) ∧
      P.Rel (CycleTrace (f u) (f v)) P' ∧
      P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      (covered P' + N) + ((E.map (pairSwitch u v w z)).map (Sym2.map f) + D) = allEdges W := by
  have h (t : V) : incidence (f u) (f v) (f t) (E.map (Sym2.map f) + D) = incidence u v t E := by
    rw [incidence_add, clear, incidence_embed, Nat.add_zero]
  obtain ⟨x, hne', hx, P', N, hl, rel, hN, hf⟩ := switch_mixed_leave (fun e => hne (f.injective e)) P M _ hm full (f w)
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
  refine ⟨z, fun e => hne' (congrArg f e), hz, P', N, hN, rel, hl, ?_⟩
  rwa [Multiset.map_add, fixed, pairSwitch_eq (out w hw) (out z hz), pairSwitch_embed] at hf

end BHP
end

/- RestoreMatching -/
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch

theorem restore_matching {V : Type*} [Fintype V] [DecidableEq V] (g : V ≃ V)
    (M N : Multiset (Sym2 V)) (C : Family V) (hn : N = M ∨ N = M.map (Sym2.map g))
    (full : covered C + N = allEdges V) :
    ∃ D : Family V, covered D + M = allEdges V ∧
      D.map SimpleGraph.Cycle.length = C.map SimpleGraph.Cycle.length := by
  rcases hn with rfl|rfl
  · exact ⟨C,full,rfl⟩
  let f : completeGraph V →g completeGraph V := ⟨g.symm,fun h => g.symm.injective.ne h⟩
  have inj : Function.Injective f := g.symm.injective
  let lift (c : SimpleGraph.Cycle (completeGraph V)) : SimpleGraph.Cycle (completeGraph V) :=
    ⟨f c.base,c.walk.map f,(Walk.isCycle_map_iff_of_injective inj).mpr c.isCycle⟩
  have lengths : (C.map lift).map SimpleGraph.Cycle.length = C.map SimpleGraph.Cycle.length := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun c _ => Walk.length_map f c.walk
  have cov (P : Family V) : covered (P.map lift) =
      (covered P).map (Sym2.map g.symm) := by
    induction P using Multiset.induction_on with
    | empty => simp [covered]
    | cons c P ih =>
      rw [map_cons,show covered (lift c ::ₘ _) = _ from cons_bind ..,
        show covered (c ::ₘ P) = _ from cons_bind ..,Multiset.map_add]
      change _ + covered (P.map lift) = _ + (covered P).map _
      rw [← ih]
      exact congrArg (· + covered (P.map lift))
        (congrArg (fun l : List (Sym2 V) => (l : Multiset (Sym2 V))) (Walk.edges_map f c.walk))
  refine ⟨_,?_,lengths⟩
  rw [cov]
  have cancel : (M.map (Sym2.map g)).map (Sym2.map g.symm) = M := by
    rw [Multiset.map_map]
    simp [Sym2.map_map]
  rw [← cancel,← Multiset.map_add,full]
  apply Multiset.ext.mpr
  intro e
  induction e using Sym2.ind with
  | h a b =>
    have eq : Sym2.map g.symm s(g a,g b) = s(a,b) := by simp
    rw [← eq,count_map_eq_count' _ _ (Sym2.map.injective g.symm.injective),eq,full_count,full_count]
    simp

end BHP
end

/- PentagonFinite -/
section
namespace BHP.FiveGame
open Multiset SimpleGraph OMA.AlspachSwitch

abbrev W := Fin 15
abbrev Pairs := List (W × W)
def ed (p : W × W) : Sym2 W := s(p.1,p.2)
def graph (L : Pairs) : Multiset (Sym2 W) := ↑(L.map ed)

def ord (a b : W) : W × W := if a ≤ b then (a,b) else (b,a)
theorem ed_ord (a b : W) : ed (ord a b) = s(a,b) := by
  rw [ord]; split <;> first | rfl | exact Sym2.eq_swap

def relabel (f : W → W) (p : W × W) := ord (f p.1) (f p.2)
theorem graph_map (f : W → W) (L : Pairs) :
    graph (L.map (relabel f)) = (graph L).map (Sym2.map f) := by
  simp only [graph,List.map_map,Multiset.map_coe]
  congr 1
  apply List.map_congr_left
  rintro ⟨u,v⟩ _
  exact ed_ord (f u) (f v)

def switchPair (a b w z : W) (p : W × W) : W × W :=
  if p.1 = w ∨ p.1 = z ∨ p.2 = w ∨ p.2 = z then
    ord (Equiv.swap a b p.1) (Equiv.swap a b p.2) else p

theorem graph_switch (L : Pairs) (a b w z : W) :
    graph (L.map (switchPair a b w z)) = (graph L).map (pairSwitch a b w z) := by
  simp only [graph,List.map_map,Multiset.map_coe]
  congr 1
  apply List.map_congr_left
  rintro ⟨u,v⟩ _
  change ed (switchPair a b w z (u,v)) = pairSwitch a b w z s(u,v)
  simp only [switchPair,pairSwitch,Sym2.lift_mk]
  split <;> first | exact ed_ord .. | rfl

def countPair (L : Pairs) (a b : W) := L.countP fun p =>
  (p.1 == a && p.2 == b) || (p.1 == b && p.2 == a)

private theorem countPair_eq (L : Pairs) (a b : W) : countPair L a b = (graph L).count s(a,b) := by
  induction L with
  | nil => simp [countPair,graph]
  | cons p ps ih =>
    simp only [countPair,List.countP_cons] at ih ⊢
    rw [show graph (p::ps) = ed p ::ₘ graph ps from rfl,count_cons,← ih]
    rcases p with ⟨u,v⟩
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,ed,Sym2.eq_iff]
    grind

def one (L : Pairs) (a b x : W) :=
  x != a && x != b && countPair L a x + countPair L b x == 1

theorem one_iff (L : Pairs) (a b x : W) :
    one L a b x = true ↔ incidence a b x (graph L) = 1 := by
  simp only [one,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,countPair_eq,incidence,Outside]
  by_cases h : x ≠ a ∧ x ≠ b <;> simp [h]

def pathPairs (a : W) : List W → W → Pairs
  | [],b => [ord a b]
  | x::xs,b => ord a x :: pathPairs x xs b

theorem path_graph (a b : W) (xs : List W) : graph (pathPairs a xs b) = route a xs b := by
  induction xs generalizing a with
  | nil => simp [graph,pathPairs,route,ed_ord]
  | cons x xs ih =>
    change ed (ord a x) ::ₘ graph (pathPairs x xs b) = _
    rw [ed_ord,ih,route]

structure Five where
  root : W
  tail : List W

def good (p : Five) := decide ((p.root :: p.tail).Nodup ∧ p.tail.length = 4)
def draw (ps : List Five) := ps.flatMap fun p => pathPairs p.root p.tail p.root

private theorem realize_words {V : Type*} (f : W ↪ V) (ps : List Five) (ok : ps.all good = true) :
    ∃ Q : Family V, Q.map SimpleGraph.Cycle.length = replicate ps.length 5 ∧
      covered Q = (graph (draw ps)).map (Sym2.map f) := by
  induction ps with
  | nil => exact ⟨0,by simp,by simp [covered,draw,graph]⟩
  | cons p ps ih =>
    obtain ⟨valid,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨nd,size⟩ := of_decide_eq_true valid
    obtain ⟨R,lR,eR⟩ := ih rest
    obtain ⟨C,lC,eC⟩ := realize_polygon (f p.root) (p.tail.map f) ((List.nodup_map_iff f.injective).mpr nd)
      (by simp [size])
    refine ⟨C ::ₘ R,by simp [lC,size,lR],?_⟩
    have add : graph (draw (p::ps)) = graph (pathPairs p.root p.tail p.root) + graph (draw ps) := by
      simp [draw,graph]
    rw [add,Multiset.map_add,path_graph,map_route,← eR,← eC]
    exact cons_bind ..

def Wins (m : ℕ) (E : Multiset (Sym2 W)) := ∀ {n : ℕ} (f : W ↪ Fin n)
    (P : Family (Fin n)) (M : Multiset (Sym2 (Fin n))), MatchingOrEmpty M →
    (covered P + M) + E.map (Sym2.map f) = allEdges (Fin n) →
    ∃ Q : Family (Fin n), covered Q + M = allEdges (Fin n) ∧
      Q.map SimpleGraph.Cycle.length = replicate m 5 + P.map SimpleGraph.Cycle.length

inductive Plan where
  | finish (words : List Five)
  | switch (a b w : W) (next : W → Plan)

def Plan.check (m : ℕ) (E : Pairs) : Plan → Bool
  | .finish ps => (ps.length == m) && ps.all good && E.isPerm (draw ps)
  | .switch a b w next => a != b && one E a b w &&
      (List.finRange 15).all fun z => z == w || !(one E a b z) ||
        (next z).check m (E.map (switchPair a b w z))

theorem Plan.sound (m : ℕ) (p : Plan) (E : Pairs) (ok : p.check m E = true) : Wins m (graph E) := by
  intro n f P M hm full
  induction p generalizing E P M with
  | finish ps =>
    simp only [check,Bool.and_eq_true,beq_iff_eq,List.isPerm_iff] at ok
    obtain ⟨⟨len,valid⟩,perm⟩ := ok
    obtain ⟨Q,lQ,eQ⟩ := realize_words f ps valid
    have g : graph E = graph (draw ps) := Quot.sound (perm.map _)
    refine ⟨Q+P,?_,by rw [Multiset.map_add,lQ,len]⟩
    rw [show covered (Q+P) = covered Q + covered P by simp [covered],eQ,← g]
    convert full using 1
    ac_rfl
  | switch a b w next ih =>
    simp only [check,Bool.and_eq_true,bne_iff_ne] at ok
    obtain ⟨z,zw,hi,Q,N,hN,_,lQ,eQ⟩ := embedded_mixed_switch f a b w ok.1.1 (graph E)
      ((one_iff ..).mp ok.1.2) 0 (by simp [incidence]) (by simp) P M hm (by simpa using full)
    have branch := List.all_eq_true.mp ok.2 z (List.mem_finRange z)
    have goodN : MatchingOrEmpty N := hN.elim (fun h => h ▸ hm) (fun h => h ▸ matchingOrEmpty_map hm _)
    obtain ⟨R,eR,lR⟩ := ih z _ (by simpa [zw,(one_iff ..).mpr hi] using branch) Q N goodN
      (by simpa only [graph_switch,add_zero] using eQ)
    obtain ⟨S,eS,lS⟩ := restore_matching _ M N R hN eR
    exact ⟨S,eS,by rw [lS,lR,lQ]⟩

end BHP.FiveGame
end

/- BHPSwitch_LabelEmbedding -/
section
namespace OMA.AlspachSwitch

theorem embed_front {n k : ℕ} (front : List (Fin n)) (nodup : front.Nodup)
    (S : Finset (Fin n)) (sub : front.toFinset ⊆ S) (small : S.card ≤ k) (kn : k ≤ n) :
    ∃ f : Fin k ↪ Fin n, (∀ (i : ℕ) (hi : i < front.length),
      ∃ h : i < k, f ⟨i,h⟩ = front[i]) ∧ ∀ x ∈ S, x ∈ Set.range f := by
  classical
  obtain ⟨U, hSU, _, hk⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S) small
    (by simpa using kn)
  let rem := U \ front.toFinset
  let names := front ++ rem.toList
  have subU : front.toFinset ⊆ U := sub.trans hSU
  have nr : names.Nodup := by
    rw [List.nodup_append]
    refine ⟨nodup, rem.nodup_toList, ?_⟩
    intro x hx y hy e
    subst y
    exact (Finset.mem_sdiff.mp ((Finset.mem_toList).mp hy)).2 (List.mem_toFinset.mpr hx)
  have len : names.length = k := by
    simp only [names, List.length_append, Finset.length_toList, rem,
      Finset.card_sdiff_of_subset subU, List.toFinset_card_of_nodup nodup, hk]
    have hle := Finset.card_le_card subU
    rw [List.toFinset_card_of_nodup nodup, hk] at hle
    omega
  let f : Fin k ↪ Fin n :=
    ⟨fun i => names.get (i.cast len.symm), fun i j h => Fin.ext (congrArg (fun t : Fin names.length => t.val) (nr.injective_get h))⟩
  refine ⟨f, ?_, ?_⟩
  · intro i hi
    have hi' : i < k := by rw [← len]; exact Nat.lt_of_lt_of_le hi (by simp [names])
    exact ⟨hi', by simp [f,names, List.getElem_append_left hi]⟩
  · intro x hx
    have mem : x ∈ names := by
      by_cases h : x ∈ front
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (Finset.mem_toList.mpr
          (Finset.mem_sdiff.mpr ⟨hSU hx, by simpa using h⟩))
    obtain ⟨i,hi,e⟩ := List.getElem_of_mem mem
    exact ⟨⟨i, by omega⟩, e⟩

end OMA.AlspachSwitch
end

/- PentagonClosure -/
section
namespace BHP.FiveGame
open SimpleGraph Multiset OMA.AlspachSwitch

def Simple (E : Multiset (Sym2 W)) := E.Nodup ∧ ∀ e ∈ E, ¬e.IsDiag
def rename (E : Multiset (Sym2 W)) (f : W → W) := E.map (Sym2.map f)
def Closed (m : ℕ) (L : Pairs) := ∀ f : W → W, Simple (rename (graph L) f) → Wins m (rename (graph L) f)
def merge (i j x : W) := if x = j then i else x
def decode (code : ℕ) (x : W) : W := ⟨(code / 16 ^ x.val % 16) % 15,Nat.mod_lt _ (by decide)⟩

private theorem rename_twice (E : Multiset (Sym2 W)) (f g : W → W) :
    rename (rename E f) g = rename E (g ∘ f) := by
  simp only [rename,Multiset.map_map,Function.comp_def,Sym2.map_map]

def simpleTest (L : Pairs) := L.all (fun p => p.1 != p.2) && decide L.Nodup

private theorem simpleTest_of (L : Pairs) (h : Simple (graph L)) : simpleTest L = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨List.all_eq_true.mpr ?_,decide_eq_true (List.Nodup.of_map ed h.1)⟩
  intro p hp
  apply bne_iff_ne.mpr
  exact h.2 (ed p) (List.mem_map_of_mem hp)

abbrev Cert (m : ℕ) := {L : Pairs // Closed m L}
abbrev Row (m : ℕ) := ℕ → Option (Cert m × ℕ)

def verifyRow {m} (L : Pairs) (k : ℕ) (row : Row m) : Bool :=
  (List.range k).all fun j => (List.range j).all fun i =>
    let Q := L.map (relabel (merge (Fin.ofNat 15 i) (Fin.ofNat 15 j)))
    !simpleTest Q || match row (15*j+i) with
      | none => false
      | some (child,w) => Q.isPerm (child.val.map (relabel (decode w)))

theorem close {m} (L : Pairs) (t : Plan) (cert : t.check m L = true)
    (k : ℕ) (hk : k ≤ 15) (bound : L.all (fun p => p.1.val < k && p.2.val < k) = true)
    (row : Row m) (ok : verifyRow L k row = true) : Closed m L := by
  intro f simple n em P M hm full
  let g (i : Fin k) := f (i.castLE hk)
  by_cases inj : Function.Injective g
  · obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE hk) g (Fin.castLE_injective hk) inj
    have rep : rename (graph L) f = rename (graph L) σ := by
      apply Multiset.map_congr rfl
      intro e he
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (show e ∈ L.map ed from he)
      have b := Bool.and_eq_true_iff.mp (List.all_eq_true.mp bound p hp)
      change s(f p.1,f p.2) = s(σ p.1,σ p.2)
      exact congrArg₂ (fun a b : W => s(a,b))
        (hσ ⟨p.1.val,of_decide_eq_true b.1⟩).symm (hσ ⟨p.2.val,of_decide_eq_true b.2⟩).symm
    rw [rep] at full
    exact t.sound m L cert (σ.toEmbedding.trans em) P M hm
      (by
        rw [rename,Multiset.map_map] at full
        convert full using 3
        rename_i e _
        induction e using Sym2.ind with
        | h x y => rfl)
  · have pair : ∃ i j : Fin k, i < j ∧ g i = g j := by
      simp only [Function.Injective] at inj
      push Not at inj
      obtain ⟨i,j,eq,ne⟩ := inj
      rcases lt_or_gt_of_ne ne with h|h
      · exact ⟨i,j,h,eq⟩
      · exact ⟨j,i,h,eq.symm⟩
    obtain ⟨i,j,hij,h⟩ := pair
    let F := rename (graph L) (merge (i.castLE hk) (j.castLE hk))
    have same : rename F f = rename (graph L) f := by
      dsimp only [F]; rw [rename_twice]
      congr 1
      funext x
      by_cases e : x = j.castLE hk
      · subst x; simpa [merge,g] using h
      · simp [merge,e]
    have hs : Simple F := by
      have s := same.symm ▸ simple
      exact ⟨s.1.of_map _,fun e he d => s.2 _ (Multiset.mem_map_of_mem _ he) d.map⟩
    have hj := List.all_eq_true.mp ok j.val (List.mem_range.mpr j.isLt)
    have hit := List.all_eq_true.mp hj i.val (List.mem_range.mpr hij)
    have hcast (a : Fin k) : Fin.ofNat 15 a.val = a.castLE hk := Fin.ext (Nat.mod_eq_of_lt (lt_of_lt_of_le a.isLt hk))
    simp only [hcast] at hit
    let Q := L.map (relabel (merge (i.castLE hk) (j.castLE hk)))
    have ge : graph Q = F := graph_map .. 
    have valid := simpleTest_of Q (ge.symm ▸ hs)
    change (!simpleTest Q || _) = true at hit
    simp only [valid,Bool.not_true,Bool.false_or] at hit
    cases hrow : row (15*j.val+i.val) with
    | none => simp [hrow] at hit
    | some p =>
      obtain ⟨child,w⟩ := p
      simp only [hrow] at hit
      have e : F = rename (graph child.val) (decode w) := by
        rw [← ge,rename,← graph_map]
        exact Quot.sound ((List.isPerm_iff.mp hit).map _)
      rw [e,rename_twice] at same
      rw [← same] at simple full
      exact child.property _ simple em P M hm full

theorem run {m n} (hn : 15 ≤ n) (c : Cert m) (g : W → Fin n) (P : Family (Fin n))
    (M : Multiset (Sym2 (Fin n))) (hm : MatchingOrEmpty M)
    (full : (covered P + M) + (graph c.val).map (Sym2.map g) = allEdges (Fin n)) :
    ∃ Q : Family (Fin n), covered Q + M = allEdges (Fin n) ∧
      Q.map SimpleGraph.Cycle.length = replicate m 5 + P.map SimpleGraph.Cycle.length := by
  classical
  let S := Finset.univ.image g
  obtain ⟨f,_,hit⟩ := embed_front [] List.nodup_nil S (by simp)
    (show S.card ≤ 15 by simpa [S] using Finset.card_image_le (s := Finset.univ) (f := g)) hn
  let h := Function.invFun f ∘ g
  have factor : g = f ∘ h := by
    funext x
    exact (Function.invFun_eq (hit (g x) (Finset.mem_image_of_mem _ (Finset.mem_univ x)))).symm
  have rep : (graph c.val).map (Sym2.map g) = (rename (graph c.val) h).map (Sym2.map f) := by
    rw [factor,rename,Multiset.map_map]; simp only [Function.comp_def,Sym2.map_map]
  rw [rep] at full
  have sub : (rename (graph c.val) h).map (Sym2.map f) ≤ allEdges (Fin n) := full ▸ Multiset.le_add_left .. 
  apply c.property h _ f P M hm full
  refine ⟨(nodup_of_le sub (completeGraph (Fin n)).edgeFinset.nodup).of_map _,?_⟩
  intro e he d
  have mem := Multiset.mem_of_le sub (Multiset.mem_map_of_mem (Sym2.map f) he)
  exact (completeGraph (Fin n)).not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp mem) d.map

end BHP.FiveGame
end

namespace BHP.FiveGame.Packed
private def word (v : ℕ) : Five :=
  ⟨Fin.ofNat 15 (v/65536), [Fin.ofNat 15 (v/4096%16),Fin.ofNat 15 (v/256%16),Fin.ofNat 15 (v/16%16),Fin.ofNat 15 (v%16)]⟩
private def fin2 (a b : ℕ) := Plan.finish [word a,word b]
private def fin3 (a b c : ℕ) := Plan.finish [word a,word b,word c]
private def sw (a b w : W) (next : ℕ → Plan) := Plan.switch a b w (fun z => next z.val)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_135 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,8),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(2,5),(2,6),(3,4),(3,7)]
  let t : Plan := sw 1 2 3 (fun | 4 => fin3 0x01243 0x02518 0x16237 | 7 => fin3 0x01273 0x02518 0x14326 | 8 => fin3 0x01528 0x02143 0x16237 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := []
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_273 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(1,2),(1,5),(1,6),(3,4),(5,6),(5,7),(6,8)]
  let t : Plan := sw 0 3 1 (fun | 2 => fin3 0x03215 0x04316 0x07568 | 5 => fin3 0x02134 0x03516 0x07568 | 6 => fin3 0x02134 0x03615 0x07568 | 7 => fin3 0x02134 0x03756 0x05168 | 8 => fin3 0x02134 0x03865 0x06157 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := []
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_272 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,9),(1,2),(1,5),(1,8),(3,4),(5,6),(5,7),(8,9)]
  let t : Plan := sw 0 3 6 (fun | 1 => fin3 0x02134 0x03657 0x05189 | 2 => fin3 0x01234 0x03657 0x05189 | 5 => fin3 0x01534 0x02189 0x03657 | 7 => fin3 0x01563 0x02189 0x04375 | 9 => fin3 0x01893 0x02157 0x04365 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(123,(c3_135,1070935880950502145)),(124,(c3_135,1070935880949453825)),(126,(c3_273,1070935910965850640)),(127,(c3_273,1070935910714192400))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_274 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,9),(1,2),(1,8),(1,9),(3,4),(5,6),(5,7),(5,8)]
  let t : Plan := sw 0 3 2 (fun | 1 => sw 1 6 2 (fun | 0 => fin3 0x01857 0x03265 0x04319 | 3 => fin3 0x03657 0x04326 0x05819 | 5 => fin3 0x03157 0x04326 0x05819 | 8 => fin3 0x03265 0x04319 0x06857 | 9 => fin3 0x03185 0x04326 0x07569 | _ => .finish []) | 5 => fin3 0x01856 0x03219 0x04357 | 6 => fin3 0x01234 0x03657 0x05819 | 7 => fin3 0x01234 0x03756 0x05819 | 9 => sw 0 2 4 (fun | 5 => fin3 0x01856 0x03257 0x12439 | 6 => fin3 0x01857 0x03265 0x12439 | 7 => fin3 0x01856 0x03275 0x12439 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(123,(c3_135,1070935889538339075)),(124,(c3_135,1070935885243371780))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_275 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,9),(1,2),(3,4),(5,6),(5,7),(5,8),(6,8),(6,9)]
  let t : Plan := sw 0 1 3 (fun | 4 => sw 3 8 1 (fun | 4 => fin3 0x01485 0x02186 0x07569 | 5 => fin3 0x01435 0x02186 0x07569 | 6 => fin3 0x01436 0x02185 0x07569 | _ => .finish []) | 5 => fin3 0x01569 0x02134 0x06857 | 6 => fin3 0x01657 0x02134 0x05869 | 7 => fin3 0x01756 0x02134 0x05869 | 9 => fin3 0x01965 0x02134 0x06857 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_273,1070935910965850640)),(122,(c3_273,1070935910965850400)),(123,(c3_273,1070935910965711920)),(124,(c3_273,1070935910965711680))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_271 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,10),(1,2),(3,4),(5,6),(5,7),(5,8),(8,9),(9,10)]
  let t : Plan := sw 0 1 3 (fun | 4 => sw 3 6 0 (fun | 1 => fin3 0x01657 0x02143 0x0589a | 4 => sw 1 6 0 (fun | 2 => fin3 0x02657 0x03146 0x0589a | 3 => fin3 0x02146 0x03657 0x0589a | 5 => fin3 0x02146 0x03157 0x0589a | _ => .finish []) | 5 => fin3 0x01357 0x02143 0x0589a | _ => .finish []) | 5 => sw 3 8 1 (fun | 4 => fin3 0x01856 0x02157 0x0489a | 5 => fin3 0x0189a 0x02156 0x04357 | 9 => fin3 0x01856 0x02157 0x0439a | _ => .finish []) | 6 => fin3 0x01657 0x02134 0x0589a | 7 => fin3 0x01756 0x02134 0x0589a | 10 => sw 5 9 0 (fun | 6 => fin3 0x01a96 0x02134 0x07589 | 7 => fin3 0x01a97 0x02134 0x06589 | 10 => fin3 0x01a56 0x02134 0x07589 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_272,1070933849381548560)),(136,(c3_274,1070934944598209040)),(122,(c3_272,1070933849381548320)),(137,(c3_274,1070934944598208800)),(123,(c3_272,1070933849381409840)),(138,(c3_274,1070934944598070320)),(124,(c3_272,1070933849381409600)),(139,(c3_274,1070934944598070080)),(141,(c3_275,1070934944598209040)),(142,(c3_275,1070934944346550800))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_006 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(3,4),(4,7)]
  let t : Plan := fin3 0x01243 0x02315 0x06147
  let rows : List (ℕ × (Cert 3 × ℕ)) := []
  ⟨E,close E t (by decide +kernel) 8 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_008 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6),(2,3),(2,5),(3,4),(4,5)]
  let t : Plan := fin3 0x01234 0x02513 0x05416
  let rows : List (ℕ × (Cert 3 × ℕ)) := []
  ⟨E,close E t (by decide +kernel) 7 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_007 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6),(2,3),(2,7),(3,4),(4,7)]
  let t : Plan := fin3 0x01274 0x02315 0x03416
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(110,(c3_008,1070935975390360080)),(111,(c3_008,1070935975374631440))]
  ⟨E,close E t (by decide +kernel) 8 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_009 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(2,3),(2,5),(3,4),(5,7)]
  let t : Plan := fin3 0x01257 0x02315 0x03416
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(109,(c3_008,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 8 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_005 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(1,5),(1,6),(2,3),(2,7),(3,4),(7,8)]
  let t : Plan := fin3 0x01278 0x02315 0x03416
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(109,(c3_006,1070935971363828240)),(124,(c3_007,1070935975390360080)),(110,(c3_009,1070935971363828240)),(111,(c3_009,1070935971348099600))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_044 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(2,7),(2,8),(3,4),(3,5),(3,6),(3,7)]
  let t : Plan := fin3 0x01435 0x02136 0x03728
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(124,(c3_006,1070935975390232835))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_010 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(1,5),(1,6),(2,7),(2,8),(3,4),(3,7)]
  let t : Plan := fin3 0x01372 0x03415 0x06128
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(124,(c3_007,1070935975390298640)),(110,(c3_009,1070935971360683280)),(111,(c3_009,1070935971343906320))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_083 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,8),(1,2),(1,3),(1,6),(3,4),(3,5),(3,6),(3,7),(4,5),(6,8)]
  let t : Plan := sw 1 4 0 (fun | 2 => fin3 0x02436 0x03168 0x04537 | 5 => fin3 0x02134 0x03516 0x07368 | 6 => fin3 0x02134 0x03546 0x07368 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(62,(c3_009,1070935958496813360)),(77,(c3_009,1070935962791715120)),(124,(c3_009,1070935974060836400)),(125,(c3_009,1070935974060774960))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_082 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,9),(1,2),(1,3),(1,8),(3,4),(3,5),(3,6),(3,7),(4,5),(8,9)]
  let t : Plan := sw 3 4 0 (fun | 1 => fin3 0x01436 0x02189 0x04537 | 6 => fin3 0x01346 0x02189 0x04537 | 7 => fin3 0x01347 0x02189 0x04536 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(62,(c3_005,1070935636374266160)),(77,(c3_005,1070935705093677360)),(124,(c3_044,1070935894340535315)),(139,(c3_010,1070935949906886960)),(125,(c3_044,1070935890045568275)),(140,(c3_010,1070935949906825520)),(126,(c3_083,1070935910965850640)),(127,(c3_083,1070935910714192400))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_019 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(1,3),(1,4),(2,3),(2,4),(2,5),(2,6),(3,4),(6,7)]
  let t : Plan := fin3 0x01234 0x02413 0x05267
  let rows : List (ℕ × (Cert 3 × ℕ)) := []
  ⟨E,close E t (by decide +kernel) 8 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_021 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(1,3),(1,4),(2,4),(2,5),(3,4),(3,5),(5,6),(6,7)]
  let t : Plan := fin3 0x01243 0x02567 0x04135
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_008,1070935975138640400)),(94,(c3_008,1070935975136665920))]
  ⟨E,close E t (by decide +kernel) 8 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_022 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(1,3),(1,4),(2,4),(2,5),(3,4),(3,6),(5,6),(5,7)]
  let t : Plan := fin3 0x01257 0x02413 0x04365
  let rows : List (ℕ × (Cert 3 × ℕ)) := []
  ⟨E,close E t (by decide +kernel) 8 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_020 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,8),(1,2),(1,3),(1,4),(2,4),(2,5),(3,4),(3,6),(6,7),(7,8)]
  let t : Plan := fin3 0x01342 0x03678 0x04125
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_009,1070935970589062160)),(92,(c3_019,1070935967085638160)),(107,(c3_006,1070935970860450050)),(109,(c3_009,1070935970589061440)),(95,(c3_021,1070935967085638160)),(110,(c3_022,1070935971363828240))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_036 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(2,3),(2,5),(3,4),(4,5),(4,6),(5,7)]
  let t : Plan := fin3 0x01257 0x02345 0x03146
  let rows : List (ℕ × (Cert 3 × ℕ)) := []
  ⟨E,close E t (by decide +kernel) 8 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_040 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,7),(0,8),(1,2),(1,3),(1,4),(2,3),(2,5),(3,4),(5,6),(5,8),(6,7)]
  let t : Plan := fin3 0x01325 0x02143 0x07658
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_009,1070935967085638160)),(93,(c3_009,1070935967085630000)),(79,(c3_019,1070935962508534800)),(94,(c3_036,1070935967085638160)),(109,(c3_022,1070935971363766800)),(124,(c3_021,1070935975390298640))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_038 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(4,6),(5,6),(6,7)]
  let t : Plan := sw 0 1 4 (fun | 5 => fin3 0x01234 0x02467 0x03156 | 6 => fin3 0x01234 0x02465 0x03167 | 7 => fin3 0x01234 0x02465 0x03176 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := []
  ⟨E,close E t (by decide +kernel) 8 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_042 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(2,3),(2,8),(3,4),(5,6),(6,7),(6,8)]
  let t : Plan := sw 0 1 4 (fun | 5 => fin3 0x01234 0x02867 0x03156 | 6 => fin3 0x01234 0x02865 0x03167 | 7 => fin3 0x01234 0x02865 0x03176 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(79,(c3_022,1070935962539992080)),(94,(c3_006,1070935967085506820)),(109,(c3_022,1070935970593055760)),(124,(c3_038,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_102 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,8),(1,2),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6),(6,7),(7,8)]
  let t : Plan := sw 1 3 2 (fun | 4 => fin3 0x01453 0x02364 0x05678 | 5 => fin3 0x01543 0x02364 0x05678 | 6 => fin3 0x01643 0x02354 0x05678 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_019,1070935967082561840)),(106,(c3_038,1070935971276936240)),(92,(c3_019,1070935967081513520)),(107,(c3_038,1070935971292664880))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_103 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,8),(1,2),(3,4),(3,5),(3,7),(4,5),(4,6),(5,6),(6,7),(6,8)]
  let t : Plan := sw 0 1 3 (fun | 4 => fin3 0x01468 0x02135 0x34567 | 5 => fin3 0x01568 0x02134 0x35467 | 8 => fin3 0x01864 0x02135 0x34567 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_006,1070935966830777345)),(106,(c3_036,1070935969782715200)),(92,(c3_006,1070935966829728770)),(107,(c3_036,1070935969515328320))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_104 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(3,4),(3,5),(3,7),(4,5),(4,6),(5,6),(6,8),(7,8)]
  let t : Plan := sw 0 1 3 (fun | 4 => fin3 0x01345 0x02146 0x35687 | 5 => fin3 0x01346 0x02154 0x35687 | 6 => fin3 0x01345 0x02164 0x35687 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_022,1070935969782653760)),(121,(c3_022,1070935974060832320)),(107,(c3_022,1070935969515266880)),(122,(c3_022,1070935973793445440))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_101 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,9),(1,2),(3,4),(3,5),(3,7),(4,5),(4,6),(5,6),(7,8),(8,9)]
  let t : Plan := sw 1 3 2 (fun | 4 => fin3 0x01465 0x02354 0x03789 | 5 => fin3 0x01564 0x02345 0x03789 | 7 => fin3 0x01789 0x02345 0x03564 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_020,1070935773809029440)),(106,(c3_040,1070935812747973440)),(121,(c3_042,1070935902825894720)),(92,(c3_020,1070935773807981120)),(107,(c3_040,1070935808454054720)),(122,(c3_042,1070935902841623360)),(124,(c3_083,1070935898597689140)),(125,(c3_083,1070935898580911925)),(111,(c3_102,1070935842514809360)),(126,(c3_103,1070935910965850640)),(141,(c3_104,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_027 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(2,5),(2,6),(3,4),(3,5),(4,6),(5,6)]
  let t : Plan := fin3 0x01256 0x02643 0x04135
  let rows : List (ℕ × (Cert 3 × ℕ)) := []
  ⟨E,close E t (by decide +kernel) 7 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_026 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(2,5),(2,6),(3,4),(3,5),(4,7),(5,7)]
  let t : Plan := fin3 0x01352 0x03475 0x04126
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(111,(c3_027,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 8 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_025 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(2,5),(2,6),(3,4),(3,7),(4,8),(7,8)]
  let t : Plan := sw 0 3 2 (fun | 5 => fin3 0x01234 0x03526 0x13784 | 6 => fin3 0x01234 0x03625 0x13784 | 7 => fin3 0x01325 0x03487 0x04126 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(107,(c3_006,1070935971363827970)),(122,(c3_006,1070935975390298370)),(110,(c3_026,1070935971363828240)),(125,(c3_026,1070935975390298640)),(111,(c3_026,1070935971348099600)),(126,(c3_026,1070935975374570000))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_045 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,6),(0,8),(1,2),(1,3),(1,4),(2,7),(2,8),(3,4),(3,7),(4,5),(5,6)]
  let t : Plan := fin3 0x01372 0x03456 0x04128
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(77,(c3_006,1070935962539999490)),(110,(c3_036,1070935971360751920)),(125,(c3_026,1070935975387141440)),(111,(c3_026,1070935970593124880))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_111 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(3,4),(3,5),(3,7),(4,5),(4,6),(5,8),(6,7),(7,8)]
  let t : Plan := sw 0 1 3 (fun | 4 => fin3 0x01435 0x02137 0x45876 | 5 => fin3 0x01534 0x02137 0x45876 | 7 => fin3 0x01734 0x02135 0x45876 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_026,1070935967003914560)),(121,(c3_026,1070935975056912720)),(92,(c3_026,1070935966987137600)),(122,(c3_026,1070935975040135760))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_110 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(3,4),(3,5),(3,8),(4,5),(4,6),(5,9),(6,7),(8,9)]
  let t : Plan := sw 1 8 0 (fun | 2 => fin3 0x02834 0x03598 0x05467 | 3 => fin3 0x02134 0x03598 0x05467 | 9 => fin3 0x02195 0x03467 0x04538 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_025,1070935773809029440)),(121,(c3_045,1070935881455784240)),(136,(c3_045,1070935949906817360)),(92,(c3_025,1070935773807981120)),(122,(c3_045,1070935877160817200)),(137,(c3_045,1070935945611850320)),(126,(c3_103,1070935902911681040)),(141,(c3_103,1070935971363828240)),(127,(c3_111,1070935910965850640)),(142,(c3_111,1070935966832874000))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_148 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(1,2),(1,3),(1,4),(1,5),(1,6),(2,4),(2,6),(3,4),(3,6),(4,5),(5,6)]
  let t : Plan := fin3 0x01243 0x02615 0x13654
  let rows : List (ℕ × (Cert 3 × ℕ)) := []
  ⟨E,close E t (by decide +kernel) 7 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_147 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(1,2),(1,3),(1,4),(1,5),(1,7),(2,4),(2,6),(3,4),(3,7),(4,5),(5,6)]
  let t : Plan := fin3 0x01265 0x02413 0x15437
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(93,(c3_008,1070935975138697265)),(111,(c3_148,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 8 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_278 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,8),(1,2),(1,3),(1,5),(2,7),(2,8),(3,4),(3,6),(5,6),(5,7)]
  let t : Plan := fin3 0x01563 0x02134 0x05728
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(92,(c3_009,1070935966026780960)),(108,(c3_009,1070935971327267120)),(109,(c3_147,1070935971363824385)),(126,(c3_147,1070935974601961985))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_061 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(3,4),(3,5),(4,5),(4,6),(5,6),(6,7)]
  let t : Plan := fin3 0x01345 0x02146 0x03567
  let rows : List (ℕ × (Cert 3 × ℕ)) := []
  ⟨E,close E t (by decide +kernel) 8 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_279 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,8),(1,2),(1,5),(1,6),(2,7),(2,8),(3,4),(3,5),(3,6),(5,7)]
  let t : Plan := fin3 0x01534 0x02163 0x05728
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(109,(c3_026,1070935970856260160)),(111,(c3_061,1070935970239879200)),(126,(c3_026,1070935975356666720))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_146 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,8),(1,2),(1,3),(1,4),(1,7),(1,8),(2,4),(2,6),(3,4),(3,7),(4,5),(5,6)]
  let t : Plan := fin3 0x01342 0x03718 0x12654
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(75,(c3_009,1070935962267628560)),(93,(c3_009,1070935967080464945)),(110,(c3_026,1070935970857435185)),(125,(c3_147,1070935975390360080)),(111,(c3_147,1070935971348022290)),(126,(c3_026,1070935974869345025))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_108 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,6),(0,7),(1,2),(3,4),(3,5),(3,7),(4,5),(4,6),(5,6),(5,7),(6,7)]
  let t : Plan := sw 0 1 3 (fun | 4 => fin3 0x01357 0x02146 0x34567 | 6 => fin3 0x01354 0x02167 0x34657 | 7 => fin3 0x01354 0x02176 0x34657 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_008,1070935974788612880)),(77,(c3_008,1070935974771835680))]
  ⟨E,close E t (by decide +kernel) 8 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_107 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,6),(0,7),(1,2),(3,4),(3,5),(3,8),(4,5),(4,6),(5,6),(5,8),(6,7)]
  let t : Plan := sw 1 3 2 (fun | 4 => fin3 0x01467 0x02354 0x03856 | 5 => fin3 0x01567 0x02346 0x03854 | 8 => fin3 0x01853 0x02346 0x04567 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_009,1070935962439660560)),(121,(c3_061,1070935975389377040)),(77,(c3_009,1070935962422883360)),(122,(c3_061,1070935975389376800)),(127,(c3_108,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_280 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(1,5),(1,6),(2,7),(2,8),(3,4),(5,7),(5,8),(6,7)]
  let t : Plan := sw 1 3 2 (fun | 4 => fin3 0x01572 0x03285 0x04167 | 5 => fin3 0x01672 0x03285 0x04357 | 6 => fin3 0x01572 0x03285 0x04367 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(93,(c3_147,1070935966028870145)),(123,(c3_147,1070935974587216130)),(94,(c3_147,1070935965760438785)),(124,(c3_147,1070935974318784770)),(126,(c3_108,1070935974871176240))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_277 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,9),(1,2),(1,5),(1,6),(2,8),(2,9),(3,4),(5,7),(5,8),(6,7)]
  let t : Plan := sw 3 5 1 (fun | 4 => fin3 0x01675 0x02854 0x03129 | 7 => fin3 0x01673 0x02134 0x05829 | 8 => fin3 0x01675 0x02134 0x03829 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(107,(c3_083,1070935838470374930)),(93,(c3_278,1070935773812109840)),(108,(c3_279,1070935842514809360)),(123,(c3_146,1070935910162706690)),(94,(c3_278,1070935773812048400)),(109,(c3_279,1070935842514747920)),(124,(c3_146,1070935909894275330)),(126,(c3_107,1070935902846538800)),(141,(c3_111,1070935970592986160)),(142,(c3_280,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_052 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,6),(0,8),(1,2),(1,3),(1,4),(3,4),(3,7),(4,5),(4,7),(4,8),(5,6)]
  let t : Plan := fin3 0x01374 0x02143 0x06548
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(77,(c3_009,1070935962267627840)),(107,(c3_019,1070935970813256720)),(111,(c3_009,1070935969782653760))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_016 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(1,7),(1,8),(3,4),(3,7),(4,5),(4,6)]
  let t : Plan := fin3 0x01345 0x02146 0x03718
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(110,(c3_006,1070935970857374480)),(111,(c3_006,1070935970588943120))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_024 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(2,5),(2,6),(3,4),(3,5),(4,5),(4,7)]
  let t : Plan := fin3 0x01345 0x02147 0x03526
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(94,(c3_008,1070935975136665920))]
  ⟨E,close E t (by decide +kernel) 8 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_282 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,8),(1,2),(1,3),(1,5),(3,4),(3,6),(4,5),(4,7),(5,6),(7,8)]
  let t : Plan := fin3 0x01365 0x02154 0x03478
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_007,1070935970857435920)),(92,(c3_021,1070935967084466960)),(107,(c3_147,1070935971363824385)),(111,(c3_024,1070935971296854320)),(126,(c3_147,1070935974066066435))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_138 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,8),(1,2),(1,3),(1,4),(1,5),(1,6),(2,5),(2,6),(3,4),(3,7),(5,7),(5,8)]
  let t : Plan := fin3 0x01258 0x02613 0x14375
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(124,(c3_026,1070935975390298625)),(111,(c3_026,1070935971325092705)),(126,(c3_022,1070935974599872545))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_087 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,8),(1,2),(1,3),(1,6),(3,4),(3,5),(4,5),(4,6),(4,7),(6,8)]
  let t : Plan := fin3 0x01346 0x02168 0x03547
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(62,(c3_009,1070935958496817440)),(77,(c3_036,1070935962791719200)),(125,(c3_024,1070935975324307760))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_281 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,9),(1,2),(1,3),(1,5),(3,4),(3,6),(5,6),(5,7),(7,8),(8,9)]
  let t : Plan := fin3 0x01563 0x02134 0x05789
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_010,1070935889269969680)),(92,(c3_020,1070935773810938640)),(107,(c3_045,1070935820556456720)),(122,(c3_278,1070935910965850640)),(108,(c3_052,1070935820556522000)),(123,(c3_016,1070935909641556995)),(109,(c3_282,1070935842514809360)),(124,(c3_138,1070935898014171395)),(126,(c3_087,1070935889979789840)),(141,(c3_146,1070935948835304705))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_284 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,8),(1,2),(1,5),(1,6),(3,4),(3,5),(3,6),(5,6),(6,7),(7,8)]
  let t : Plan := fin3 0x01534 0x02163 0x05678
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(107,(c3_061,1070935970239879200)),(109,(c3_061,1070935971328315920))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_285 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,8),(1,2),(1,5),(1,6),(3,4),(3,5),(3,6),(5,7),(6,7),(6,8)]
  let t : Plan := fin3 0x01534 0x02163 0x05768
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(107,(c3_036,1070935970321671440)),(109,(c3_036,1070935969782711600))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_137 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,8),(1,2),(1,3),(1,4),(1,5),(1,6),(2,5),(2,6),(3,4),(3,5),(5,7),(7,8)]
  let t : Plan := fin3 0x01578 0x02143 0x13526
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(109,(c3_026,1070935971358585425)),(124,(c3_026,1070935975390360065)),(111,(c3_026,1070935971325158225)),(126,(c3_026,1070935975356932865))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_283 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,9),(1,2),(1,5),(1,6),(3,4),(3,5),(3,6),(5,7),(7,8),(8,9)]
  let t : Plan := fin3 0x01534 0x02163 0x05789
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_044,1070935889269953360)),(107,(c3_045,1070935820556440400)),(122,(c3_279,1070935910965850640)),(123,(c3_044,1070935880682123600)),(109,(c3_045,1070935811966644560)),(124,(c3_279,1070935910965711920)),(111,(c3_284,1070935842514809360)),(126,(c3_285,1070935910965850640)),(141,(c3_137,1070935971297767685))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_287 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,8),(1,2),(1,5),(1,6),(3,4),(3,5),(3,7),(5,7),(6,7),(7,8)]
  let t : Plan := fin3 0x01675 0x02153 0x04378
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(107,(c3_009,1070935970321667360)),(94,(c3_024,1070935967001948480))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_286 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,9),(1,2),(1,5),(1,6),(3,4),(3,5),(3,8),(5,7),(6,7),(8,9)]
  let t : Plan := fin3 0x01675 0x02153 0x04389
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_005,1070935898128135425)),(107,(c3_040,1070935821339993360)),(122,(c3_146,1070935910162706690)),(93,(c3_052,1070935752105480720)),(94,(c3_282,1070935773812048400)),(109,(c3_045,1070935811966583120)),(126,(c3_285,1070935910965850640)),(141,(c3_138,1070935971297767685)),(127,(c3_287,1070935910965850640)),(142,(c3_278,1070935949387772240))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_065 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(3,4),(3,8),(4,6),(4,8),(5,6),(6,7)]
  let t : Plan := sw 0 1 4 (fun | 5 => fin3 0x01384 0x02156 0x03467 | 6 => fin3 0x01384 0x02165 0x03467 | 7 => fin3 0x01384 0x02176 0x03465 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(122,(c3_038,1070935975390360080)),(125,(c3_061,1070935975390360080)),(127,(c3_061,1070935974855586320))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_288 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,9),(1,2),(1,5),(1,6),(3,4),(3,8),(3,9),(5,7),(5,8),(6,7)]
  let t : Plan := sw 0 1 3 (fun | 4 => fin3 0x01675 0x02139 0x14385 | 6 => fin3 0x01576 0x02134 0x05839 | 9 => fin3 0x01675 0x02134 0x15839 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(107,(c3_042,1070935838437025040)),(122,(c3_025,1070935902156821280)),(93,(c3_016,1070935772220429315)),(108,(c3_044,1070935811962712400)),(94,(c3_138,1070935765138616580)),(109,(c3_279,1070935842514670400)),(126,(c3_065,1070935902861546000)),(141,(c3_138,1070935971296719110)),(142,(c3_279,1070935949387772240))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_289 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,9),(1,2),(1,5),(1,6),(3,4),(5,6),(5,7),(6,7),(6,8),(8,9)]
  let t : Plan := sw 3 7 0 (fun | 4 => fin3 0x01574 0x02165 0x07689 | 5 => fin3 0x01534 0x02165 0x07689 | 6 => fin3 0x01634 0x02157 0x05689 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(107,(c3_102,1070935842514670640)),(122,(c3_107,1070935902846538800)),(93,(c3_052,1070935752105480720)),(108,(c3_284,1070935842514809360)),(123,(c3_065,1070935902861546000)),(94,(c3_052,1070935747810578960)),(109,(c3_284,1070935842514747920)),(124,(c3_065,1070935902877274640)),(142,(c3_107,1070935973965427760))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_290 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,9),(1,2),(1,5),(1,6),(3,4),(5,7),(5,8),(6,7),(6,8),(6,9)]
  let t : Plan := sw 3 7 0 (fun | 4 => fin3 0x01574 0x02167 0x05869 | 5 => fin3 0x01534 0x02167 0x05869 | 6 => fin3 0x01634 0x02157 0x05869 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(107,(c3_103,1070935842511475760)),(122,(c3_103,1070935910962517040)),(93,(c3_016,1070935772220429315)),(108,(c3_285,1070935842514809360)),(123,(c3_285,1070935910965850640)),(94,(c3_016,1070935772220429060)),(109,(c3_285,1070935842514747920)),(124,(c3_285,1070935910965789200))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_291 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,5),(1,6),(3,4),(5,7),(5,8),(6,7),(6,9),(8,9)]
  let t : Plan := sw 0 3 1 (fun | 2 => fin3 0x03215 0x04316 0x57698 | 5 => fin3 0x02134 0x03516 0x57698 | 6 => fin3 0x02134 0x03615 0x57698 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(107,(c3_104,1070935842511475760)),(122,(c3_111,1070935902157673520)),(137,(c3_111,1070935970592986160)),(108,(c3_137,1070935838422216965)),(123,(c3_138,1070935902846726405)),(138,(c3_138,1070935971296719110)),(109,(c3_137,1070935838422155525)),(124,(c3_138,1070935902846664965)),(139,(c3_138,1070935971296657670))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_292 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,9),(1,2),(1,5),(1,6),(3,4),(5,7),(5,8),(6,7),(7,8),(7,9)]
  let t : Plan := sw 0 3 1 (fun | 2 => sw 0 7 3 (fun | 4 => fin3 0x05879 0x12375 0x13476 | 6 => fin3 0x04316 0x05879 0x12375 | 8 => fin3 0x04315 0x08579 0x12376 | _ => .finish []) | 5 => fin3 0x02134 0x03579 0x15876 | 9 => fin3 0x02134 0x03975 0x15876 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(107,(c3_083,1070935838470374930)),(122,(c3_103,1070935910714053680)),(93,(c3_087,1070935752541950480)),(108,(c3_044,1070935811962712400)),(123,(c3_287,1070935910965850640)),(94,(c3_087,1070935748263760400)),(109,(c3_044,1070935811961667920)),(124,(c3_287,1070935910965789200))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_276 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,10),(1,2),(1,5),(1,6),(3,4),(5,7),(5,8),(6,7),(8,9),(9,10)]
  let t : Plan := sw 3 7 0 (fun | 4 => fin3 0x01574 0x02167 0x0589a | 5 => fin3 0x01534 0x02167 0x0589a | 6 => fin3 0x01634 0x02157 0x0589a | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(136,(c3_082,1070934666162407505)),(107,(c3_101,1070932750135022640)),(122,(c3_110,1070933631193715760)),(137,(c3_277,1070934944598209040)),(93,(c3_281,1070931650643505680)),(108,(c3_283,1070932750138356240)),(123,(c3_286,1070933849381548560)),(138,(c3_288,1070934944598209040)),(94,(c3_281,1070931650643444240)),(109,(c3_283,1070932750138294800)),(124,(c3_286,1070933849381487120)),(139,(c3_288,1070934944598147600)),(126,(c3_289,1070933849381548560)),(141,(c3_290,1070934944598209040)),(156,(c3_291,1070935975390360080)),(142,(c3_292,1070934944598209040)),(157,(c3_277,1070935486336610640))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_014 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(1,7),(1,8),(2,5),(2,6),(3,4),(3,7)]
  let t : Plan := sw 0 4 2 (fun | 5 => fin3 0x01426 0x03718 0x12543 | 6 => fin3 0x01425 0x03718 0x12643 | 8 => fin3 0x01425 0x03126 0x17348 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(79,(c3_009,1070935962267628560)),(94,(c3_009,1070935966294160400)),(110,(c3_009,1070935970857366800)),(111,(c3_009,1070935970588931600))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_100 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,7),(0,9),(1,2),(3,4),(3,5),(3,8),(4,5),(4,6),(4,8),(4,9),(6,7)]
  let t : Plan := sw 1 3 2 (fun | 4 => fin3 0x01453 0x02384 0x07649 | 5 => fin3 0x01543 0x02384 0x07649 | 8 => fin3 0x01843 0x02354 0x07649 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_052,1070935705093681680)),(91,(c3_014,1070935773809029440)),(121,(c3_052,1070935910446805520)),(77,(c3_052,1070935705093681440)),(92,(c3_014,1070935773807981120)),(122,(c3_052,1070935910446805280)),(110,(c3_083,1070935829878212660)),(127,(c3_083,1070935898631243060))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_294 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,9),(1,2),(1,6),(1,7),(1,8),(1,9),(3,4),(5,6),(5,7),(5,8)]
  let t : Plan := sw 3 5 4 (fun | 6 => fin3 0x01754 0x02163 0x05819 | 7 => fin3 0x01654 0x02173 0x05819 | 8 => fin3 0x01654 0x02175 0x03819 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(93,(c3_016,1070935772757307905)),(108,(c3_016,1070935841475736065)),(123,(c3_016,1070935910178435585)),(94,(c3_016,1070935772488876545)),(109,(c3_016,1070935841207304705)),(124,(c3_016,1070935909910004225))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_149 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(1,2),(1,3),(1,4),(1,6),(1,8),(2,5),(2,7),(3,4),(3,8),(5,6),(6,7)]
  let t : Plan := sw 1 5 0 (fun | 3 => fin3 0x02143 0x05276 0x16538 | 4 => fin3 0x02183 0x05276 0x13456 | 8 => fin3 0x02143 0x05276 0x13856 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(78,(c3_007,1070935962538082865)),(108,(c3_007,1070935970591146545)),(79,(c3_147,1070935962791719440)),(109,(c3_147,1070935971348099600)),(125,(c3_147,1070935974602945040)),(127,(c3_147,1070935974569521680))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_109 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,7),(0,8),(1,2),(3,4),(3,5),(3,7),(4,5),(4,6),(5,7),(5,8),(6,7)]
  let t : Plan := sw 0 1 3 (fun | 4 => fin3 0x01458 0x02137 0x34675 | 7 => fin3 0x01758 0x02134 0x35467 | 8 => fin3 0x01854 0x02137 0x34675 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_007,1070935962267628560)),(91,(c3_024,1070935967003914560)),(77,(c3_007,1070935962266580000)),(92,(c3_024,1070935966987137600)),(126,(c3_108,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_295 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,9),(1,2),(1,6),(1,7),(2,5),(2,8),(3,4),(5,6),(5,7),(8,9)]
  let t : Plan := sw 1 3 2 (fun | 4 => fin3 0x01652 0x03289 0x04175 | 6 => fin3 0x01752 0x03289 0x04365 | 7 => fin3 0x01652 0x03289 0x04375 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(93,(c3_282,1070935773811971120)),(108,(c3_282,1070935842514670640)),(123,(c3_149,1070935910950121730)),(94,(c3_282,1070935773811970880)),(109,(c3_282,1070935842514670400)),(124,(c3_149,1070935910950060290)),(126,(c3_109,1070935910446605360)),(141,(c3_280,1070935974871314960)),(127,(c3_109,1070935910430876720)),(142,(c3_280,1070935974855586320))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_140 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,7),(1,2),(1,3),(1,4),(1,5),(1,7),(3,4),(3,5),(5,6),(5,8),(6,7),(7,8)]
  let t : Plan := fin3 0x01567 0x02143 0x13587
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(92,(c3_026,1070935967035499265)),(122,(c3_026,1070935975088562945)),(94,(c3_026,1070935967003918385)),(124,(c3_026,1070935975056982065))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_296 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,9),(1,2),(1,6),(1,7),(2,8),(2,9),(3,4),(5,6),(5,7),(5,8)]
  let t : Plan := sw 3 5 4 (fun | 6 => fin3 0x01754 0x02163 0x05829 | 7 => fin3 0x01654 0x02173 0x05829 | 8 => fin3 0x01654 0x02175 0x03829 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(93,(c3_138,1070935765172167425)),(108,(c3_138,1070935829596676865)),(123,(c3_140,1070935900765305090)),(94,(c3_138,1070935765155390465)),(109,(c3_138,1070935829579899905)),(124,(c3_140,1070935900765243650)),(141,(c3_111,1070935974866936880)),(142,(c3_111,1070935974850163760))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_062 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(3,4),(3,7),(4,5),(4,6),(5,7),(5,8)]
  let t : Plan := fin3 0x01345 0x02146 0x03758
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(107,(c3_036,1070935971363828240)),(111,(c3_061,1070935971348099600))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_297 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,9),(1,2),(1,6),(1,7),(3,4),(3,5),(3,8),(5,6),(5,7),(8,9)]
  let t : Plan := fin3 0x01653 0x02175 0x04389
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_016,1070935910178435585)),(122,(c3_140,1070935900765305090)),(94,(c3_045,1070935743515545920)),(109,(c3_045,1070935811966587200)),(126,(c3_062,1070935880947356720)),(141,(c3_279,1070935958496613200)),(127,(c3_062,1070935880678986800)),(142,(c3_279,1070935958480884560))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_298 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,9),(1,2),(1,6),(1,7),(3,4),(3,8),(3,9),(5,6),(5,7),(5,8)]
  let t : Plan := sw 0 6 2 (fun | 3 => fin3 0x01634 0x05839 0x12657 | 4 => fin3 0x01643 0x05839 0x12657 | 9 => fin3 0x01693 0x04385 0x12657 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_014,1070935880950502160)),(122,(c3_149,1070935910950121730)),(93,(c3_010,1070935743511679280)),(108,(c3_010,1070935811962720560)),(94,(c3_278,1070935743496008000)),(109,(c3_278,1070935811947049280)),(141,(c3_278,1070935949654110560)),(142,(c3_278,1070935949385675120))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_122 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,9),(1,2),(3,4),(3,5),(3,8),(4,5),(4,6),(4,7),(6,8),(6,9)]
  let t : Plan := sw 1 3 2 (fun | 4 => fin3 0x01453 0x02386 0x07469 | 5 => fin3 0x01543 0x02386 0x07469 | 8 => fin3 0x01869 0x02346 0x03547 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_010,1070935636370077200)),(76,(c3_062,1070935705093681680)),(121,(c3_087,1070935910965850640)),(62,(c3_010,1070935636369028640)),(77,(c3_062,1070935705093681440)),(122,(c3_087,1070935910965850400)),(140,(c3_109,1070935970859405840)),(127,(c3_107,1070935894322000400))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_293 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,10),(1,2),(1,6),(1,7),(3,4),(5,6),(5,7),(5,8),(8,9),(9,10)]
  let t : Plan := sw 3 5 4 (fun | 6 => fin3 0x01754 0x02163 0x0589a | 7 => fin3 0x01654 0x02173 0x0589a | 8 => fin3 0x01654 0x02175 0x0389a | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_100,1070933291892298800)),(136,(c3_294,1070934944598209040)),(122,(c3_295,1070933849381548560)),(137,(c3_296,1070934944598209040)),(93,(c3_281,1070931650643366960)),(108,(c3_281,1070932750138217520)),(123,(c3_297,1070933849381548560)),(138,(c3_298,1070934944598209040)),(94,(c3_281,1070931650643366720)),(109,(c3_281,1070932750138217280)),(124,(c3_297,1070933849381487120)),(139,(c3_298,1070934944598147600)),(141,(c3_122,1070934391272133680)),(156,(c3_277,1070935490377822560)),(142,(c3_122,1070934386977231920)),(157,(c3_277,1070935486082855280))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_145 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,3),(1,4),(1,8),(1,9),(2,5),(2,7),(3,4),(3,8),(5,6),(6,7)]
  let t : Plan := sw 4 6 1 (fun | 3 => fin3 0x01652 0x03819 0x12763 | 5 => fin3 0x01672 0x03819 0x12543 | 7 => fin3 0x01652 0x03819 0x12743 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_014,1070935773812109840)),(91,(c3_135,1070935773812109840)),(78,(c3_005,1070935691955339795)),(93,(c3_016,1070935769785435155)),(108,(c3_005,1070935828857422355)),(79,(c3_146,1070935705093681680)),(94,(c3_140,1070935763577223440)),(109,(c3_146,1070935842499080720)),(125,(c3_146,1070935910178435600)),(140,(c3_025,1070935966832993025)),(126,(c3_140,1070935901018011920)),(141,(c3_149,1070935975390360080)),(127,(c3_146,1070935910145012240)),(142,(c3_025,1070935966296253185))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_300 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,9),(1,2),(1,5),(1,6),(3,4),(5,6),(5,8),(6,7),(6,9),(7,8)]
  let t : Plan := sw 3 7 0 (fun | 4 => fin3 0x01567 0x02169 0x04785 | 6 => fin3 0x01587 0x02165 0x04369 | 8 => fin3 0x01567 0x02169 0x04385 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(105,(c3_273,1070935842514809360)),(107,(c3_109,1070935841743967280)),(122,(c3_103,1070935910965650480)),(93,(c3_005,1070935765254542595)),(108,(c3_062,1070935821088346640)),(123,(c3_287,1070935910714053680)),(94,(c3_005,1070935765253494020)),(109,(c3_062,1070935816794427920)),(124,(c3_287,1070935910714053440)),(143,(c3_107,1070935969670464560))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_299 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,10),(1,2),(1,5),(1,9),(3,4),(5,6),(5,8),(6,7),(7,8),(9,10)]
  let t : Plan := sw 3 7 0 (fun | 4 => fin3 0x01567 0x0219a 0x04785 | 6 => fin3 0x01587 0x0219a 0x04365 | 8 => fin3 0x01567 0x0219a 0x04385 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(105,(c3_272,1070932750138356240)),(106,(c3_100,1070932196675638320)),(92,(c3_110,1070931505184842800)),(107,(c3_295,1070932750138356000)),(122,(c3_110,1070933566769144880)),(93,(c3_286,1070931650643366960)),(108,(c3_297,1070932750138217520)),(123,(c3_286,1070933849129751600)),(138,(c3_145,1070934403718591745)),(94,(c3_286,1070931650643366720)),(109,(c3_297,1070932750138217280)),(124,(c3_286,1070933849129751360)),(139,(c3_145,1070934403718530305)),(141,(c3_300,1070934944598209040)),(156,(c3_277,1070935498683593040)),(142,(c3_290,1070934944346550800)),(157,(c3_296,1070935498919522640)),(143,(c3_300,1070934936041828880)),(158,(c3_277,1070935498652135760))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_124 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,8),(1,2),(3,4),(3,5),(3,9),(4,5),(4,7),(4,9),(6,7),(7,8)]
  let t : Plan := sw 0 1 3 (fun | 6 => sw 2 3 0 (fun | 4 => fin3 0x01678 0x03547 0x12493 | 5 => fin3 0x01678 0x03947 0x12543 | 9 => fin3 0x01678 0x03547 0x12943 | _ => .finish []) | 7 => sw 4 6 0 (fun | 3 => fin3 0x01354 0x02178 0x36749 | 5 => fin3 0x01394 0x02178 0x34765 | 9 => fin3 0x01354 0x02178 0x34769 | _ => .finish []) | 8 => sw 2 3 0 (fun | 4 => fin3 0x01876 0x03547 0x12493 | 5 => fin3 0x01876 0x03947 0x12543 | 9 => fin3 0x01876 0x03547 0x12943 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_014,1070935606594713360)),(76,(c3_065,1070935705093681680)),(136,(c3_065,1070935962791719440)),(62,(c3_014,1070935602299746080)),(77,(c3_065,1070935705093681440)),(137,(c3_065,1070935962791719200)),(95,(c3_107,1070935773811126800)),(125,(c3_107,1070935910713209360)),(141,(c3_107,1070935962789753360)),(143,(c3_107,1070935962253013520))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_301 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,10),(1,2),(1,9),(1,10),(3,4),(5,6),(5,8),(5,9),(6,7),(7,8)]
  let t : Plan := sw 0 3 1 (fun | 2 => sw 2 7 3 (fun | 1 => fin3 0x03765 0x0431a 0x17859 | 6 => fin3 0x03785 0x0431a 0x12659 | 8 => fin3 0x03765 0x0431a 0x12859 | _ => .finish []) | 5 => sw 7 2 1 (fun | 0 => fin3 0x03567 0x0431a 0x17859 | 6 => fin3 0x02653 0x0431a 0x17859 | 8 => fin3 0x02853 0x0431a 0x17659 | _ => .finish []) | 10 => sw 10 7 3 (fun | 1 => fin3 0x02134 0x03765 0x17859 | 6 => fin3 0x02134 0x03785 0x1956a | 8 => fin3 0x02134 0x03765 0x1958a | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(105,(c3_274,1070932750138356240)),(91,(c3_082,1070931440641968465)),(106,(c3_294,1070932750138356240)),(121,(c3_082,1070933631075289425)),(92,(c3_277,1070931650643505440)),(107,(c3_296,1070932750138356000)),(122,(c3_277,1070933849129890080)),(93,(c3_288,1070931650643366960)),(108,(c3_298,1070932750138217520)),(123,(c3_288,1070933849129751600)),(138,(c3_145,1070934541157405955)),(94,(c3_288,1070931650643366720)),(109,(c3_298,1070932750138217280)),(124,(c3_288,1070933849129751360)),(139,(c3_145,1070934472437929220)),(156,(c3_277,1070935498934202720)),(142,(c3_124,1070934814072722480)),(157,(c3_296,1070935498917425520)),(158,(c3_277,1070935498397331840))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_303 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,8),(1,2),(3,4),(5,6),(5,8),(5,9),(6,7),(6,8),(6,9),(7,8)]
  let t : Plan := sw 0 1 3 (fun | 4 => sw 3 6 1 (fun | 4 => fin3 0x01465 0x02168 0x58769 | 5 => fin3 0x01435 0x02168 0x58769 | 7 => sw 9 4 6 (fun | 1 => fin3 0x01658 0x02195 0x34687 | 3 => fin3 0x01465 0x02168 0x37859 | 5 => fin3 0x01458 0x02165 0x34687 | _ => .finish []) | 8 => fin3 0x01438 0x02165 0x58769 | 9 => sw 7 4 6 (fun | 1 => fin3 0x01685 0x02178 0x34659 | 3 => fin3 0x01465 0x02168 0x37859 | 8 => fin3 0x01465 0x02168 0x34859 | _ => .finish []) | _ => .finish []) | 5 => fin3 0x01568 0x02134 0x58769 | 8 => fin3 0x01865 0x02134 0x58769 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_083,1070935763627215185)),(106,(c3_107,1070935840821630000)),(136,(c3_107,1070935969670464560)),(92,(c3_083,1070935763358779730)),(107,(c3_107,1070935840569971760)),(137,(c3_107,1070935969418806320)),(93,(c3_083,1070935764161857875)),(108,(c3_107,1070935841392054800)),(138,(c3_107,1070935970240889360)),(94,(c3_083,1070935763893422420)),(109,(c3_107,1070935841140396560)),(139,(c3_107,1070935969989231120))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_302 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,10),(1,2),(3,4),(5,6),(5,8),(5,9),(6,7),(6,9),(6,10),(7,8)]
  let t : Plan := sw 0 1 3 (fun | 4 => sw 3 10 0 (fun | 1 => fin3 0x01a65 0x02143 0x58769 | 4 => sw 1 10 0 (fun | 2 => fin3 0x02a65 0x0314a 0x58769 | 3 => fin3 0x0214a 0x03a65 0x58769 | 6 => fin3 0x0214a 0x03165 0x58769 | _ => .finish []) | 6 => fin3 0x01365 0x02143 0x58769 | _ => .finish []) | 5 => fin3 0x0156a 0x02134 0x58769 | 10 => fin3 0x01a65 0x02134 0x58769 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(105,(c3_275,1070932750138356240)),(91,(c3_082,1070931440641968465)),(106,(c3_122,1070932196544894000)),(121,(c3_292,1070933849129890320)),(136,(c3_300,1070934944598209040)),(92,(c3_082,1070931440625191250)),(107,(c3_122,1070932127842194480)),(122,(c3_292,1070933849129890080)),(137,(c3_300,1070934944598208800)),(93,(c3_082,1070931440673294675)),(108,(c3_122,1070932334017401360)),(123,(c3_292,1070933849129751600)),(138,(c3_300,1070934944598070320)),(94,(c3_082,1070931440656517460)),(109,(c3_122,1070932265314701840)),(124,(c3_292,1070933849129751360)),(139,(c3_300,1070934944598070080)),(158,(c3_303,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_304 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(3,4),(5,6),(5,8),(5,9),(6,7),(6,10),(7,8),(9,10)]
  let t : Plan := sw 1 5 2 (fun | 6 => sw 7 3 8 (fun | 0 => sw 6 9 0 (fun | 1 => fin3 0x01952 0x04385 0x076a9 | 5 => fin3 0x01652 0x04385 0x076a9 | 7 => fin3 0x016a9 0x02597 0x04385 | _ => .finish []) | 4 => fin3 0x01674 0x02583 0x059a6 | 6 => fin3 0x01634 0x02583 0x059a6 | _ => .finish []) | 8 => sw 3 10 0 (fun | 4 => fin3 0x01876 0x0256a 0x04a95 | 6 => fin3 0x01876 0x0259a 0x04365 | 9 => fin3 0x01876 0x0256a 0x04395 | _ => .finish []) | 9 => sw 3 7 0 (fun | 4 => fin3 0x019a6 0x02567 0x04785 | 6 => fin3 0x019a6 0x02587 0x04365 | 8 => fin3 0x019a6 0x02567 0x04385 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_277,1070932196423119200)),(121,(c3_277,1070933291892486480)),(136,(c3_277,1070934403466932560)),(151,(c3_277,1070935498934202720)),(107,(c3_277,1070932127703642720)),(122,(c3_277,1070933223173010000)),(137,(c3_277,1070934334747456080)),(152,(c3_277,1070935430214726240)),(108,(c3_277,1070932333861933920)),(123,(c3_277,1070933429331301200)),(138,(c3_277,1070934540905747280)),(153,(c3_277,1070935636373017440)),(109,(c3_277,1070932265142457440)),(124,(c3_277,1070933360611824720)),(139,(c3_277,1070934472186270800)),(154,(c3_277,1070935567653540960)),(142,(c3_303,1070934799391404560)),(158,(c3_303,1070935966833979920))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_305 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,10),(1,2),(3,4),(5,6),(5,7),(5,8),(6,7),(7,8),(7,9),(9,10)]
  let t : Plan := sw 0 1 3 (fun | 4 => sw 3 9 1 (fun | 4 => sw 2 5 1 (fun | 6 => fin3 0x0149a 0x02675 0x15879 | 7 => fin3 0x0149a 0x02765 0x15879 | 8 => fin3 0x0149a 0x02875 0x15679 | _ => .finish []) | 7 => sw 7 4 5 (fun | 1 => fin3 0x01765 0x0219a 0x34587 | 6 => fin3 0x01465 0x0219a 0x34587 | 8 => fin3 0x01485 0x0219a 0x34567 | _ => .finish []) | 10 => sw 5 2 7 (fun | 1 => fin3 0x0143a 0x02765 0x15879 | 6 => fin3 0x0143a 0x02785 0x12679 | 8 => fin3 0x0143a 0x02765 0x12879 | _ => .finish []) | _ => .finish []) | 5 => sw 7 10 5 (fun | 0 => fin3 0x01567 0x02134 0x5879a | 6 => fin3 0x0156a 0x02134 0x5879a | 8 => fin3 0x0158a 0x02134 0x5679a | _ => .finish []) | 10 => sw 7 10 5 (fun | 1 => fin3 0x01765 0x02134 0x5879a | 6 => fin3 0x01a65 0x02134 0x5879a | 8 => fin3 0x01a85 0x02134 0x5679a | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_289,1070931650643505680)),(106,(c3_100,1070932196675638320)),(121,(c3_289,1070933849129890320)),(136,(c3_124,1070934814072722480)),(92,(c3_289,1070931650643505440)),(107,(c3_100,1070932127956227120)),(122,(c3_289,1070933849129890080)),(137,(c3_124,1070934814324380720)),(93,(c3_289,1070931650643366960)),(108,(c3_100,1070932334114722320)),(123,(c3_289,1070933849129751600)),(138,(c3_124,1070934814643147280)),(94,(c3_289,1070931650643366720)),(109,(c3_100,1070932265395311120)),(124,(c3_289,1070933849129751360)),(139,(c3_124,1070934814894805520)),(156,(c3_303,1070935898634596880)),(158,(c3_303,1070935769785578000))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_306 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,10),(1,2),(3,4),(5,6),(5,8),(5,9),(6,7),(7,8),(7,9),(7,10)]
  let t : Plan := sw 0 1 3 (fun | 4 => sw 3 6 1 (fun | 4 => sw 0 8 1 (fun | 2 => fin3 0x0597a 0x12856 0x14678 | 7 => fin3 0x02167 0x0597a 0x14658 | 10 => fin3 0x02165 0x14678 0x58a79 | _ => .finish []) | 5 => sw 5 2 8 (fun | 1 => fin3 0x01435 0x0287a 0x15976 | 3 => fin3 0x01432 0x0597a 0x12876 | 9 => fin3 0x01435 0x0287a 0x12976 | _ => .finish []) | 7 => sw 5 1 2 (fun | 4 => fin3 0x01652 0x0587a 0x34597 | 8 => fin3 0x01652 0x0597a 0x14378 | 9 => fin3 0x01652 0x0587a 0x14379 | _ => .finish []) | _ => .finish []) | 5 => sw 7 10 0 (fun | 6 => fin3 0x01587 0x02134 0x56a79 | 8 => fin3 0x01567 0x02134 0x58a79 | 9 => fin3 0x01567 0x02134 0x587a9 | _ => .finish []) | 10 => sw 7 10 1 (fun | 6 => fin3 0x01785 0x02134 0x56a79 | 8 => fin3 0x01765 0x02134 0x58a79 | 9 => fin3 0x01765 0x02134 0x587a9 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_290,1070931650643505680)),(106,(c3_294,1070932750138356240)),(121,(c3_290,1070933849129890320)),(136,(c3_290,1070934944346550800)),(92,(c3_290,1070931650643505440)),(107,(c3_294,1070932750138356000)),(122,(c3_290,1070933849129890080)),(137,(c3_290,1070934944346550560)),(93,(c3_290,1070931650643366960)),(108,(c3_294,1070932750138217520)),(123,(c3_290,1070933849129751600)),(138,(c3_290,1070934944346412080)),(94,(c3_290,1070931650643366720)),(109,(c3_294,1070932750138217280)),(124,(c3_290,1070933849129751360)),(139,(c3_290,1070934944346411840))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_307 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(3,4),(5,6),(5,8),(5,9),(6,7),(7,8),(7,10),(9,10)]
  let t : Plan := sw 0 1 3 (fun | 4 => sw 3 6 1 (fun | 4 => fin3 0x01465 0x02167 0x587a9 | 5 => fin3 0x01435 0x02167 0x587a9 | 7 => fin3 0x01437 0x02165 0x587a9 | _ => .finish []) | 5 => fin3 0x01567 0x02134 0x587a9 | 7 => fin3 0x01765 0x02134 0x587a9 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_291,1070931650643505680)),(121,(c3_291,1070933849129890320)),(136,(c3_296,1070934403702862160)),(151,(c3_296,1070935498917425520)),(92,(c3_291,1070931650643505440)),(122,(c3_291,1070933849129890080)),(137,(c3_296,1070934334983385680)),(152,(c3_296,1070935430197949040)),(93,(c3_291,1070931650643366960)),(123,(c3_291,1070933849129751600)),(138,(c3_296,1070934541141676880)),(153,(c3_296,1070935636356240240)),(94,(c3_291,1070931650643366720)),(124,(c3_291,1070933849129751360)),(139,(c3_296,1070934472422200400)),(154,(c3_296,1070935567636763760))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_270 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,11),(1,2),(3,4),(5,6),(5,8),(5,9),(6,7),(7,8),(9,10),(10,11)]
  let t : Plan := sw 1 5 2 (fun | 6 => sw 3 7 0 (fun | 4 => fin3 0x01674 0x02587 0x059ab | 6 => fin3 0x01634 0x02587 0x059ab | 8 => sw 8 6 3 (fun | 1 => fin3 0x01852 0x04367 0x059ab | 5 => fin3 0x01634 0x02567 0x059ab | 7 => fin3 0x01634 0x02587 0x059ab | _ => .finish []) | _ => .finish []) | 8 => sw 3 7 0 (fun | 4 => fin3 0x01874 0x02567 0x059ab | 6 => sw 6 8 3 (fun | 1 => fin3 0x01652 0x04387 0x059ab | 5 => fin3 0x01834 0x02587 0x059ab | 7 => fin3 0x01834 0x02567 0x059ab | _ => .finish []) | 8 => fin3 0x01834 0x02567 0x059ab | _ => .finish []) | 9 => sw 3 7 0 (fun | 4 => fin3 0x019ab 0x02567 0x04785 | 6 => fin3 0x019ab 0x02587 0x04365 | 8 => fin3 0x019ab 0x02567 0x04385 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(105,(c3_271,1070866779440689680)),(91,(c3_276,1070849187271422480)),(106,(c3_293,1070866779440689680)),(121,(c3_276,1070884371106640400)),(136,(c3_299,1070901959249375760)),(151,(c3_301,1070919482715943440)),(92,(c3_276,1070849187271422240)),(107,(c3_293,1070866779440689440)),(122,(c3_276,1070884371106640160)),(137,(c3_299,1070901959249375520)),(152,(c3_301,1070919482715943200)),(93,(c3_276,1070849187271283760)),(108,(c3_293,1070866779440550960)),(123,(c3_276,1070884371106501680)),(138,(c3_299,1070901959249237040)),(153,(c3_301,1070919482715804720)),(94,(c3_276,1070849187271283520)),(109,(c3_293,1070866779440550720)),(124,(c3_276,1070884371106501440)),(139,(c3_299,1070901959249236800)),(154,(c3_301,1070919482715804480)),(156,(c3_302,1070919482715943440)),(171,(c3_304,1070935975390360080)),(142,(c3_305,1070901959249375760)),(157,(c3_306,1070919482715943440)),(172,(c3_307,1070935975390360080)),(158,(c3_302,1070919474159563280)),(173,(c3_304,1070935966833979920))]
  ⟨E,close E t (by decide +kernel) 12 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_015 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(1,7),(1,8),(3,4),(3,5),(3,6),(3,7)]
  let t : Plan := fin3 0x01435 0x02136 0x03718
  let rows : List (ℕ × (Cert 3 × ℕ)) := []
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_092 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,9),(1,2),(1,8),(1,9),(3,4),(3,5),(3,6),(3,7),(3,8),(4,5)]
  let t : Plan := sw 2 4 0 (fun | 1 => fin3 0x01436 0x03819 0x04537 | 3 => fin3 0x01236 0x03819 0x04537 | 5 => sw 0 9 3 (fun | 4 => fin3 0x01836 0x07349 0x12539 | 6 => fin3 0x01834 0x07369 0x12539 | 7 => fin3 0x01834 0x06379 0x12539 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_015,1070935636374270480)),(76,(c3_015,1070935705093681680)),(62,(c3_044,1070935636374270240)),(77,(c3_044,1070935705093681440)),(139,(c3_044,1070935949906882880)),(140,(c3_044,1070935949906817360))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_029 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(2,5),(2,6),(3,4),(3,5),(5,6),(6,7)]
  let t : Plan := fin3 0x01356 0x02143 0x05267
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(94,(c3_008,1070935975136665920)),(109,(c3_027,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 8 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_028 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(2,5),(2,6),(3,4),(3,5),(5,7),(7,8)]
  let t : Plan := fin3 0x01435 0x02578 0x03126
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_009,1070935970857366800)),(94,(c3_021,1070935967085638160)),(109,(c3_024,1070935971363828240)),(124,(c3_026,1070935975390360080)),(111,(c3_029,1070935971363828240))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_023 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(2,5),(2,6),(3,4),(3,7),(4,7),(4,8)]
  let t : Plan := sw 0 4 2 (fun | 5 => fin3 0x01426 0x03748 0x12543 | 6 => fin3 0x01425 0x03748 0x12643 | 7 => fin3 0x01425 0x03126 0x07348 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(107,(c3_006,1070935971363828000)),(79,(c3_009,1070935962267627840)),(94,(c3_009,1070935966294159680)),(110,(c3_024,1070935971363828240)),(111,(c3_024,1070935971348099600))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_048 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(2,6),(2,8),(3,4),(3,8),(5,6),(6,7)]
  let t : Plan := sw 0 1 4 (fun | 5 => fin3 0x01267 0x02834 0x03156 | 6 => fin3 0x01265 0x02834 0x03167 | 7 => fin3 0x01265 0x02834 0x03176 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(79,(c3_026,1070935962787452480)),(94,(c3_007,1070935967085564480)),(109,(c3_026,1070935971343832640)),(125,(c3_029,1070935975390360080)),(127,(c3_029,1070935974855586320))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_077 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,8),(1,2),(1,6),(1,7),(2,3),(2,6),(3,4),(3,5),(4,5),(6,8)]
  let t : Plan := sw 2 4 0 (fun | 1 => fin3 0x01453 0x04326 0x07168 | 5 => fin3 0x01234 0x03526 0x07168 | 6 => fin3 0x01234 0x03546 0x07168 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_009,1070935958496817680)),(76,(c3_009,1070935962791719440)),(94,(c3_009,1070935966829851200)),(109,(c3_029,1070935971359703600)),(124,(c3_029,1070935975307592240)),(95,(c3_009,1070935966829785680)),(110,(c3_029,1070935971359642160)),(125,(c3_029,1070935975307530800))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_076 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,9),(1,2),(1,6),(1,7),(2,3),(2,8),(3,4),(3,5),(4,5),(8,9)]
  let t : Plan := sw 3 6 1 (fun | 2 => sw 1 4 0 (fun | 2 => fin3 0x02453 0x04317 0x06289 | 5 => fin3 0x02134 0x03517 0x06289 | 7 => fin3 0x02134 0x03547 0x06289 | _ => .finish []) | 4 => fin3 0x01289 0x02317 0x03546 | 5 => fin3 0x01289 0x02317 0x03456 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_005,1070935636374270480)),(76,(c3_005,1070935705093681680)),(94,(c3_028,1070935773809029440)),(109,(c3_028,1070935842511728960)),(124,(c3_023,1070935910446805280)),(139,(c3_048,1070935975307592240)),(95,(c3_028,1070935773808963920)),(110,(c3_028,1070935842511663440)),(125,(c3_023,1070935910178435360)),(140,(c3_048,1070935975307530800)),(126,(c3_077,1070935910965850640)),(127,(c3_077,1070935910714192400))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_085 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,6),(0,7),(1,2),(1,3),(1,8),(3,4),(3,5),(4,5),(4,6),(6,7),(6,8)]
  let t : Plan := fin3 0x01354 0x02186 0x03467
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(77,(c3_022,1070935962539988000)),(110,(c3_022,1070935969782653760)),(125,(c3_061,1070935975389377040))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_090 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,8),(1,2),(1,3),(1,9),(3,4),(3,5),(4,5),(6,7),(7,8),(7,9)]
  let t : Plan := sw 4 6 0 (fun | 3 => fin3 0x01354 0x02197 0x03678 | 5 => fin3 0x01978 0x02134 0x03567 | 7 => fin3 0x01354 0x02197 0x03478 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(62,(c3_042,1070935636374270240)),(77,(c3_042,1070935705093681440)),(94,(c3_085,1070935773812109840)),(109,(c3_044,1070935812753146160)),(124,(c3_085,1070935910714192400)),(139,(c3_065,1070935962791719440)),(95,(c3_085,1070935773811126800)),(110,(c3_044,1070935812753084720)),(125,(c3_085,1070935910713209360)),(140,(c3_065,1070935958496817680))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_050 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(3,4),(3,5),(3,6),(3,7),(5,7),(5,8)]
  let t : Plan := fin3 0x01358 0x02143 0x05736
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(107,(c3_009,1070935971363820080)),(124,(c3_009,1070935974044193840))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_049 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,9),(1,2),(1,3),(1,4),(3,4),(3,5),(3,6),(3,7),(7,8),(8,9)]
  let t : Plan := fin3 0x01435 0x02136 0x03789
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_015,1070935910965850640)),(107,(c3_005,1070935842514801200)),(122,(c3_044,1070935910965850640)),(124,(c3_044,1070935902912644115)),(139,(c3_005,1070935971363689475)),(125,(c3_050,1070935910965850640)),(126,(c3_050,1070935910950122000))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_055 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(3,4),(3,7),(4,5),(5,6),(5,8),(7,8)]
  let t : Plan := fin3 0x01456 0x02134 0x03785
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_009,1070935975055012880)),(107,(c3_022,1070935970860442640)),(122,(c3_026,1070935975387141440)),(111,(c3_029,1070935969667507280))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_068 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(3,4),(3,5),(5,6),(5,8),(6,7),(6,8)]
  let t : Plan := fin3 0x01356 0x02143 0x05867
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_009,1070935975324300560)),(122,(c3_029,1070935975390360080)),(94,(c3_009,1070935965471101760)),(109,(c3_029,1070935969668555600)),(124,(c3_061,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_310 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,9),(1,2),(1,3),(1,4),(3,4),(3,5),(5,6),(5,7),(7,8),(8,9)]
  let t : Plan := fin3 0x01356 0x02143 0x05789
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_052,1070935811429578320)),(121,(c3_044,1070935898128127280)),(107,(c3_028,1070935842511656240)),(122,(c3_085,1070935902089582880)),(123,(c3_050,1070935898131280400)),(94,(c3_020,1070935773808972080)),(109,(c3_284,1070935842479297040)),(124,(c3_287,1070935910175086160)),(139,(c3_055,1070935971363766800)),(126,(c3_068,1070935902912786960))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_312 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,4),(3,4),(3,5),(3,6),(5,6),(5,7),(6,8)]
  let t : Plan := fin3 0x01435 0x02136 0x07568
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(109,(c3_061,1070935971363766800)),(124,(c3_061,1070935975374570000))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_311 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,6),(0,7),(0,9),(1,2),(1,3),(1,4),(3,4),(3,5),(3,8),(5,6),(5,7),(8,9)]
  let t : Plan := sw 4 5 0 (fun | 1 => fin3 0x01356 0x02157 0x04389 | 6 => fin3 0x01357 0x02146 0x04389 | 7 => fin3 0x01356 0x02147 0x04389 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(122,(c3_065,1070935889475213600)),(94,(c3_284,1070935773744157200)),(109,(c3_284,1070935842463568400)),(139,(c3_065,1070935975374570000)),(126,(c3_312,1070935910965850640)),(127,(c3_312,1070935910714192400))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_313 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,6),(0,7),(0,9),(1,2),(1,3),(1,4),(3,4),(3,8),(3,9),(5,6),(5,7),(5,8)]
  let t : Plan := sw 3 6 4 (fun | 0 => fin3 0x01465 0x02139 0x03857 | 1 => fin3 0x01657 0x02146 0x05839 | 5 => fin3 0x01357 0x02146 0x05839 | 8 => fin3 0x01465 0x02139 0x06857 | 9 => fin3 0x01385 0x02146 0x07569 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(122,(c3_023,1070935910178297120)),(93,(c3_050,1070935765255729680)),(108,(c3_050,1070935829680239120)),(79,(c3_044,1070935701067006740)),(94,(c3_287,1070935772485523280)),(109,(c3_287,1070935841204999760))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_072 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(3,4),(3,8),(5,6),(6,7),(6,9),(8,9)]
  let t : Plan := sw 6 8 0 (fun | 3 => fin3 0x01365 0x02143 0x07698 | 5 => fin3 0x01385 0x02143 0x07698 | 7 => fin3 0x01387 0x02143 0x05698 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(136,(c3_014,1070935949905770000)),(122,(c3_042,1070935910965850640)),(137,(c3_048,1070935975390360080)),(79,(c3_055,1070935705093681680)),(94,(c3_005,1070935773811970820)),(109,(c3_055,1070935842499080720)),(139,(c3_065,1070935975390360080)),(125,(c3_068,1070935910965850640)),(127,(c3_068,1070935910431076880))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_314 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,6),(0,7),(0,9),(1,2),(1,3),(1,4),(3,4),(5,6),(5,7),(5,8),(6,8),(6,9)]
  let t : Plan := sw 3 8 1 (fun | 4 => fin3 0x01485 0x02186 0x07569 | 5 => fin3 0x01435 0x02186 0x07569 | 6 => fin3 0x01436 0x02185 0x07569 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_083,1070935909622552400)),(122,(c3_077,1070935910964728400)),(78,(c3_050,1070935705093681680)),(93,(c3_050,1070935765255729680)),(108,(c3_068,1070935838488277520)),(123,(c3_312,1070935910965850640)),(138,(c3_068,1070935975374631440)),(79,(c3_050,1070935705093620240)),(94,(c3_050,1070935765255668240)),(109,(c3_068,1070935838488216080)),(124,(c3_312,1070935910965789200)),(139,(c3_068,1070935975374570000))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_309 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,6),(0,7),(0,10),(1,2),(1,3),(1,4),(3,4),(5,6),(5,7),(5,8),(8,9),(9,10)]
  let t : Plan := sw 3 6 0 (fun | 1 => fin3 0x01657 0x02143 0x0589a | 4 => sw 1 6 0 (fun | 2 => fin3 0x02657 0x03146 0x0589a | 3 => fin3 0x02146 0x03657 0x0589a | 5 => fin3 0x02146 0x03157 0x0589a | _ => .finish []) | 5 => fin3 0x01357 0x02143 0x0589a | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_100,1070933291640575025)),(136,(c3_092,1070934739176855120)),(122,(c3_076,1070933849380426320)),(137,(c3_090,1070934802326297120)),(78,(c3_049,1070930551132926480)),(93,(c3_310,1070931650643505680)),(108,(c3_310,1070932750138356240)),(123,(c3_311,1070933849381548560)),(138,(c3_313,1070934944598209040)),(153,(c3_072,1070935910950122000)),(79,(c3_049,1070930551132865040)),(94,(c3_310,1070931650643444240)),(109,(c3_310,1070932750138294800)),(124,(c3_311,1070933849381487120)),(139,(c3_313,1070934944598147600)),(154,(c3_072,1070935910950060560)),(141,(c3_314,1070934944598209040)),(142,(c3_314,1070934944346550800))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_030 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(2,5),(2,6),(3,4),(3,7),(5,7),(5,8)]
  let t : Plan := fin3 0x01375 0x02143 0x06258
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(79,(c3_009,1070935962267627840)),(94,(c3_022,1070935967085638160)),(124,(c3_026,1070935975390298640)),(111,(c3_029,1070935971348099600))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_088 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,8),(0,9),(1,2),(1,3),(1,6),(3,4),(3,5),(4,5),(6,7),(6,9),(7,8)]
  let t : Plan := sw 1 4 0 (fun | 2 => fin3 0x02453 0x04316 0x08769 | 5 => fin3 0x02134 0x03516 0x08769 | 6 => fin3 0x02134 0x03546 0x08769 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(62,(c3_040,1070935636374270240)),(77,(c3_040,1070935705093681440)),(107,(c3_077,1070935842514809120)),(108,(c3_083,1070935842514809360)),(94,(c3_052,1070935773025677840)),(109,(c3_087,1070935842514809360)),(124,(c3_030,1070935910899859760)),(139,(c3_028,1070935975324369200)),(95,(c3_052,1070935772757307920)),(110,(c3_087,1070935842513826320)),(125,(c3_030,1070935910899798320)),(140,(c3_028,1070935975324307760))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_195 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,6),(1,7),(1,8),(1,9),(2,6),(2,7),(3,4),(3,5),(3,8),(4,5)]
  let t : Plan := sw 4 6 1 (fun | 2 => fin3 0x01243 0x02719 0x14538 | 3 => fin3 0x01263 0x02719 0x14538 | 5 => sw 2 1 9 (fun | 4 => fin3 0x01729 0x02183 0x24356 | 6 => fin3 0x01729 0x02143 0x16538 | 8 => fin3 0x01729 0x02143 0x26538 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_135,1070935636374270480)),(76,(c3_135,1070935705093681680)),(62,(c3_044,1070935619194655490)),(77,(c3_044,1070935683619164930)),(93,(c3_083,1070935765138290945)),(108,(c3_083,1070935829562800385)),(94,(c3_087,1070935773694609185)),(109,(c3_087,1070935842414085665)),(139,(c3_023,1070935974871253505)),(95,(c3_087,1070935773693564705)),(110,(c3_087,1070935842413041185)),(140,(c3_023,1070935974602822145))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_078 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,9),(1,2),(1,6),(1,7),(2,8),(2,9),(3,4),(3,5),(3,8),(4,5)]
  let t : Plan := sw 3 6 1 (fun | 4 => fin3 0x01382 0x03546 0x07129 | 5 => fin3 0x01382 0x03456 0x07129 | 8 => sw 1 4 0 (fun | 2 => fin3 0x02453 0x04317 0x06829 | 5 => fin3 0x02134 0x03517 0x06829 | 7 => fin3 0x02134 0x03547 0x06829 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_010,1070935636374270480)),(76,(c3_010,1070935705093681680)),(62,(c3_014,1070935636374270240)),(77,(c3_014,1070935705093681440)),(94,(c3_030,1070935773809029440)),(109,(c3_030,1070935842511728960)),(139,(c3_048,1070935975307588160)),(95,(c3_030,1070935773808963920)),(110,(c3_030,1070935842511663440)),(140,(c3_048,1070935975307522640)),(126,(c3_077,1070935910898742800)),(127,(c3_077,1070935910630307600))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_316 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,7),(0,8),(0,9),(1,2),(1,6),(1,7),(3,4),(3,5),(4,5),(6,7),(6,8),(7,9)]
  let t : Plan := sw 2 3 0 (fun | 1 => sw 1 4 0 (fun | 5 => fin3 0x03516 0x04317 0x08679 | 6 => fin3 0x03546 0x04317 0x08679 | 7 => fin3 0x03547 0x04316 0x08679 | _ => .finish []) | 4 => sw 1 4 0 (fun | 5 => fin3 0x03516 0x04217 0x08679 | 6 => fin3 0x03546 0x04217 0x08679 | 7 => fin3 0x03547 0x04216 0x08679 | _ => .finish []) | 5 => sw 1 5 0 (fun | 4 => fin3 0x03416 0x05217 0x08679 | 6 => fin3 0x03456 0x05217 0x08679 | 7 => fin3 0x03457 0x05216 0x08679 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_273,1070935567654797840)),(60,(c3_273,1070935636374270480)),(75,(c3_273,1070935705093681680)),(46,(c3_083,1070935566043060320)),(61,(c3_083,1070935634762471520)),(76,(c3_083,1070935703480899680)),(47,(c3_077,1070935567653675360)),(62,(c3_077,1070935636373086560)),(77,(c3_077,1070935705091514720)),(93,(c3_083,1070935773812109840)),(108,(c3_083,1070935838488277520)),(123,(c3_077,1070935909640451600)),(138,(c3_077,1070935974048184080)),(94,(c3_083,1070935773812048400)),(109,(c3_083,1070935838488216080)),(124,(c3_077,1070935909640390160)),(139,(c3_077,1070935974048122640)),(95,(c3_083,1070935773811003920)),(110,(c3_083,1070935838487171600)),(125,(c3_077,1070935909639345680)),(140,(c3_077,1070935974047078160))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_315 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,7),(0,8),(0,10),(1,2),(1,6),(1,9),(3,4),(3,5),(4,5),(6,7),(6,8),(9,10)]
  let t : Plan := sw 3 7 0 (fun | 4 => sw 6 4 0 (fun | 1 => fin3 0x01453 0x0219a 0x04768 | 5 => fin3 0x01653 0x0219a 0x04768 | 8 => fin3 0x01674 0x0219a 0x03548 | _ => .finish []) | 5 => sw 6 5 0 (fun | 1 => fin3 0x01543 0x0219a 0x05768 | 4 => fin3 0x01643 0x0219a 0x05768 | 8 => fin3 0x01675 0x0219a 0x03458 | _ => .finish []) | 6 => sw 6 4 0 (fun | 1 => fin3 0x01453 0x0219a 0x04368 | 5 => fin3 0x01634 0x0219a 0x03568 | 8 => fin3 0x01634 0x0219a 0x03548 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_272,1070928352109740560)),(60,(c3_272,1070929451621364240)),(75,(c3_272,1070930551132926480)),(46,(c3_100,1070927798378456385)),(61,(c3_100,1070928897890084145)),(76,(c3_100,1070929997401711665)),(47,(c3_076,1070928352108618080)),(62,(c3_076,1070929451620180320)),(77,(c3_076,1070930551130759520)),(93,(c3_082,1070931650643505680)),(108,(c3_088,1070932204862060640)),(123,(c3_088,1070933304373688160)),(138,(c3_195,1070934403717543425)),(153,(c3_078,1070935498934202720)),(94,(c3_082,1070931650643444240)),(109,(c3_088,1070932204861999200)),(124,(c3_088,1070933304373626720)),(139,(c3_195,1070934403717481985)),(154,(c3_078,1070935498934141280)),(95,(c3_082,1070931650642399760)),(110,(c3_088,1070932204860954720)),(125,(c3_088,1070933304372582240)),(140,(c3_195,1070934403716437505)),(155,(c3_078,1070935498933096800)),(142,(c3_316,1070934944598209040)),(143,(c3_316,1070934940571677200))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_198 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,6),(1,7),(1,8),(1,9),(3,4),(3,5),(3,7),(4,5),(6,7),(7,8)]
  let t : Plan := sw 0 4 1 (fun | 2 => sw 5 7 1 (fun | 4 => fin3 0x03419 0x12476 0x15378 | 6 => fin3 0x03419 0x12456 0x15378 | 8 => fin3 0x03419 0x12458 0x15376 | _ => .finish []) | 5 => sw 7 5 1 (fun | 0 => fin3 0x02143 0x07619 0x15378 | 6 => fin3 0x02143 0x05619 0x15378 | 8 => fin3 0x02143 0x05819 0x15376 | _ => .finish []) | 9 => sw 5 7 1 (fun | 4 => fin3 0x02143 0x15376 0x18749 | 6 => fin3 0x02143 0x15378 0x16549 | 8 => fin3 0x02143 0x15376 0x18549 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_135,1070935619223842835)),(76,(c3_135,1070935683648352275)),(62,(c3_065,1070935619194267905)),(77,(c3_065,1070935683618777345)),(94,(c3_065,1070935756780030065)),(124,(c3_065,1070935894218983025)),(139,(c3_065,1070935962791657985)),(95,(c3_065,1070935752485066865)),(125,(c3_065,1070935889924019825)),(140,(c3_065,1070935958496694785))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_317 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,7),(0,8),(0,10),(1,2),(1,9),(1,10),(3,4),(3,5),(4,5),(6,7),(6,8),(6,9)]
  let t : Plan := sw 2 3 0 (fun | 1 => sw 4 7 0 (fun | 3 => fin3 0x01354 0x03768 0x0691a | 5 => fin3 0x01968 0x03576 0x0431a | 6 => fin3 0x01354 0x03468 0x0691a | _ => .finish []) | 4 => sw 7 4 0 (fun | 2 => sw 9 5 1 (fun | 3 => fin3 0x01276 0x03968 0x0451a | 4 => fin3 0x01276 0x0351a 0x04968 | 6 => fin3 0x01276 0x0351a 0x04568 | _ => .finish []) | 5 => fin3 0x01968 0x03576 0x0421a | 6 => fin3 0x01968 0x03546 0x0421a | _ => .finish []) | 5 => sw 7 5 0 (fun | 2 => sw 9 4 1 (fun | 3 => fin3 0x01276 0x03968 0x0541a | 5 => fin3 0x01276 0x0341a 0x05968 | 6 => fin3 0x01276 0x0341a 0x05468 | _ => .finish []) | 4 => fin3 0x01968 0x03476 0x0521a | 6 => fin3 0x01968 0x03456 0x0521a | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_274,1070928352109740560)),(60,(c3_274,1070929451621364240)),(75,(c3_274,1070930551132926480)),(46,(c3_092,1070928215122646880)),(61,(c3_092,1070929314634209120)),(76,(c3_092,1070930414144788320)),(47,(c3_090,1070928278557305360)),(62,(c3_090,1070929378068867600)),(77,(c3_090,1070930477579446800)),(93,(c3_092,1070931650643505680)),(108,(c3_090,1070932683767691360)),(123,(c3_090,1070933783279318880)),(138,(c3_198,1070934944346550785)),(153,(c3_090,1070935975138701840)),(94,(c3_092,1070931650643444240)),(109,(c3_090,1070932683767629920)),(124,(c3_090,1070933783279257440)),(139,(c3_198,1070934944346489345)),(154,(c3_090,1070935975138640400)),(95,(c3_092,1070931650642399760)),(110,(c3_090,1070932683766585440)),(125,(c3_090,1070933783278212960)),(140,(c3_198,1070934944345444865)),(155,(c3_090,1070935975137595920))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_098 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,9),(1,2),(3,4),(3,5),(3,6),(3,7),(3,8),(4,5),(6,8),(6,9)]
  let t : Plan := sw 1 4 0 (fun | 2 => fin3 0x02436 0x03869 0x04537 | 3 => fin3 0x02136 0x03869 0x04537 | 5 => fin3 0x02153 0x04369 0x06837 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_050,1070935636374270480)),(76,(c3_050,1070935705093681680)),(121,(c3_083,1070935910965850640)),(62,(c3_050,1070935636374270240)),(77,(c3_050,1070935705093681440)),(122,(c3_083,1070935910965850400)),(139,(c3_083,1070935975387006275)),(140,(c3_083,1070935975387006035))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_097 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,10),(1,2),(3,4),(3,5),(3,6),(3,7),(3,8),(4,5),(8,9),(9,10)]
  let t : Plan := sw 1 8 0 (fun | 2 => sw 3 4 0 (fun | 6 => fin3 0x0289a 0x04537 0x06438 | 7 => fin3 0x0289a 0x04536 0x07438 | 8 => fin3 0x0289a 0x04536 0x07348 | _ => .finish []) | 3 => sw 4 9 3 (fun | 5 => fin3 0x02136 0x03598 0x0739a | 8 => fin3 0x02136 0x03548 0x0739a | 10 => fin3 0x02136 0x0354a 0x07398 | _ => .finish []) | 9 => sw 3 4 0 (fun | 6 => fin3 0x0219a 0x04537 0x06438 | 7 => fin3 0x0219a 0x04536 0x07438 | 8 => fin3 0x0219a 0x04536 0x07348 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_049,1070929451621364240)),(76,(c3_049,1070930551132926480)),(121,(c3_082,1070933849381548560)),(136,(c3_092,1070934944598209040)),(62,(c3_049,1070929451621364000)),(77,(c3_049,1070930551132926240)),(122,(c3_082,1070933849381548320)),(137,(c3_092,1070934944598208800)),(139,(c3_092,1070934815745836355)),(154,(c3_082,1070935910962496835)),(140,(c3_092,1070934815745836115)),(155,(c3_082,1070935910962496595)),(141,(c3_098,1070934944598209040)),(142,(c3_098,1070934944346550800))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_115 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,6),(0,7),(1,2),(3,4),(3,5),(3,7),(4,5),(4,6),(6,7),(6,8),(7,8)]
  let t : Plan := sw 1 3 2 (fun | 4 => fin3 0x01453 0x02376 0x04687 | 5 => fin3 0x01543 0x02376 0x04687 | 7 => fin3 0x01786 0x02354 0x03467 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_029,1070935961077576800)),(121,(c3_029,1070935973965416240)),(77,(c3_029,1070935960825918560)),(122,(c3_029,1070935973713758000)),(125,(c3_108,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_114 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,6),(0,7),(1,2),(3,4),(3,5),(3,8),(4,5),(4,6),(6,7),(6,9),(8,9)]
  let t : Plan := sw 1 8 0 (fun | 2 => fin3 0x02834 0x03546 0x07698 | 3 => fin3 0x02134 0x03546 0x07698 | 9 => fin3 0x02196 0x03467 0x04538 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_055,1070935705093681680)),(121,(c3_085,1070935910965850640)),(136,(c3_030,1070935949901641280)),(77,(c3_055,1070935705093681440)),(122,(c3_085,1070935910965850400)),(137,(c3_030,1070935945607722560)),(110,(c3_104,1070935842514809360)),(140,(c3_107,1070935975390360080)),(127,(c3_115,1070935910965850640))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_127 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,8),(1,2),(3,4),(3,5),(3,6),(4,5),(6,7),(6,9),(7,8),(7,9)]
  let t : Plan := sw 1 3 2 (fun | 4 => fin3 0x01453 0x02367 0x06978 | 5 => fin3 0x01543 0x02367 0x06978 | 6 => sw 4 9 3 (fun | 5 => fin3 0x01678 0x02396 0x03597 | 6 => fin3 0x01678 0x02397 0x03546 | 7 => fin3 0x01678 0x02396 0x03547 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_068,1070935636374270480)),(76,(c3_068,1070935705093681680)),(136,(c3_077,1070935974064961040)),(62,(c3_068,1070935636374270240)),(77,(c3_068,1070935705093681440)),(137,(c3_077,1070935973796525600)),(109,(c3_083,1070935842511455540)),(124,(c3_115,1070935910714192400)),(139,(c3_107,1070935962789753360)),(110,(c3_083,1070935842511455285)),(125,(c3_115,1070935910713209360)),(140,(c3_107,1070935958495834640))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_318 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,10),(1,2),(3,4),(3,5),(3,6),(4,5),(6,7),(6,8),(8,9),(9,10)]
  let t : Plan := sw 1 4 0 (fun | 2 => fin3 0x02453 0x04367 0x0689a | 3 => sw 0 7 10 (fun | 2 => fin3 0x03127 0x04536 0x67a98 | 3 => fin3 0x02136 0x04537 0x67a98 | 4 => fin3 0x02136 0x03547 0x67a98 | _ => .finish []) | 5 => fin3 0x02153 0x04367 0x0689a | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_310,1070929451621364240)),(76,(c3_310,1070930551132926480)),(121,(c3_088,1070933304373688160)),(136,(c3_090,1070934814071469920)),(62,(c3_310,1070929451621364000)),(77,(c3_310,1070930551132926240)),(122,(c3_088,1070933235670988640)),(137,(c3_090,1070934814323128160)),(138,(c3_098,1070934739245085200)),(109,(c3_101,1070932750120477200)),(124,(c3_289,1070933848808888160)),(139,(c3_292,1070934930939320160)),(154,(c3_114,1070935910965789200)),(110,(c3_101,1070932750104748560)),(125,(c3_289,1070933848557229920)),(140,(c3_292,1070934926912788320)),(155,(c3_114,1070935910964744720)),(142,(c3_127,1070934815749190160))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_320 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,7),(0,8),(0,9),(1,2),(3,4),(3,5),(3,6),(3,7),(4,5),(6,7),(6,8),(7,9)]
  let t : Plan := sw 1 4 0 (fun | 2 => fin3 0x02436 0x04537 0x08679 | 3 => fin3 0x02136 0x04537 0x08679 | 5 => sw 3 5 6 (fun | 1 => fin3 0x02134 0x06537 0x08679 | 4 => fin3 0x02154 0x06537 0x08679 | 7 => fin3 0x02156 0x04357 0x08679 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(60,(c3_273,1070935636374066480)),(75,(c3_273,1070935705093542960)),(46,(c3_083,1070935566043060320)),(61,(c3_312,1070935636374270480)),(76,(c3_312,1070935705093681680)),(47,(c3_083,1070935565774628960)),(62,(c3_312,1070935636374270240)),(77,(c3_312,1070935705093681440)),(124,(c3_107,1070935894337667600)),(139,(c3_107,1070935962771997200)),(125,(c3_107,1070935890042704400)),(140,(c3_107,1070935958477034000))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_319 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,7),(0,8),(0,10),(1,2),(3,4),(3,5),(3,6),(3,9),(4,5),(6,7),(6,8),(9,10)]
  let t : Plan := sw 1 4 0 (fun | 2 => sw 5 6 0 (fun | 4 => fin3 0x02467 0x04368 0x0539a | 7 => fin3 0x02457 0x04368 0x0539a | 8 => fin3 0x02458 0x04367 0x0539a | _ => .finish []) | 3 => sw 6 3 1 (fun | 0 => sw 5 3 0 (fun | 4 => fin3 0x02167 0x04368 0x0539a | 6 => fin3 0x02167 0x04568 0x0539a | 9 => fin3 0x02167 0x0459a 0x05368 | _ => .finish []) | 5 => fin3 0x02167 0x04568 0x0639a | 7 => fin3 0x02168 0x04536 0x0739a | 8 => fin3 0x02167 0x04536 0x0839a | 9 => fin3 0x02167 0x04536 0x0869a | _ => .finish []) | 5 => sw 5 6 1 (fun | 0 => fin3 0x02167 0x04368 0x0539a | 7 => fin3 0x02168 0x04357 0x0639a | 8 => fin3 0x02167 0x04358 0x0639a | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(60,(c3_272,1070929451621160240)),(75,(c3_272,1070930551132787760)),(46,(c3_100,1070927798378456385)),(61,(c3_311,1070929451621364240)),(76,(c3_311,1070930551132926480)),(136,(c3_198,1070934944346550785)),(47,(c3_100,1070927729658979650)),(62,(c3_311,1070929451621364000)),(77,(c3_311,1070930551132926240)),(137,(c3_198,1070934944346550530)),(109,(c3_289,1070932749281532000)),(124,(c3_289,1070933848793159520)),(154,(c3_124,1070935975138640400)),(110,(c3_289,1070932749014145120)),(125,(c3_289,1070933848525772640)),(155,(c3_124,1070935975137595920)),(142,(c3_320,1070934944598209040)),(143,(c3_320,1070934940571677200))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_321 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,7),(0,8),(0,10),(1,2),(3,4),(3,5),(3,9),(3,10),(4,5),(6,7),(6,8),(6,9)]
  let t : Plan := sw 4 7 0 (fun | 3 => sw 3 1 5 (fun | 0 => fin3 0x02154 0x03768 0x0693a | 2 => sw 7 5 6 (fun | 1 => fin3 0x01732 0x04568 0x0693a | 3 => fin3 0x01532 0x04568 0x0693a | 4 => fin3 0x01568 0x02374 0x0693a | _ => .finish []) | 7 => fin3 0x01768 0x02154 0x0693a | 9 => fin3 0x01968 0x02154 0x0673a | 10 => sw 2 3 0 (fun | 1 => fin3 0x01376 0x03968 0x0451a | 7 => fin3 0x01276 0x03968 0x0451a | 9 => fin3 0x01296 0x03768 0x0451a | _ => .finish []) | _ => .finish []) | 5 => sw 1 5 3 (fun | 0 => fin3 0x02134 0x05768 0x0693a | 2 => sw 0 8 1 (fun | 2 => fin3 0x04318 0x0693a 0x25768 | 4 => fin3 0x02576 0x0813a 0x34869 | 10 => fin3 0x02576 0x04318 0x3968a | _ => .finish []) | 7 => fin3 0x01768 0x02134 0x0693a | _ => .finish []) | 6 => sw 0 1 6 (fun | 4 => fin3 0x0143a 0x02168 0x35469 | 8 => sw 0 3 1 (fun | 2 => fin3 0x0453a 0x12346 0x13968 | 5 => fin3 0x02164 0x0543a 0x13968 | 9 => fin3 0x02169 0x0453a 0x13468 | _ => .finish []) | 10 => fin3 0x01a34 0x02168 0x35469 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(60,(c3_274,1070929451621160240)),(75,(c3_274,1070930551132787760)),(46,(c3_092,1070928215122646880)),(61,(c3_313,1070929451621364240)),(76,(c3_313,1070930551132926480)),(136,(c3_195,1070934403717543425)),(47,(c3_092,1070928215105873760)),(62,(c3_313,1070929451621364000)),(77,(c3_313,1070930551132926240)),(137,(c3_195,1070934334998066690)),(108,(c3_098,1070932613236273680)),(123,(c3_098,1070933644028424720)),(94,(c3_092,1070931586215642420)),(109,(c3_292,1070932731665455200)),(124,(c3_292,1070933831177082720)),(95,(c3_092,1070931586215642165)),(110,(c3_292,1070932727371536480)),(125,(c3_292,1070933826883164000))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_131 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,8),(1,2),(3,4),(3,5),(3,9),(4,5),(6,7),(7,8),(7,10),(9,10)]
  let t : Plan := sw 1 3 2 (fun | 4 => sw 7 9 0 (fun | 3 => fin3 0x01453 0x02376 0x087a9 | 6 => fin3 0x01453 0x02396 0x087a9 | 8 => fin3 0x01453 0x02398 0x067a9 | _ => .finish []) | 5 => sw 7 9 0 (fun | 3 => fin3 0x01543 0x02376 0x087a9 | 6 => fin3 0x01543 0x02396 0x087a9 | 8 => fin3 0x01543 0x02398 0x067a9 | _ => .finish []) | 9 => sw 4 6 0 (fun | 3 => fin3 0x019a7 0x02354 0x03678 | 5 => sw 3 6 0 (fun | 2 => fin3 0x019a7 0x02678 0x04356 | 4 => fin3 0x019a7 0x02356 0x04678 | 7 => fin3 0x019a7 0x02356 0x04378 | _ => .finish []) | 7 => fin3 0x019a7 0x02354 0x03478 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_072,1070929451621364240)),(76,(c3_072,1070930551132926480)),(136,(c3_090,1070934944598209040)),(151,(c3_078,1070935498917425520)),(62,(c3_072,1070929451621364000)),(77,(c3_072,1070930551132926240)),(137,(c3_090,1070934944598208800)),(152,(c3_078,1070935430197949040)),(94,(c3_114,1070931650643505680)),(109,(c3_082,1070932750135002420)),(124,(c3_114,1070933849129890320)),(154,(c3_124,1070935975390360080)),(95,(c3_114,1070931650642522640)),(110,(c3_082,1070932750135002165)),(125,(c3_114,1070933849128907280)),(155,(c3_124,1070935975389377040)),(141,(c3_127,1070934944598209040)),(143,(c3_127,1070934936041828880))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_322 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,7),(0,8),(0,10),(1,2),(3,4),(3,5),(4,5),(6,7),(6,8),(6,9),(7,9),(7,10)]
  let t : Plan := sw 1 3 0 (fun | 2 => sw 4 9 3 (fun | 5 => fin3 0x02396 0x03597 0x0867a | 6 => fin3 0x02397 0x03546 0x0867a | 7 => fin3 0x02396 0x03547 0x0867a | _ => .finish []) | 4 => sw 9 4 6 (fun | 1 => fin3 0x02197 0x03546 0x0867a | 5 => fin3 0x02146 0x03597 0x0867a | 7 => fin3 0x02146 0x03547 0x0867a | _ => .finish []) | 5 => sw 9 5 6 (fun | 1 => fin3 0x02197 0x03456 0x0867a | 4 => fin3 0x02156 0x03497 0x0867a | 7 => fin3 0x02156 0x03457 0x0867a | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_275,1070928352109740560)),(60,(c3_275,1070929451621364240)),(75,(c3_275,1070930551132926480)),(46,(c3_314,1070928352109740560)),(61,(c3_314,1070929451621364240)),(76,(c3_314,1070930551132926480)),(136,(c3_316,1070934944598209040)),(47,(c3_314,1070928352109740320)),(62,(c3_314,1070929451621364000)),(77,(c3_314,1070930551132926240)),(137,(c3_316,1070934944598208800)),(93,(c3_098,1070931650643505680)),(108,(c3_098,1070932613236273680)),(123,(c3_127,1070933784957039120)),(138,(c3_320,1070934944598209040)),(153,(c3_127,1070935975138701840)),(94,(c3_098,1070931650643444240)),(109,(c3_098,1070932613236212240)),(124,(c3_127,1070933784956977680)),(139,(c3_320,1070934944598147600)),(154,(c3_127,1070935975138640400)),(95,(c3_098,1070931650642399760)),(110,(c3_098,1070932613235167760)),(125,(c3_127,1070933784955933200)),(140,(c3_320,1070934944597103120)),(155,(c3_127,1070935975137595920))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_308 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,7),(0,8),(0,11),(1,2),(3,4),(3,5),(4,5),(6,7),(6,8),(6,9),(9,10),(10,11)]
  let t : Plan := sw 3 7 0 (fun | 4 => sw 1 4 0 (fun | 2 => fin3 0x02453 0x04768 0x069ab | 5 => fin3 0x02153 0x04768 0x069ab | 7 => sw 7 5 1 (fun | 3 => fin3 0x02154 0x03768 0x069ab | 4 => fin3 0x02153 0x04768 0x069ab | 6 => fin3 0x02153 0x04568 0x069ab | _ => .finish []) | _ => .finish []) | 5 => sw 1 5 0 (fun | 2 => fin3 0x02543 0x05768 0x069ab | 4 => fin3 0x02143 0x05768 0x069ab | 7 => sw 7 4 1 (fun | 3 => fin3 0x02145 0x03768 0x069ab | 5 => fin3 0x02143 0x05768 0x069ab | 6 => fin3 0x02143 0x05468 0x069ab | _ => .finish []) | _ => .finish []) | 6 => sw 1 4 0 (fun | 2 => fin3 0x02453 0x04368 0x069ab | 3 => sw 0 8 11 (fun | 2 => fin3 0x03128 0x04536 0x68ba9 | 3 => fin3 0x02136 0x04538 0x68ba9 | 4 => fin3 0x02136 0x03548 0x68ba9 | _ => .finish []) | 5 => fin3 0x02153 0x04368 0x069ab | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_271,1070796410714407440)),(60,(c3_271,1070814002900447760)),(75,(c3_271,1070831595086426640)),(46,(c3_309,1070796410714407440)),(61,(c3_309,1070814002900447760)),(76,(c3_309,1070831595086426640)),(136,(c3_315,1070901959249375760)),(151,(c3_317,1070919482715943440)),(47,(c3_309,1070796410714407200)),(62,(c3_309,1070814002900447520)),(77,(c3_309,1070831595086426400)),(137,(c3_315,1070901959249375520)),(152,(c3_317,1070919482715943200)),(93,(c3_097,1070849187271422480)),(108,(c3_318,1070866779440689680)),(123,(c3_318,1070884371358298640)),(138,(c3_319,1070901959249375760)),(153,(c3_321,1070919482715943440)),(168,(c3_131,1070934944346550800)),(94,(c3_097,1070849187271361040)),(109,(c3_318,1070866779440628240)),(124,(c3_318,1070884371358237200)),(139,(c3_319,1070901959249314320)),(154,(c3_321,1070919482715882000)),(169,(c3_131,1070934944346489360)),(95,(c3_097,1070849187270316560)),(110,(c3_318,1070866779439583760)),(125,(c3_318,1070884371357192720)),(140,(c3_319,1070901959248269840)),(155,(c3_321,1070919482714837520)),(170,(c3_131,1070934944345444880)),(157,(c3_322,1070919482715943440)),(158,(c3_322,1070919478689411600))]
  ⟨E,close E t (by decide +kernel) 12 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_057 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,6),(0,8),(1,2),(1,3),(1,4),(3,4),(3,7),(4,5),(5,6),(6,7),(6,8)]
  let t : Plan := fin3 0x01376 0x02143 0x04568
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(77,(c3_022,1070935962791719440)),(107,(c3_022,1070935971348038160))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_325 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,9),(1,2),(1,3),(1,4),(1,5),(1,6),(2,5),(2,6),(3,4),(5,7),(7,8),(8,9)]
  let t : Plan := sw 1 3 0 (fun | 2 => fin3 0x02513 0x05789 0x14326 | 5 => fin3 0x02143 0x05789 0x13526 | 6 => fin3 0x02143 0x05789 0x13625 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_273,1070935902087559425)),(122,(c3_083,1070935902089582850)),(108,(c3_055,1070935838452680225)),(123,(c3_057,1070935889979704865)),(138,(c3_055,1070935975354455585)),(109,(c3_055,1070935838436951585)),(124,(c3_057,1070935885701514785)),(139,(c3_055,1070935975338726945)),(111,(c3_104,1070935838488134705)),(126,(c3_111,1070935902157546545)),(141,(c3_104,1070935975386960945))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_056 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,6),(0,8),(1,2),(1,3),(1,4),(3,4),(3,6),(4,5),(5,6),(6,7),(7,8)]
  let t : Plan := fin3 0x01456 0x02134 0x03678
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_007,1070935970589062160)),(77,(c3_021,1070935962791719440)),(107,(c3_026,1070935970593124880)),(109,(c3_009,1070935969782653760)),(125,(c3_029,1070935973962409040))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_116 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,7),(0,9),(1,2),(3,4),(3,5),(3,7),(4,5),(4,6),(6,7),(7,8),(8,9)]
  let t : Plan := sw 0 1 3 (fun | 4 => sw 3 8 1 (fun | 4 => fin3 0x01467 0x02189 0x35487 | 5 => fin3 0x01437 0x02189 0x45876 | 9 => fin3 0x01439 0x02187 0x35467 | _ => .finish []) | 7 => fin3 0x01789 0x02134 0x35467 | 9 => fin3 0x01987 0x02134 0x35467 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_056,1070935705093681680)),(91,(c3_028,1070935773730386240)),(121,(c3_048,1070935898530858800)),(77,(c3_056,1070935705093681440)),(92,(c3_028,1070935773713609280)),(122,(c3_048,1070935898546587440)),(124,(c3_083,1070935898631243060)),(125,(c3_109,1070935910965850640)),(140,(c3_111,1070935975390360080)),(141,(c3_115,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_136 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,3),(1,4),(1,5),(1,6),(2,5),(2,6),(3,4),(3,7),(7,8),(8,9)]
  let t : Plan := sw 1 3 2 (fun | 5 => fin3 0x01352 0x03789 0x14326 | 6 => fin3 0x01362 0x03789 0x14325 | 7 => fin3 0x01789 0x02513 0x14326 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_135,1070935910965850640)),(107,(c3_005,1070935838488277010)),(122,(c3_044,1070935889491337985)),(124,(c3_048,1070935910630506545)),(139,(c3_025,1070935975390360065)),(110,(c3_137,1070935842514809360)),(125,(c3_138,1070935910965850640)),(140,(c3_055,1070935971327923745)),(111,(c3_137,1070935842499080720)),(126,(c3_138,1070935910950122000)),(141,(c3_055,1070935971327927585))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_326 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,9),(1,2),(1,3),(1,4),(1,5),(1,6),(3,4),(3,5),(3,8),(5,7),(6,7),(8,9)]
  let t : Plan := sw 0 1 3 (fun | 4 => fin3 0x01675 0x02153 0x04389 | 6 => fin3 0x01576 0x02143 0x05389 | 9 => fin3 0x01675 0x02143 0x15389 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(107,(c3_055,1070935838452680225)),(122,(c3_028,1070935898047709985)),(109,(c3_055,1070935842442524225)),(139,(c3_028,1070935966733578305)),(126,(c3_138,1070935902880138005)),(141,(c3_138,1070935971297767445)),(127,(c3_287,1070935898131280385)),(142,(c3_287,1070935966833837105))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_327 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,9),(1,2),(1,3),(1,4),(1,5),(1,6),(3,4),(3,8),(3,9),(5,7),(5,8),(6,7)]
  let t : Plan := fin3 0x01675 0x02139 0x14385
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(107,(c3_057,1070935821261276705)),(122,(c3_045,1070935890030035745)),(108,(c3_044,1070935812717686865)),(109,(c3_138,1070935838486037525)),(126,(c3_085,1070935910112449025)),(141,(c3_138,1070935971296718870)),(142,(c3_062,1070935958477033985))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_139 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,3),(1,4),(1,5),(1,7),(3,4),(3,5),(5,6),(5,8),(6,7),(8,9)]
  let t : Plan := fin3 0x01589 0x02143 0x13567
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_005,1070935773808964880)),(92,(c3_137,1070935773812109840)),(122,(c3_028,1070935902074249985)),(94,(c3_055,1070935773722924865)),(124,(c3_045,1070935881455845425)),(139,(c3_056,1070935970813325825)),(141,(c3_087,1070935949523178545)),(127,(c3_030,1070935881399300945)),(142,(c3_140,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_324 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,10),(1,2),(1,3),(1,4),(1,5),(1,6),(3,4),(5,7),(5,8),(6,7),(8,9),(9,10)]
  let t : Plan := sw 0 1 3 (fun | 4 => sw 3 7 0 (fun | 4 => fin3 0x01574 0x02167 0x0589a | 5 => fin3 0x01534 0x02167 0x0589a | 6 => fin3 0x01634 0x02157 0x0589a | _ => .finish []) | 6 => fin3 0x01576 0x02143 0x0589a | 10 => fin3 0x01675 0x02143 0x1589a | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(136,(c3_272,1070934666158291025)),(107,(c3_325,1070932750138356240)),(122,(c3_110,1070933784702288945)),(137,(c3_116,1070934664927118385)),(108,(c3_136,1070932613235082005)),(123,(c3_326,1070933849381548560)),(138,(c3_327,1070934944598209040)),(153,(c3_139,1070935975138558995)),(109,(c3_136,1070932613234033685)),(124,(c3_326,1070933849381487120)),(139,(c3_327,1070934944598147600)),(154,(c3_139,1070935975138558740)),(126,(c3_114,1070933847940883505)),(141,(c3_296,1070934403718590545)),(156,(c3_291,1070935975390360065)),(142,(c3_292,1070934669787410945)),(157,(c3_300,1070935769785577985))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_004 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(3,4),(3,7)]
  let t : Plan := sw 1 3 2 (fun | 5 => fin3 0x01432 0x03716 0x05318 | 6 => fin3 0x01432 0x03715 0x06318 | 8 => fin3 0x01432 0x03715 0x06138 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := []
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_329 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,9),(1,2),(1,3),(1,4),(1,6),(1,7),(1,8),(1,9),(3,4),(5,6),(5,7),(5,8)]
  let t : Plan := sw 1 3 0 (fun | 2 => sw 2 5 3 (fun | 6 => fin3 0x02613 0x05719 0x14358 | 7 => fin3 0x02713 0x05619 0x14358 | 8 => fin3 0x02813 0x05619 0x14357 | _ => .finish []) | 6 => fin3 0x02143 0x05719 0x13658 | 7 => fin3 0x02143 0x05619 0x13758 | 8 => fin3 0x02143 0x05619 0x13857 | 9 => sw 9 5 3 (fun | 6 => fin3 0x02169 0x03175 0x14358 | 7 => fin3 0x02165 0x03179 0x14358 | 8 => fin3 0x02165 0x03189 0x14357 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(78,(c3_004,1070935701067006995)),(79,(c3_004,1070935701067006740))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_012 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6),(3,4),(3,7),(4,8),(7,8)]
  let t : Plan := sw 0 3 2 (fun | 5 => fin3 0x01234 0x03516 0x13784 | 6 => fin3 0x01234 0x03615 0x13784 | 7 => fin3 0x01487 0x03215 0x04316 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(107,(c3_007,1070935971363828240)),(122,(c3_007,1070935975390298640)),(110,(c3_007,1070935971360748560)),(125,(c3_007,1070935975387284240)),(111,(c3_007,1070935971344036880)),(126,(c3_007,1070935975370572560))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_046 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(2,7),(2,8),(3,4),(3,7),(4,5),(4,6)]
  let t : Plan := fin3 0x01345 0x02146 0x03728
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(124,(c3_007,1070935975390286400)),(110,(c3_024,1070935970860511760)),(111,(c3_024,1070935970593124880))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_121 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(3,4),(3,5),(3,8),(4,5),(4,6),(4,7),(5,9),(8,9)]
  let t : Plan := sw 0 1 3 (fun | 5 => sw 3 4 1 (fun | 6 => fin3 0x01536 0x02147 0x34598 | 7 => fin3 0x01537 0x02146 0x34598 | 8 => fin3 0x01546 0x02147 0x34895 | _ => .finish []) | 6 => fin3 0x01647 0x02135 0x34598 | 7 => fin3 0x01746 0x02135 0x34598 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_012,1070935636374270480)),(121,(c3_046,1070935881455784240)),(136,(c3_046,1070935949906817360)),(62,(c3_012,1070935636374270240)),(122,(c3_046,1070935877160817200)),(137,(c3_046,1070935945611850320)),(126,(c3_109,1070935902156829200)),(141,(c3_109,1070935970859405840)),(127,(c3_109,1070935898130297360)),(142,(c3_109,1070935966832874000))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_033 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,6),(0,7),(1,2),(1,3),(1,4),(2,3),(2,5),(3,4),(4,5),(5,6),(5,7)]
  let t : Plan := fin3 0x01256 0x02314 0x03457
  let rows : List (ℕ × (Cert 3 × ℕ)) := []
  ⟨E,close E t (by decide +kernel) 8 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_054 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,6),(0,8),(1,2),(1,3),(1,4),(3,4),(3,7),(4,5),(5,6),(5,7),(5,8)]
  let t : Plan := fin3 0x01456 0x02134 0x03758
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(77,(c3_006,1070935962539999490)),(107,(c3_033,1070935971363828240))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_011 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(1,5),(1,6),(3,4),(3,7),(4,7),(4,8)]
  let t : Plan := sw 0 4 2 (fun | 5 => fin3 0x01243 0x06148 0x13745 | 6 => fin3 0x01243 0x05148 0x13746 | 7 => fin3 0x01243 0x05137 0x06148 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(107,(c3_006,1070935971363828240)),(110,(c3_006,1070935971360690960)),(111,(c3_006,1070935971343917840))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_047 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,7),(0,8),(1,2),(1,3),(1,4),(2,6),(2,8),(3,4),(3,6),(5,6),(6,7)]
  let t : Plan := fin3 0x01365 0x02143 0x07628
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(79,(c3_036,1070935962787660080)),(109,(c3_036,1070935971344040240)),(124,(c3_033,1070935975374570000))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_113 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,7),(0,9),(1,2),(3,4),(3,5),(3,8),(4,5),(4,6),(6,7),(6,8),(6,9)]
  let t : Plan := sw 0 1 3 (fun | 4 => sw 3 6 1 (fun | 5 => fin3 0x01467 0x02169 0x34568 | 7 => fin3 0x01437 0x02169 0x35468 | 9 => fin3 0x01439 0x02167 0x35468 | _ => .finish []) | 7 => fin3 0x01769 0x02134 0x35468 | 9 => fin3 0x01967 0x02134 0x35468 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_054,1070935705093681680)),(91,(c3_011,1070935768747426305)),(121,(c3_047,1070935881440117040)),(77,(c3_054,1070935705093681440)),(92,(c3_011,1070935768747426050)),(122,(c3_047,1070935877145150000)),(110,(c3_103,1070935842514809360)),(140,(c3_103,1070935971363828240))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_003 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,9),(1,2),(1,3),(1,4),(1,5),(1,6),(3,4),(3,7),(7,8),(8,9)]
  let t : Plan := sw 1 3 2 (fun | 5 => fin3 0x01432 0x03789 0x05316 | 6 => fin3 0x01432 0x03789 0x05136 | 7 => fin3 0x01789 0x02315 0x03416 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_004,1070935910965850640)),(107,(c3_005,1070935842514809360)),(122,(c3_010,1070935910965850640)),(124,(c3_011,1070935910965850640)),(139,(c3_012,1070935975390360080)),(110,(c3_005,1070935842511664400)),(125,(c3_010,1070935910962705680)),(111,(c3_005,1070935842494887440)),(126,(c3_010,1070935910945928720))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_330 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,9),(1,2),(1,3),(1,4),(1,6),(1,7),(3,4),(3,5),(3,8),(5,6),(5,7),(8,9)]
  let t : Plan := fin3 0x01389 0x02165 0x14357
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(122,(c3_047,1070935889475601185)),(139,(c3_047,1070935949605089345)),(126,(c3_062,1070935881449563185)),(141,(c3_062,1070935958493684225)),(127,(c3_062,1070935881432790065)),(142,(c3_062,1070935958476911105))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_331 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,9),(1,2),(1,3),(1,4),(1,6),(1,7),(3,4),(3,8),(3,9),(5,6),(5,7),(5,8)]
  let t : Plan := fin3 0x01439 0x02165 0x13857
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(122,(c3_046,1070935890045764385)),(79,(c3_010,1070935675297607745)),(141,(c3_287,1070935970592982065)),(142,(c3_287,1070935966299063345))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_142 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,3),(1,4),(1,5),(1,7),(3,4),(3,6),(5,6),(6,7),(6,8),(8,9)]
  let t : Plan := sw 0 1 4 (fun | 5 => fin3 0x01763 0x02134 0x05689 | 7 => fin3 0x01563 0x02134 0x07689 | 9 => fin3 0x01563 0x02134 0x17689 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_135,1070935889538277395)),(92,(c3_005,1070935769785577490)),(122,(c3_047,1070935889491337985)),(124,(c3_046,1070935881454862385)),(139,(c3_054,1070935971348038145)),(140,(c3_087,1070935958163444225)),(142,(c3_087,1070935957626581505))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_328 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,10),(1,2),(1,3),(1,4),(1,6),(1,7),(3,4),(5,6),(5,7),(5,8),(8,9),(9,10)]
  let t : Plan := sw 1 3 0 (fun | 2 => sw 2 5 3 (fun | 6 => fin3 0x02613 0x0589a 0x14357 | 7 => fin3 0x02713 0x0589a 0x14356 | 8 => fin3 0x0289a 0x03165 0x14357 | _ => .finish []) | 6 => fin3 0x02143 0x0589a 0x13657 | 7 => fin3 0x02143 0x0589a 0x13756 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_272,1070933784957039105)),(136,(c3_329,1070934944598209040)),(122,(c3_121,1070933784953947185)),(137,(c3_113,1070934738159543345)),(78,(c3_003,1070930414230701075)),(123,(c3_330,1070933849381548560)),(138,(c3_331,1070934944598209040)),(153,(c3_142,1070935975374488595)),(79,(c3_003,1070930414230700820)),(124,(c3_330,1070933849381487120)),(139,(c3_331,1070934944598147600)),(154,(c3_142,1070935975374488340)),(141,(c3_122,1070934403334890545)),(156,(c3_300,1070935842499080705)),(142,(c3_122,1070934403066459185)),(157,(c3_300,1070935773780652545))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_013 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,7),(0,9),(1,2),(1,3),(1,4),(1,8),(1,9),(3,4),(3,8),(5,6),(6,7)]
  let t : Plan := sw 4 6 1 (fun | 3 => fin3 0x01365 0x02167 0x03819 | 5 => fin3 0x01345 0x02167 0x03819 | 7 => fin3 0x01347 0x02165 0x03819 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_004,1070935773812109840)),(92,(c3_014,1070935773812109840)),(93,(c3_015,1070935773812109840)),(79,(c3_005,1070935695996498960)),(94,(c3_016,1070935773812109840)),(109,(c3_005,1070935824845517840)),(125,(c3_005,1070935902154667280)),(126,(c3_016,1070935910177452560)),(141,(c3_014,1070935949905770000)),(127,(c3_005,1070935893564733200))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_094 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,7),(0,8),(1,2),(1,6),(1,8),(3,4),(3,5),(3,6),(4,5),(4,6),(6,7)]
  let t : Plan := sw 0 5 1 (fun | 2 => fin3 0x03467 0x04518 0x12536 | 7 => fin3 0x02153 0x04618 0x34576 | 8 => fin3 0x02153 0x04367 0x16458 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_006,1070935962536002320)),(77,(c3_036,1070935962786611760)),(110,(c3_038,1070935971276936240)),(125,(c3_036,1070935974060901680))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_333 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,9),(1,2),(1,3),(1,4),(1,8),(1,9),(3,4),(3,5),(3,6),(5,7),(5,8),(6,7)]
  let t : Plan := sw 0 7 1 (fun | 2 => fin3 0x05319 0x12758 0x14367 | 6 => fin3 0x02136 0x05719 0x14358 | 9 => fin3 0x02135 0x14367 0x18579 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_044,1070935765252576560)),(106,(c3_135,1070935837730156565)),(92,(c3_285,1070935769212008705)),(107,(c3_062,1070935820534622465)),(109,(c3_094,1070935842499080705)),(126,(c3_065,1070935902809056305)),(141,(c3_285,1070935975374631425)),(142,(c3_062,1070935957973594625))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_334 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,9),(1,2),(1,3),(1,4),(1,8),(1,9),(3,4),(3,6),(3,7),(5,6),(5,7),(5,8)]
  let t : Plan := sw 0 6 1 (fun | 2 => fin3 0x05619 0x12634 0x13758 | 3 => fin3 0x02143 0x05619 0x13758 | 9 => fin3 0x02165 0x13758 0x14369 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(92,(c3_287,1070935768709006385)),(107,(c3_287,1070935837411705905)),(79,(c3_014,1070935700559769665)),(141,(c3_287,1070935974871172145)),(142,(c3_287,1070935974855443505))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_332 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,10),(1,2),(1,3),(1,4),(1,9),(1,10),(3,4),(5,6),(5,8),(5,9),(6,7),(7,8)]
  let t : Plan := sw 2 7 0 (fun | 1 => sw 3 6 1 (fun | 4 => fin3 0x01465 0x0761a 0x17859 | 5 => fin3 0x01435 0x0761a 0x17859 | 7 => fin3 0x01437 0x0561a 0x17859 | _ => .finish []) | 6 => sw 8 3 7 (fun | 1 => fin3 0x01437 0x0581a 0x12659 | 4 => fin3 0x01265 0x0731a 0x14859 | 5 => fin3 0x01265 0x0731a 0x14359 | _ => .finish []) | 8 => sw 6 3 7 (fun | 1 => fin3 0x01437 0x0561a 0x12859 | 4 => fin3 0x01285 0x0731a 0x14659 | 5 => fin3 0x01285 0x0731a 0x14359 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(105,(c3_092,1070932613168043600)),(91,(c3_272,1070931440637851985)),(106,(c3_329,1070932750138356240)),(121,(c3_272,1070933631071172945)),(92,(c3_300,1070931573297396225)),(107,(c3_290,1070932676567120385)),(122,(c3_300,1070933771783780865)),(78,(c3_013,1070930486708274195)),(93,(c3_333,1070931650643505680)),(108,(c3_334,1070932750138356240)),(123,(c3_333,1070933849129890320)),(79,(c3_013,1070930486708273940)),(94,(c3_333,1070931650643444240)),(109,(c3_334,1070932750138294800)),(124,(c3_333,1070933849129828880)),(156,(c3_300,1070935971348099585)),(142,(c3_124,1070934813804164145)),(157,(c3_290,1070935975107244545)),(158,(c3_300,1070935970813325825))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_032 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,6),(0,8),(1,2),(1,3),(1,4),(2,3),(2,7),(3,4),(4,5),(5,6),(7,8)]
  let t : Plan := fin3 0x01278 0x02314 0x03456
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(77,(c3_019,1070935962791719440)),(109,(c3_019,1070935970813256720)),(110,(c3_033,1070935971363828240)),(125,(c3_022,1070935975138632720)),(111,(c3_022,1070935971348038160))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_053 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,6),(0,8),(1,2),(1,3),(1,4),(3,4),(3,5),(4,5),(5,6),(5,7),(7,8)]
  let t : Plan := fin3 0x01354 0x02143 0x06578
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_006,1070935970857435920)),(77,(c3_019,1070935962791719440)),(107,(c3_036,1070935971360751920))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_051 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,6),(0,9),(1,2),(1,3),(1,4),(3,4),(3,7),(4,5),(5,6),(7,8),(8,9)]
  let t : Plan := fin3 0x01456 0x02134 0x03789
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_005,1070935897591460880)),(77,(c3_020,1070935705093681680)),(107,(c3_032,1070935842514809360)),(122,(c3_045,1070935910965850640)),(124,(c3_052,1070935910965850640)),(110,(c3_053,1070935842514809360)),(125,(c3_054,1070935910965850640)),(140,(c3_055,1070935975390360080)),(111,(c3_056,1070935842514809360)),(126,(c3_057,1070935910965850640))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_064 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,7),(0,8),(1,2),(1,3),(1,4),(3,4),(3,6),(4,6),(4,8),(5,6),(6,7)]
  let t : Plan := fin3 0x01365 0x02143 0x07648
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(92,(c3_006,1070935967085637920))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_159 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,7),(1,2),(1,3),(1,4),(2,5),(2,6),(3,4),(3,5),(4,5),(4,6),(5,6),(6,7)]
  let t : Plan := fin3 0x01267 0x02543 0x13564
  let rows : List (ℕ × (Cert 3 × ℕ)) := []
  ⟨E,close E t (by decide +kernel) 8 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_160 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(1,2),(1,3),(1,4),(2,5),(2,6),(3,4),(3,5),(4,5),(4,6),(5,7),(6,7)]
  let t : Plan := fin3 0x01452 0x03126 0x34675
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_027,1070935975356932865))]
  ⟨E,close E t (by decide +kernel) 8 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_158 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,8),(1,2),(1,3),(1,4),(2,5),(2,6),(3,4),(3,5),(4,5),(4,6),(5,7),(7,8)]
  let t : Plan := fin3 0x01452 0x03578 0x12643
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_026,1070935970857373745)),(124,(c3_036,1070935975390221060)),(111,(c3_159,1070935971363828240)),(126,(c3_160,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_337 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,8),(1,2),(1,3),(1,4),(2,3),(2,5),(3,4),(3,6),(4,7),(4,8),(5,6),(5,7)]
  let t : Plan := fin3 0x01325 0x02148 0x34756
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(126,(c3_159,1070935975368201780))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_153 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(1,2),(1,3),(1,4),(2,4),(2,6),(3,4),(3,5),(4,5),(5,6),(5,7),(6,7)]
  let t : Plan := fin3 0x01342 0x03576 0x12654
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_027,1070935975372661505))]
  ⟨E,close E t (by decide +kernel) 8 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_152 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,8),(1,2),(1,3),(1,4),(2,4),(2,6),(3,4),(3,5),(4,5),(5,6),(5,7),(7,8)]
  let t : Plan := fin3 0x01342 0x03578 0x12654
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_026,1070935970857435185)),(107,(c3_061,1070935970809059330)),(124,(c3_022,1070935975390159620)),(126,(c3_153,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_177 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(1,2),(1,3),(1,4),(2,5),(2,7),(3,4),(3,6),(5,6),(5,8),(6,7),(6,8)]
  let t : Plan := fin3 0x01365 0x02143 0x25867
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_026,1070935975357731585)),(79,(c3_022,1070935962791518980)),(109,(c3_153,1070935971363685395)),(124,(c3_159,1070935975389238530))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_164 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(1,2),(1,3),(1,4),(2,5),(2,7),(3,4),(3,8),(4,5),(4,8),(5,6),(6,7)]
  let t : Plan := fin3 0x01483 0x02765 0x12543
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_029,1070935966733582385)),(122,(c3_021,1070935975390298130)),(93,(c3_024,1070935966833837075)),(108,(c3_036,1070935971362840835)),(109,(c3_061,1070935970806765620)),(126,(c3_159,1070935975389238530)),(127,(c3_160,1070935975107244560))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_336 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,9),(1,2),(1,3),(1,4),(2,3),(2,5),(3,4),(3,6),(5,6),(5,7),(7,8),(8,9)]
  let t : Plan := fin3 0x01432 0x05789 0x12563
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_045,1070935820540597025)),(121,(c3_287,1070935901836215345)),(122,(c3_030,1070935902157811730)),(108,(c3_284,1070935838384608275)),(123,(c3_064,1070935910949856275)),(138,(c3_053,1070935975390217235)),(79,(c3_020,1070935696537158420)),(109,(c3_158,1070935842513687840)),(124,(c3_337,1070935910965850640)),(139,(c3_152,1070935975390216980)),(126,(c3_177,1070935902912786450)),(141,(c3_164,1070935958245020960))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_339 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,8),(1,2),(1,3),(1,4),(2,5),(2,6),(3,4),(3,5),(3,6),(3,7),(3,8),(5,7)]
  let t : Plan := fin3 0x01352 0x05738 0x12634
  let rows : List (ℕ × (Cert 3 × ℕ)) := []
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_060 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(3,4),(3,5),(4,5),(4,6),(5,7),(7,8)]
  let t : Plan := fin3 0x01345 0x02146 0x03578
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_006,1070935970857374480)),(107,(c3_024,1070935970860511760)),(124,(c3_009,1070935974044193600)),(111,(c3_061,1070935971363828240))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_203 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,7),(1,2),(1,4),(1,6),(2,4),(2,6),(3,4),(3,5),(3,6),(4,5),(5,6),(5,7)]
  let t : Plan := fin3 0x01243 0x02657 0x14536
  let rows : List (ℕ × (Cert 3 × ℕ)) := []
  ⟨E,close E t (by decide +kernel) 8 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_340 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,8),(1,2),(1,3),(1,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,7),(7,8)]
  let t : Plan := fin3 0x01352 0x05478 0x12634
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(107,(c3_024,1070935970860449810)),(123,(c3_024,1070935975138558995)),(111,(c3_203,1070935971341607990)),(126,(c3_203,1070935975372337670))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_341 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,8),(1,2),(1,3),(1,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,7),(4,8),(5,7)]
  let t : Plan := fin3 0x01348 0x02635 0x12574
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(111,(c3_159,1070935971328315680)),(126,(c3_203,1070935975389114885))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_342 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,8),(1,2),(1,3),(1,4),(2,5),(2,6),(3,4),(3,5),(3,6),(5,6),(6,7),(7,8)]
  let t : Plan := fin3 0x01352 0x05678 0x12634
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_061,1070935970240866305)),(123,(c3_061,1070935975390217235)),(109,(c3_159,1070935971328315680)),(124,(c3_159,1070935975390216980))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_217 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,8),(1,2),(1,4),(1,7),(2,3),(2,6),(3,4),(3,5),(4,5),(4,6),(6,7),(6,8)]
  let t : Plan := fin3 0x01762 0x03468 0x12354
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(108,(c3_026,1070935971347833875)),(110,(c3_203,1070935971308053830)),(125,(c3_160,1070935975307530800))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_205 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,8),(1,2),(1,4),(1,6),(2,4),(2,6),(3,4),(3,5),(3,6),(4,5),(6,7),(7,8)]
  let t : Plan := fin3 0x01243 0x02678 0x14536
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(109,(c3_036,1070935970589713940)),(124,(c3_036,1070935974868295700)),(110,(c3_203,1070935971363828240)),(125,(c3_203,1070935975356543510))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_338 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,9),(1,2),(1,3),(1,4),(2,5),(2,6),(3,4),(3,5),(3,6),(5,7),(7,8),(8,9)]
  let t : Plan := fin3 0x01352 0x05789 0x12634
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_045,1070935820540584785)),(121,(c3_062,1070935889237321985)),(122,(c3_087,1070935902089582850)),(123,(c3_339,1070935910965850640)),(138,(c3_060,1070935975390217235)),(109,(c3_340,1070935842514809360)),(124,(c3_341,1070935910965850640)),(139,(c3_158,1070935975390216980)),(111,(c3_342,1070935842514809360)),(126,(c3_217,1070935910964728400)),(141,(c3_205,1070935971362583045))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_206 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,8),(1,2),(1,4),(1,6),(2,4),(2,6),(3,4),(3,5),(3,7),(4,5),(6,7),(6,8)]
  let t : Plan := fin3 0x01268 0x02453 0x14376
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(124,(c3_022,1070935974868049940)),(95,(c3_036,1070935966831617045)),(125,(c3_203,1070935975354454550))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_344 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,8),(1,2),(1,3),(1,4),(2,5),(2,6),(3,4),(3,5),(3,7),(5,7),(6,7),(7,8)]
  let t : Plan := fin3 0x01375 0x02678 0x12534
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(94,(c3_159,1070935967083533600)),(124,(c3_159,1070935975136597250))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_218 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,8),(1,2),(1,4),(1,7),(2,3),(2,7),(3,4),(3,5),(4,5),(4,6),(6,7),(7,8)]
  let t : Plan := fin3 0x01453 0x02178 0x23467
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_029,1070935967081513520)),(124,(c3_061,1070935975134364980)),(110,(c3_024,1070935971361465365)),(125,(c3_160,1070935975137718530))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_343 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,9),(1,2),(1,3),(1,4),(2,5),(2,6),(3,4),(3,5),(3,8),(5,7),(6,7),(8,9)]
  let t : Plan := fin3 0x01389 0x02675 0x12534
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_055,1070935838452680225)),(122,(c3_028,1070935898131279890)),(93,(c3_284,1070935769665197075)),(94,(c3_158,1070935773810005280)),(109,(c3_340,1070935842514747920)),(139,(c3_164,1070935975138640400)),(126,(c3_217,1070935910964728400)),(141,(c3_206,1070935971362583045)),(127,(c3_344,1070935910965850640)),(142,(c3_218,1070935966832857170))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_220 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,8),(1,2),(1,6),(1,7),(2,3),(2,6),(3,4),(3,5),(4,5),(4,6),(4,7),(6,8)]
  let t : Plan := fin3 0x01743 0x02168 0x23546
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_026,1070935962791453745)),(125,(c3_159,1070935975356728865)),(127,(c3_153,1070935974817572630))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_345 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,9),(1,2),(1,3),(1,4),(2,5),(2,6),(3,4),(3,8),(3,9),(5,7),(5,8),(6,7)]
  let t : Plan := fin3 0x01439 0x02675 0x12583
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_057,1070935821261276705)),(93,(c3_064,1070935773780386835)),(108,(c3_339,1070935842514809360)),(79,(c3_045,1070935701067006740)),(94,(c3_337,1070935773812048400)),(109,(c3_341,1070935842514747920)),(126,(c3_177,1070935889973567570)),(141,(c3_206,1070935971345805830)),(142,(c3_220,1070935967084515410))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_166 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(1,2),(1,3),(1,4),(2,5),(2,7),(3,4),(3,8),(4,6),(4,8),(5,6),(6,7)]
  let t : Plan := sw 0 3 2 (fun | 4 => fin3 0x01384 0x03256 0x12764 | 6 => fin3 0x01483 0x12563 0x23467 | 8 => fin3 0x01256 0x03148 0x23467 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(122,(c3_033,1070935975374630930)),(78,(c3_026,1070935962539918355)),(108,(c3_026,1070935970592982035)),(125,(c3_160,1070935975324368945)),(127,(c3_160,1070935974787629105))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_175 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,7),(1,2),(1,3),(1,4),(2,5),(2,7),(3,4),(3,8),(5,6),(5,7),(5,8),(6,7)]
  let t : Plan := sw 0 7 1 (fun | 3 => fin3 0x02567 0x12734 0x13857 | 5 => fin3 0x02765 0x03417 0x12583 | 6 => fin3 0x02143 0x06527 0x13857 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_022,1070935966026780705)),(93,(c3_061,1070935967054038035)),(79,(c3_061,1070935962250385460)),(94,(c3_159,1070935967054038035)),(109,(c3_022,1070935970860315140))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_176 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(1,2),(1,3),(1,4),(2,5),(2,7),(3,4),(3,8),(5,6),(5,9),(6,7),(8,9)]
  let t : Plan := sw 1 2 3 (fun | 4 => fin3 0x01243 0x02765 0x23895 | 5 => fin3 0x01432 0x03895 0x12765 | 7 => fin3 0x01432 0x03895 0x12567 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_055,1070935769732896545)),(136,(c3_025,1070935966832993025)),(122,(c3_040,1070935910965850130)),(93,(c3_060,1070935769785435155)),(108,(c3_053,1070935838488134675)),(79,(c3_032,1070935691975922180)),(94,(c3_158,1070935769785435155)),(109,(c3_152,1070935838488134675)),(139,(c3_164,1070935975390360080)),(126,(c3_177,1070935910965850640)),(127,(c3_166,1070935890045637890)),(142,(c3_175,1070935974855586320))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_222 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,8),(1,2),(1,6),(1,8),(2,3),(2,6),(3,4),(3,5),(4,5),(6,7),(6,8),(7,8)]
  let t : Plan := sw 4 7 3 (fun | 5 => fin3 0x01862 0x03578 0x12376 | 6 => fin3 0x01873 0x02168 0x23546 | 8 => fin3 0x01862 0x03548 0x12376 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_029,1070935957618262625)),(76,(c3_029,1070935961644794465)),(108,(c3_108,1070935971359491395)),(94,(c3_061,1070935966829520180)),(109,(c3_153,1070935970522605590)),(124,(c3_061,1070935975386023220)),(95,(c3_061,1070935966829519925)),(110,(c3_153,1070935970270947350)),(125,(c3_061,1070935975386022965))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_346 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,9),(1,2),(1,3),(1,4),(2,5),(2,6),(3,4),(5,6),(5,7),(6,7),(6,8),(8,9)]
  let t : Plan := sw 3 7 1 (fun | 4 => fin3 0x01475 0x02689 0x12567 | 5 => fin3 0x01435 0x02689 0x12567 | 6 => fin3 0x01752 0x05689 0x12634 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_104,1070935838488134705)),(121,(c3_107,1070935902812005425)),(78,(c3_055,1070935701067006995)),(93,(c3_284,1070935769665197075)),(108,(c3_342,1070935842514809360)),(123,(c3_177,1070935889973567570)),(138,(c3_175,1070935974871314960)),(79,(c3_055,1070935701067006740)),(94,(c3_284,1070935769665196820)),(109,(c3_342,1070935842514747920)),(124,(c3_177,1070935885695377490)),(139,(c3_175,1070935974871253520)),(142,(c3_222,1070935971362706000))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_223 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,6),(1,8),(2,3),(2,7),(3,4),(3,5),(4,5),(6,7),(7,8),(7,9)]
  let t : Plan := sw 4 6 1 (fun | 3 => fin3 0x01872 0x03679 0x12354 | 5 => fin3 0x01879 0x02143 0x23567 | 7 => fin3 0x01872 0x03479 0x12354 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_054,1070935632331801905)),(76,(c3_054,1070935701051278385)),(93,(c3_111,1070935769277801795)),(123,(c3_111,1070935898126820675)),(94,(c3_217,1070935773812109840)),(109,(c3_064,1070935842431706420)),(124,(c3_217,1070935910714192400)),(139,(c3_166,1070935962791719170)),(95,(c3_217,1070935773811126800)),(110,(c3_064,1070935842431706165)),(125,(c3_217,1070935910713209360)),(140,(c3_166,1070935958496817410))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_347 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,6),(1,2),(1,3),(1,4),(2,5),(2,6),(3,4),(5,7),(5,8),(6,7),(6,9),(8,9)]
  let t : Plan := sw 0 3 2 (fun | 4 => fin3 0x01325 0x04126 0x57698 | 5 => fin3 0x01326 0x12534 0x57698 | 6 => fin3 0x01325 0x12634 0x57698 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_104,1070935842511410225)),(121,(c3_103,1070935910962451505)),(136,(c3_103,1070935975370187825)),(78,(c3_053,1070935701067006995)),(93,(c3_053,1070935773811966995)),(108,(c3_205,1070935838487032325)),(123,(c3_206,1070935902911541765)),(138,(c3_206,1070935971345805830)),(79,(c3_053,1070935701067006740)),(94,(c3_053,1070935773811966740)),(109,(c3_205,1070935838485987845)),(124,(c3_206,1070935902910497285)),(139,(c3_206,1070935971344761350))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_348 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,9),(1,2),(1,3),(1,4),(2,5),(2,6),(3,4),(5,7),(5,8),(6,7),(7,8),(7,9)]
  let t : Plan := sw 3 7 4 (fun | 1 => fin3 0x01475 0x02179 0x25876 | 5 => fin3 0x01352 0x05879 0x12674 | 6 => fin3 0x01362 0x05879 0x12574 | 8 => fin3 0x01385 0x02579 0x12674 | 9 => fin3 0x01475 0x02139 0x25876 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_273,1070935837663049985)),(121,(c3_111,1070935898127881265)),(78,(c3_057,1070935701067006995)),(93,(c3_177,1070935769785577490)),(108,(c3_339,1070935842514809360)),(123,(c3_344,1070935910965850640)),(138,(c3_177,1070935975138701840)),(79,(c3_057,1070935701067006740)),(94,(c3_177,1070935769785516050)),(109,(c3_339,1070935842514747920)),(124,(c3_344,1070935910965789200)),(139,(c3_177,1070935975138640400))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_221 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,6),(1,8),(2,3),(2,6),(3,4),(3,5),(4,5),(6,7),(6,9),(7,8)]
  let t : Plan := sw 0 3 1 (fun | 4 => fin3 0x02354 0x03169 0x12678 | 5 => fin3 0x02345 0x03169 0x12678 | 9 => sw 4 7 3 (fun | 5 => fin3 0x02613 0x12378 0x35769 | 6 => fin3 0x02613 0x12378 0x35469 | 8 => fin3 0x02673 0x12396 0x13548 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(105,(c3_077,1070935842514809360)),(61,(c3_056,1070935631796905265)),(76,(c3_056,1070935700516381745)),(108,(c3_109,1070935837728843075)),(123,(c3_103,1070935902909433155)),(94,(c3_060,1070935765251269940)),(109,(c3_220,1070935842514809360)),(124,(c3_218,1070935910714192400)),(139,(c3_164,1070935962791719170)),(95,(c3_060,1070935765251269685)),(110,(c3_220,1070935842513826320)),(125,(c3_218,1070935910713209360)),(140,(c3_164,1070935958496817410)),(143,(c3_222,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_335 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,10),(1,2),(1,3),(1,4),(2,5),(2,6),(3,4),(5,7),(5,8),(6,7),(8,9),(9,10)]
  let t : Plan := sw 3 7 1 (fun | 4 => fin3 0x01752 0x0589a 0x12674 | 5 => fin3 0x01762 0x0589a 0x12534 | 6 => fin3 0x01752 0x0589a 0x12634 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_325,1070932750138356240)),(121,(c3_110,1070933630941930545)),(136,(c3_300,1070934798549400065)),(137,(c3_088,1070934798551423490)),(78,(c3_051,1070930414230701075)),(93,(c3_336,1070931650643505680)),(108,(c3_338,1070932750138356240)),(123,(c3_343,1070933849381548560)),(138,(c3_345,1070934944598209040)),(153,(c3_176,1070935910714192400)),(79,(c3_051,1070930414230700820)),(94,(c3_336,1070931650643444240)),(109,(c3_338,1070932750138294800)),(124,(c3_343,1070933849381487120)),(139,(c3_345,1070934944598147600)),(154,(c3_176,1070935910714130960)),(126,(c3_346,1070933849381548560)),(141,(c3_223,1070934944345428560)),(156,(c3_347,1070935975390360080)),(142,(c3_348,1070934944598209040)),(157,(c3_221,1070935769784455250))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_035 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(4,5),(4,6),(4,7)]
  let t : Plan := fin3 0x01245 0x02346 0x03147
  let rows : List (ℕ × (Cert 3 × ℕ)) := []
  ⟨E,close E t (by decide +kernel) 8 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_041 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,7),(0,8),(1,2),(1,3),(1,4),(2,3),(2,6),(3,4),(5,6),(6,7),(6,8)]
  let t : Plan := sw 0 1 4 (fun | 5 => fin3 0x01567 0x02134 0x03268 | 7 => fin3 0x01765 0x02134 0x03268 | 8 => fin3 0x01865 0x02134 0x03267 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(79,(c3_033,1070935962791719440)),(94,(c3_035,1070935967085638160)),(109,(c3_033,1070935971348099600)),(124,(c3_033,1070935975374631440))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_059 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(3,4),(3,7),(4,5),(4,6),(4,7),(4,8)]
  let t : Plan := fin3 0x01345 0x02146 0x03748
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(107,(c3_035,1070935971363828240))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_089 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,8),(0,9),(1,2),(1,3),(1,7),(3,4),(3,5),(4,5),(6,7),(7,8),(7,9)]
  let t : Plan := sw 4 6 0 (fun | 3 => fin3 0x01354 0x02178 0x03679 | 5 => sw 3 0 2 (fun | 5 => fin3 0x01234 0x03178 0x05679 | 8 => fin3 0x01234 0x03179 0x35678 | 9 => fin3 0x01234 0x03178 0x35679 | _ => .finish []) | 7 => fin3 0x01354 0x02178 0x03479 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(62,(c3_041,1070935636374270240)),(77,(c3_041,1070935705093681440)),(94,(c3_047,1070935744018989360)),(109,(c3_059,1070935841744106000)),(124,(c3_047,1070935881455845680)),(139,(c3_047,1070935949906886960)),(95,(c3_047,1070935744018927920)),(110,(c3_059,1070935841475736080)),(125,(c3_047,1070935881455784240)),(140,(c3_047,1070935949906825520))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_034 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(2,3),(2,7),(3,4),(4,5),(4,6),(7,8)]
  let t : Plan := fin3 0x01278 0x02345 0x03146
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(109,(c3_035,1070935971363828240)),(124,(c3_006,1070935975390228740)),(110,(c3_036,1070935971363828240)),(111,(c3_036,1070935971348099600))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_058 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,9),(1,2),(1,3),(1,4),(3,4),(3,7),(4,5),(4,6),(7,8),(8,9)]
  let t : Plan := fin3 0x01345 0x02146 0x03789
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_016,1070935910965850640)),(107,(c3_034,1070935842514809360)),(122,(c3_046,1070935910965850640)),(124,(c3_059,1070935910965850640)),(139,(c3_005,1070935975390221060)),(110,(c3_060,1070935842514809360)),(125,(c3_062,1070935910965850640)),(111,(c3_060,1070935842499080720)),(126,(c3_062,1070935910950122000))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_201 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,8),(1,2),(1,4),(1,5),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(6,7),(7,8)]
  let t : Plan := fin3 0x01452 0x03678 0x12435
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_021,1070935966828802625)),(106,(c3_036,1070935971358528065)),(92,(c3_021,1070935966828802370)),(107,(c3_036,1070935971358527810)),(109,(c3_036,1070935970858149140)),(124,(c3_021,1070935975388139540)),(110,(c3_036,1070935970858148885)),(125,(c3_021,1070935975388135445))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_351 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,8),(1,2),(1,3),(1,4),(2,3),(2,6),(3,4),(3,5),(4,7),(4,8),(5,6),(5,7)]
  let t : Plan := fin3 0x01265 0x02348 0x13574
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(107,(c3_026,1070935971358577970)),(94,(c3_036,1070935966833713940)),(126,(c3_160,1070935975372461600))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_156 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(1,2),(1,3),(1,4),(2,4),(2,6),(3,4),(3,6),(4,5),(5,6),(5,7),(6,7)]
  let t : Plan := fin3 0x01243 0x02675 0x13654
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_148,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 8 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_155 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(1,2),(1,3),(1,4),(2,4),(2,6),(3,4),(3,7),(4,5),(5,6),(5,8),(7,8)]
  let t : Plan := fin3 0x01265 0x02413 0x34587
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_147,1070935975390360080)),(107,(c3_033,1070935971363827730)),(122,(c3_024,1070935975389238530)),(93,(c3_021,1070935966833852435)),(111,(c3_156,1070935971363828240))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_172 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(1,2),(1,3),(1,4),(2,5),(2,7),(3,4),(3,5),(5,6),(5,8),(6,7),(6,8)]
  let t : Plan := fin3 0x01356 0x02143 0x25867
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_147,1070935974602945040)),(108,(c3_029,1070935970201231955)),(94,(c3_036,1070935967085499140)),(109,(c3_156,1070935971363766290)),(124,(c3_160,1070935975324368945))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_350 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,9),(1,2),(1,3),(1,4),(2,3),(2,6),(3,4),(3,5),(5,6),(5,7),(7,8),(8,9)]
  let t : Plan := fin3 0x01432 0x05789 0x12653
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_282,1070935838488011825)),(121,(c3_285,1070935902087559425)),(107,(c3_028,1070935838483027250)),(122,(c3_047,1070935910950121490)),(123,(c3_062,1070935902157546515)),(138,(c3_056,1070935975374488595)),(94,(c3_201,1070935773811003920)),(109,(c3_158,1070935838482896180)),(124,(c3_351,1070935910965850640)),(139,(c3_155,1070935971363766800)),(126,(c3_172,1070935902912786450)),(141,(c3_164,1070935958495630880))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_353 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,8),(1,2),(1,3),(1,4),(2,6),(2,7),(3,4),(3,5),(3,6),(5,6),(5,7),(6,8)]
  let t : Plan := sw 0 1 3 (fun | 4 => fin3 0x01265 0x02753 0x04368 | 5 => fin3 0x01268 0x02753 0x14365 | 8 => fin3 0x01265 0x02753 0x14368 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(109,(c3_160,1070935971264279105)),(124,(c3_160,1070935975323381825)),(127,(c3_153,1070935974530385525))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_352 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,9),(1,2),(1,3),(1,4),(2,6),(2,7),(3,4),(3,5),(3,8),(5,6),(5,7),(8,9)]
  let t : Plan := sw 1 2 3 (fun | 4 => fin3 0x01265 0x02389 0x24357 | 6 => fin3 0x01275 0x02389 0x14356 | 7 => fin3 0x01265 0x02389 0x14357 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(122,(c3_047,1070935910950121490)),(94,(c3_158,1070935769780196675)),(109,(c3_158,1070935838482896195)),(139,(c3_166,1070935975374570000)),(126,(c3_353,1070935910965850640)),(141,(c3_220,1070935971345928290)),(127,(c3_353,1070935910714192400)),(142,(c3_220,1070935967050961010))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_354 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,9),(1,2),(1,3),(1,4),(2,6),(2,7),(3,4),(3,8),(3,9),(5,6),(5,7),(5,8)]
  let t : Plan := sw 1 2 3 (fun | 4 => fin3 0x01265 0x02439 0x23857 | 6 => fin3 0x01432 0x05839 0x12756 | 7 => fin3 0x01432 0x05839 0x12657 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(122,(c3_048,1070935910950121490)),(93,(c3_062,1070935769281995795)),(108,(c3_062,1070935837733037075)),(79,(c3_046,1070935701067006740)),(94,(c3_351,1070935773812048400)),(109,(c3_351,1070935842514747920)),(141,(c3_218,1070935970590953570)),(142,(c3_218,1070935966295986290))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_180 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(1,2),(1,3),(1,4),(2,5),(2,7),(3,4),(3,8),(5,6),(6,7),(6,9),(8,9)]
  let t : Plan := sw 1 5 0 (fun | 3 => fin3 0x02143 0x05276 0x35698 | 4 => fin3 0x02765 0x03896 0x12543 | 6 => fin3 0x02143 0x05276 0x13896 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(136,(c3_149,1070935975390360080)),(122,(c3_041,1070935910965850130)),(137,(c3_023,1070935974601758210)),(78,(c3_056,1070935701051278355)),(108,(c3_056,1070935838488134675)),(79,(c3_155,1070935705093681680)),(94,(c3_034,1070935773811970820)),(109,(c3_155,1070935842499080720)),(139,(c3_166,1070935975390360080)),(125,(c3_172,1070935910965850640)),(127,(c3_172,1070935910431076880))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_355 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,9),(1,2),(1,3),(1,4),(2,6),(2,7),(3,4),(5,6),(5,7),(5,8),(6,8),(6,9)]
  let t : Plan := sw 0 1 3 (fun | 4 => sw 3 5 4 (fun | 6 => fin3 0x01263 0x02754 0x05869 | 7 => fin3 0x01273 0x02654 0x05869 | 8 => fin3 0x01265 0x02754 0x03869 | _ => .finish []) | 5 => fin3 0x01569 0x02143 0x26857 | 9 => fin3 0x01965 0x02143 0x26857 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_280,1070935910446805025)),(78,(c3_062,1070935701067006995)),(93,(c3_062,1070935769281995795)),(108,(c3_172,1070935838488277010)),(123,(c3_353,1070935910965850640)),(138,(c3_172,1070935975374631440)),(79,(c3_062,1070935701067006740)),(94,(c3_062,1070935769281995540)),(109,(c3_172,1070935838488215570)),(124,(c3_353,1070935910965789200)),(139,(c3_172,1070935975374570000)),(142,(c3_222,1070935962772771440))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_349 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,10),(1,2),(1,3),(1,4),(2,6),(2,7),(3,4),(5,6),(5,7),(5,8),(8,9),(9,10)]
  let t : Plan := sw 3 6 1 (fun | 2 => fin3 0x01432 0x0589a 0x12756 | 4 => fin3 0x01462 0x0589a 0x12756 | 5 => sw 2 5 1 (fun | 3 => fin3 0x01432 0x0589a 0x15726 | 6 => fin3 0x01572 0x0589a 0x14356 | 8 => fin3 0x01435 0x0289a 0x15726 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_295,1070933784957038625)),(136,(c3_290,1070934802575931905)),(122,(c3_076,1070933784955916370)),(137,(c3_089,1070934802326297090)),(78,(c3_058,1070930414230701075)),(93,(c3_350,1070931650643505680)),(108,(c3_350,1070932750138356240)),(123,(c3_352,1070933849381548560)),(138,(c3_354,1070934944598209040)),(153,(c3_180,1070935910950122000)),(79,(c3_058,1070930414230700820)),(94,(c3_350,1070931650643444240)),(109,(c3_350,1070932750138294800)),(124,(c3_352,1070933849381487120)),(139,(c3_354,1070934944598147600)),(154,(c3_180,1070935910950060560)),(141,(c3_355,1070934944598209040)),(156,(c3_221,1070935842496909410)),(142,(c3_355,1070934944346550800)),(157,(c3_221,1070935773777432690))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_039 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(1,3),(1,4),(2,3),(2,8),(3,4),(4,8),(5,6),(6,7)]
  let t : Plan := sw 0 6 1 (fun | 2 => fin3 0x03265 0x04167 0x12843 | 3 => fin3 0x02165 0x04367 0x13284 | 4 => fin3 0x02165 0x03467 0x13284 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_007,1070935967085638160)),(92,(c3_006,1070935967085637890)),(93,(c3_007,1070935967085630000)),(94,(c3_006,1070935967085506820)),(125,(c3_021,1070935975390298640)),(126,(c3_033,1070935975374631440)),(127,(c3_021,1070935974855524880))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_066 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(1,3),(1,4),(3,4),(3,8),(4,9),(5,6),(6,7),(8,9)]
  let t : Plan := sw 6 8 3 (fun | 5 => fin3 0x01367 0x02143 0x04985 | 7 => fin3 0x01365 0x02143 0x04987 | 9 => fin3 0x01365 0x02143 0x04967 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_012,1070935773812109840)),(92,(c3_025,1070935773812109840)),(122,(c3_039,1070935910965850640)),(137,(c3_039,1070935975390298640)),(93,(c3_005,1070935769785439235)),(94,(c3_005,1070935773811970820)),(125,(c3_056,1070935902094897680)),(140,(c3_056,1070935970813264400)),(126,(c3_054,1070935902896996880)),(141,(c3_054,1070935971348099600)),(127,(c3_056,1070935893538517520)),(142,(c3_056,1070935962256884240))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_204 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(1,2),(1,4),(1,6),(2,4),(2,6),(3,4),(3,5),(3,7),(4,5),(5,8),(7,8)]
  let t : Plan := sw 0 3 1 (fun | 2 => fin3 0x03785 0x12354 0x13426 | 4 => fin3 0x02614 0x03785 0x12453 | 7 => fin3 0x02145 0x03587 0x13426 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_024,1070935971362845185)),(121,(c3_024,1070935975389254145)),(107,(c3_024,1070935971362844930)),(122,(c3_024,1070935975389253890)),(93,(c3_021,1070935966833852435)),(95,(c3_021,1070935967083413525)),(111,(c3_203,1070935971330011670)),(126,(c3_203,1070935975354454550))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_163 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,8),(1,2),(1,3),(1,4),(2,5),(2,7),(3,4),(3,5),(4,5),(4,8),(5,6),(6,7)]
  let t : Plan := sw 0 2 3 (fun | 5 => fin3 0x01345 0x02148 0x23567 | 7 => fin3 0x01348 0x02567 0x12354 | 8 => fin3 0x01452 0x12843 0x23567 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_024,1070935967085638160)),(91,(c3_026,1070935967080395345)),(108,(c3_026,1070935971362510115)),(109,(c3_024,1070935971361461540)),(126,(c3_160,1070935975324368945)),(127,(c3_160,1070935975138701840))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_216 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,4),(1,7),(2,3),(2,8),(3,4),(3,5),(4,5),(4,6),(6,7),(8,9)]
  let t : Plan := sw 0 7 2 (fun | 3 => fin3 0x01289 0x14327 0x35467 | 6 => fin3 0x01289 0x03546 0x14327 | 9 => fin3 0x01453 0x12897 0x23467 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_028,1070935773809029440)),(92,(c3_028,1070935769780400450)),(108,(c3_025,1070935838488134675)),(124,(c3_060,1070935898126820660)),(139,(c3_060,1070935966829643060)),(110,(c3_204,1070935838485054785)),(125,(c3_163,1070935910964867360)),(140,(c3_163,1070935975389376770)),(126,(c3_217,1070935910965850640)),(141,(c3_217,1070935975390359570)),(127,(c3_218,1070935910965850640)),(142,(c3_218,1070935975390359570))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_165 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,8),(1,2),(1,3),(1,4),(2,5),(2,7),(3,4),(3,6),(4,6),(4,8),(5,6),(6,7)]
  let t : Plan := fin3 0x01348 0x02563 0x12764
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(125,(c3_159,1070935975389238530)),(127,(c3_159,1070935974852368130))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_219 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,6),(1,7),(2,3),(2,8),(3,4),(3,5),(4,5),(4,6),(4,7),(8,9)]
  let t : Plan := sw 0 1 3 (fun | 6 => fin3 0x01289 0x02346 0x13547 | 7 => fin3 0x01289 0x02347 0x13546 | 9 => fin3 0x01982 0x12346 0x13547 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_025,1070935701067007025)),(124,(c3_064,1070935910882747700)),(139,(c3_064,1070935975307380020)),(125,(c3_165,1070935910933410080)),(140,(c3_165,1070935975357919490)),(126,(c3_220,1070935910965850640)),(141,(c3_220,1070935975390359570)),(127,(c3_220,1070935910714192400)),(142,(c3_220,1070935975138701330))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_162 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,3),(1,4),(2,5),(2,7),(3,4),(3,8),(4,8),(4,9),(5,6),(6,7)]
  let t : Plan := sw 6 8 3 (fun | 4 => fin3 0x01349 0x02563 0x12764 | 5 => fin3 0x01349 0x02763 0x12584 | 7 => fin3 0x01349 0x02563 0x12784 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_023,1070935773812109840)),(91,(c3_048,1070935773460054065)),(122,(c3_039,1070935910965850130)),(78,(c3_045,1070935701051278355)),(93,(c3_046,1070935769785435155)),(108,(c3_045,1070935838488134675)),(79,(c3_060,1070935691969435700)),(94,(c3_064,1070935773459519540)),(109,(c3_060,1070935828871518260)),(125,(c3_163,1070935910965850640)),(140,(c3_164,1070935975390360080)),(126,(c3_165,1070935910965850640)),(141,(c3_166,1070935975390360080)),(127,(c3_163,1070935910431076880)),(142,(c3_164,1070935974855586320))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_215 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,10),(1,2),(1,6),(1,8),(2,3),(2,9),(3,4),(3,5),(4,5),(6,7),(7,8),(9,10)]
  let t : Plan := sw 0 1 3 (fun | 6 => sw 4 10 3 (fun | 0 => fin3 0x01876 0x02354 0x129a3 | 5 => fin3 0x01876 0x0213a 0x235a9 | 9 => fin3 0x01876 0x0213a 0x23549 | _ => .finish []) | 8 => sw 4 10 3 (fun | 0 => fin3 0x01678 0x02354 0x129a3 | 5 => fin3 0x01678 0x0213a 0x235a9 | 9 => fin3 0x01678 0x0213a 0x23549 | _ => .finish []) | 10 => sw 4 7 3 (fun | 5 => fin3 0x01a92 0x12376 0x13578 | 6 => fin3 0x01a92 0x12378 0x13546 | 8 => fin3 0x01a92 0x12376 0x13548 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(105,(c3_076,1070932750138356240)),(61,(c3_066,1070929387196646705)),(76,(c3_066,1070930486708274225)),(107,(c3_076,1070932685713846290)),(93,(c3_110,1070931585963984195)),(108,(c3_121,1070932685710492995)),(123,(c3_110,1070933784953685315)),(94,(c3_216,1070931650643505680)),(109,(c3_219,1070932750138356240)),(124,(c3_216,1070933849129890320)),(139,(c3_162,1070934931999568160)),(154,(c3_162,1070935962791719170)),(95,(c3_216,1070931650642522640)),(110,(c3_219,1070932750137373200)),(125,(c3_216,1070933849128907280)),(140,(c3_162,1070934927704666400)),(155,(c3_162,1070935958496817410)),(141,(c3_221,1070934944598209040)),(156,(c3_221,1070935975390359570)),(142,(c3_223,1070934944598209040)),(157,(c3_223,1070935975390359570)),(143,(c3_221,1070934936041828880)),(158,(c3_221,1070935966833979410))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_037 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,7),(0,8),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(4,8),(5,6),(6,7)]
  let t : Plan := sw 1 5 2 (fun | 3 => fin3 0x01423 0x02567 0x05348 | 4 => fin3 0x01345 0x02567 0x03248 | 6 => fin3 0x01425 0x02348 0x03167 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_006,1070935967085638160)),(92,(c3_006,1070935967085637920)),(93,(c3_006,1070935967085633840)),(79,(c3_019,1070935962508534800)),(94,(c3_035,1070935967085638160)),(109,(c3_019,1070935970561598480)),(126,(c3_038,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_169 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,5),(2,7),(3,4),(3,5),(4,7),(5,6),(5,7),(6,7)]
  let t : Plan := sw 0 2 3 (fun | 4 => fin3 0x01342 0x12574 0x23567 | 5 => fin3 0x01234 0x02765 0x13574 | 7 => fin3 0x01234 0x02567 0x13574 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_027,1070935975138701840)),(91,(c3_027,1070935975138701825))]
  ⟨E,close E t (by decide +kernel) 8 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_168 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,5),(2,7),(3,4),(3,5),(4,8),(5,6),(5,8),(6,7)]
  let t : Plan := sw 0 2 3 (fun | 4 => fin3 0x01342 0x12584 0x23567 | 5 => fin3 0x01234 0x02765 0x13584 | 7 => fin3 0x01234 0x02567 0x13584 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_026,1070935967085638160)),(91,(c3_026,1070935967085638145)),(108,(c3_022,1070935970860319235)),(94,(c3_036,1070935967085499140)),(109,(c3_033,1070935971363754500)),(127,(c3_169,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_170 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,5),(2,7),(3,4),(3,6),(4,8),(5,6),(6,7),(6,8)]
  let t : Plan := sw 0 2 3 (fun | 4 => fin3 0x01432 0x12563 0x24867 | 5 => fin3 0x01234 0x02765 0x13684 | 7 => fin3 0x01234 0x02567 0x13684 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(122,(c3_038,1070935975390298370)),(79,(c3_022,1070935962791518980)),(109,(c3_022,1070935971347899140))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_183 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(4,5),(5,6),(5,8),(6,7),(7,8)]
  let t : Plan := sw 0 5 6 (fun | 1 => fin3 0x02143 0x05876 0x13245 | 2 => fin3 0x01243 0x05876 0x13254 | 3 => fin3 0x01342 0x05876 0x12354 | 4 => fin3 0x01234 0x02413 0x05876 | 8 => sw 1 6 2 (fun | 3 => fin3 0x01423 0x02678 0x05436 | 4 => fin3 0x01345 0x02678 0x03246 | 7 => fin3 0x01426 0x02345 0x03178 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(105,(c3_038,1070935971348099600)),(91,(c3_021,1070935966833917985)),(106,(c3_033,1070935971363827745)),(121,(c3_021,1070935975390298145)),(92,(c3_021,1070935966833917970)),(107,(c3_033,1070935971363827730)),(122,(c3_021,1070935975390298130)),(93,(c3_021,1070935966833852435)),(108,(c3_033,1070935971363823635)),(123,(c3_021,1070935975390232595)),(109,(c3_038,1070935971347837460))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_185 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,7),(1,2),(1,3),(1,4),(2,3),(2,5),(3,4),(5,6),(5,7),(5,8),(6,7),(7,8)]
  let t : Plan := sw 1 6 3 (fun | 0 => fin3 0x02143 0x06587 0x23675 | 2 => fin3 0x01432 0x03657 0x25876 | 4 => sw 0 8 2 (fun | 1 => fin3 0x03467 0x12578 0x23658 | 3 => fin3 0x01257 0x23658 0x34678 | 5 => fin3 0x01257 0x03465 0x23678 | _ => .finish []) | 5 => fin3 0x01587 0x02143 0x23675 | 7 => fin3 0x01432 0x03657 0x12587 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_029,1070935965939823185)),(121,(c3_029,1070935974529626705)),(93,(c3_029,1070935965906268755)),(123,(c3_029,1070935974496072275)),(79,(c3_038,1070935962791457300)),(94,(c3_169,1070935966299063345)),(109,(c3_038,1070935971347968260)),(124,(c3_169,1070935974855443505))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_184 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,3),(1,4),(2,3),(2,5),(3,4),(5,6),(5,8),(5,9),(6,7),(7,8)]
  let t : Plan := sw 1 7 0 (fun | 2 => sw 1 6 7 (fun | 3 => fin3 0x02563 0x07859 0x14327 | 4 => fin3 0x02713 0x07859 0x23465 | 5 => fin3 0x02513 0x07859 0x14327 | _ => .finish []) | 3 => fin3 0x02143 0x07659 0x23785 | 4 => sw 5 1 9 (fun | 3 => fin3 0x02567 0x03219 0x34785 | 6 => fin3 0x02587 0x03219 0x13476 | 8 => fin3 0x02567 0x03219 0x13478 | _ => .finish []) | 6 => fin3 0x02143 0x07859 0x13256 | 8 => fin3 0x02143 0x07659 0x13258 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_040,1070935773560451600)),(105,(c3_041,1070935842499080720)),(120,(c3_040,1070935910965850640)),(91,(c3_056,1070935765192549425)),(106,(c3_054,1070935838488134705)),(121,(c3_056,1070935902094631985)),(107,(c3_042,1070935842499080210)),(93,(c3_056,1070935765192549395)),(108,(c3_054,1070935838488134675)),(123,(c3_056,1070935902094631955)),(79,(c3_037,1070935705093419540)),(94,(c3_168,1070935773560185905)),(109,(c3_170,1070935842498815025)),(124,(c3_168,1070935910965584945)),(139,(c3_183,1070935975390359810)),(142,(c3_185,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_063 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,7),(0,9),(1,2),(1,3),(1,4),(3,4),(3,8),(4,8),(4,9),(5,6),(6,7)]
  let t : Plan := sw 6 8 3 (fun | 4 => fin3 0x01365 0x02143 0x07649 | 5 => fin3 0x01367 0x02143 0x05849 | 7 => fin3 0x01365 0x02143 0x07849 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_011,1070935773812109840)),(92,(c3_023,1070935773812109840)),(122,(c3_037,1070935910965850640)),(93,(c3_044,1070935769785435155)),(79,(c3_052,1070935705093681680)),(94,(c3_059,1070935773812109840)),(109,(c3_052,1070935842499080720)),(125,(c3_060,1070935902157812240)),(126,(c3_064,1070935910965850640)),(141,(c3_065,1070935975390360080)),(127,(c3_060,1070935893569974800))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_202 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,8),(1,2),(1,4),(1,6),(2,4),(2,6),(3,4),(3,5),(3,7),(4,5),(5,7),(5,8)]
  let t : Plan := sw 0 5 1 (fun | 2 => fin3 0x03758 0x12435 0x14526 | 4 => fin3 0x02614 0x03758 0x12435 | 7 => fin3 0x02143 0x07358 0x15426 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_026,1070935971358650945)),(107,(c3_026,1070935971358650690)),(93,(c3_022,1070935966833837075)),(95,(c3_036,1070935966831617045)),(111,(c3_203,1070935971363828240)),(126,(c3_169,1070935974868288545))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_237 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,7),(1,2),(1,4),(1,7),(3,4),(3,5),(3,6),(4,5),(4,6),(6,7),(6,8),(7,8)]
  let t : Plan := sw 0 5 1 (fun | 2 => fin3 0x03687 0x12534 0x15467 | 4 => fin3 0x02143 0x04687 0x15367 | 7 => fin3 0x02143 0x15367 0x45786 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(77,(c3_153,1070935962791719200)),(92,(c3_029,1070935967081513010)),(122,(c3_169,1070935974565971570)),(110,(c3_029,1070935971362640645)),(125,(c3_169,1070935973707396965))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_248 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,6),(1,8),(3,4),(3,5),(3,6),(4,5),(4,9),(6,7),(6,9),(7,8)]
  let t : Plan := sw 3 7 0 (fun | 4 => fin3 0x01674 0x02187 0x35496 | 5 => fin3 0x01634 0x02187 0x45769 | 8 => fin3 0x01834 0x02167 0x35496 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(105,(c3_048,1070935842427848240)),(76,(c3_056,1070935700516647425)),(77,(c3_168,1070935705093681440)),(107,(c3_202,1070935841741746710)),(137,(c3_164,1070935962791657730)),(123,(c3_085,1070935910962496835)),(109,(c3_087,1070935842511455540)),(124,(c3_047,1070935894324810500)),(110,(c3_220,1070935842511455060)),(125,(c3_217,1070935910962496340)),(143,(c3_237,1070935947659994435))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_249 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,6),(1,8),(3,4),(3,5),(3,7),(4,5),(4,9),(6,7),(7,8),(7,9)]
  let t : Plan := sw 4 7 0 (fun | 5 => fin3 0x01673 0x02187 0x34975 | 6 => fin3 0x01643 0x02187 0x35497 | 8 => fin3 0x01843 0x02167 0x35497 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_054,1070935701051359745)),(136,(c3_065,1070935962791657985)),(77,(c3_170,1070935705093681440)),(107,(c3_023,1070935841744105730)),(137,(c3_166,1070935962791657730)),(94,(c3_030,1070935773780513540)),(124,(c3_030,1070935910682596100)),(95,(c3_218,1070935773557097300)),(125,(c3_218,1070935910962496340))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_187 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,3),(1,4),(2,5),(2,9),(3,4),(3,5),(5,6),(5,8),(6,7),(7,8)]
  let t : Plan := sw 4 6 1 (fun | 3 => fin3 0x01652 0x03129 0x35876 | 5 => sw 9 8 2 (fun | 0 => fin3 0x01352 0x03458 0x12876 | 5 => fin3 0x01352 0x03459 0x12876 | 7 => fin3 0x01679 0x02543 0x12853 | _ => .finish []) | 7 => fin3 0x01652 0x03129 0x34785 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_028,1070935765255729680)),(105,(c3_047,1070935842499080720)),(120,(c3_028,1070935902157812240)),(91,(c3_028,1070935765172167425)),(106,(c3_047,1070935821024568065)),(121,(c3_028,1070935902074249985)),(107,(c3_065,1070935821024172290)),(108,(c3_065,1070935842498937875)),(94,(c3_164,1070935773560308755)),(109,(c3_166,1070935842498937875)),(124,(c3_164,1070935910965707795)),(139,(c3_183,1070935975390298370)),(141,(c3_164,1070935958243972610)),(142,(c3_166,1070935958463125250)),(143,(c3_164,1070935958210418690))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_261 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,8),(1,2),(1,3),(1,6),(3,4),(3,5),(4,5),(6,7),(6,8),(6,9),(7,8),(8,9)]
  let t : Plan := sw 0 6 2 (fun | 3 => sw 4 7 6 (fun | 3 => fin3 0x01268 0x13546 0x36987 | 5 => fin3 0x01698 0x12643 0x35786 | 8 => fin3 0x01268 0x13546 0x34896 | _ => .finish []) | 7 => sw 4 9 3 (fun | 5 => fin3 0x01268 0x03987 0x13596 | 6 => fin3 0x01268 0x03987 0x13546 | 8 => fin3 0x01687 0x03548 0x12693 | _ => .finish []) | 9 => sw 4 7 3 (fun | 5 => fin3 0x01268 0x03789 0x13576 | 6 => fin3 0x01268 0x03789 0x13546 | 8 => fin3 0x01689 0x03548 0x12673 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(62,(c3_185,1070935636374270240)),(77,(c3_185,1070935705093681440)),(107,(c3_222,1070935838488277280)),(137,(c3_222,1070935975390359840)),(108,(c3_115,1070935842511455555)),(138,(c3_115,1070935971360474435)),(94,(c3_065,1070935744034379060)),(109,(c3_237,1070935823963554320)),(124,(c3_065,1070935881439839540)),(139,(c3_237,1070935961400410640)),(95,(c3_065,1070935744034378805)),(110,(c3_237,1070935819685364240)),(125,(c3_065,1070935881439839285)),(140,(c3_237,1070935957122220560))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_260 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,10),(1,2),(1,3),(1,6),(3,4),(3,5),(4,5),(6,7),(6,9),(6,10),(7,8),(8,9)]
  let t : Plan := sw 2 8 0 (fun | 1 => sw 4 7 8 (fun | 3 => fin3 0x01673 0x0896a 0x13548 | 5 => fin3 0x01843 0x0896a 0x13576 | 6 => fin3 0x01643 0x0896a 0x13548 | _ => .finish []) | 7 => sw 4 7 6 (fun | 2 => fin3 0x01243 0x0896a 0x13546 | 3 => fin3 0x01273 0x0896a 0x13546 | 5 => fin3 0x01643 0x0896a 0x12753 | _ => .finish []) | 9 => sw 4 9 6 (fun | 2 => fin3 0x01243 0x0876a 0x13546 | 3 => fin3 0x01293 0x0876a 0x13546 | 5 => fin3 0x01643 0x0876a 0x12953 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(105,(c3_088,1070932746111824400)),(120,(c3_089,1070933849129890320)),(135,(c3_088,1070934944598209040)),(121,(c3_090,1070933849129890305)),(62,(c3_184,1070929451621364000)),(77,(c3_184,1070930551132926240)),(107,(c3_221,1070932746111824160)),(122,(c3_223,1070933849129890080)),(137,(c3_221,1070934944598208800)),(108,(c3_116,1070932612226225475)),(123,(c3_113,1070933784953685315)),(138,(c3_116,1070934802659546435)),(94,(c3_063,1070931620865774900)),(109,(c3_248,1070932746108409155)),(124,(c3_249,1070933849126475075)),(139,(c3_248,1070934944594793795)),(154,(c3_187,1070935498935320880)),(95,(c3_063,1070931620865774645)),(110,(c3_248,1070932746108408915)),(125,(c3_249,1070933849126474835)),(140,(c3_248,1070934944594793555)),(155,(c3_187,1070935498935259440)),(158,(c3_261,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_018 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(2,3),(2,5),(2,6),(2,7),(3,4),(7,8)]
  let t : Plan := fin3 0x01325 0x02143 0x06278
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(79,(c3_019,1070935962791719440)),(94,(c3_019,1070935967085638160)),(109,(c3_006,1070935971363828000)),(124,(c3_006,1070935975390359810))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_017 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,9),(1,2),(1,3),(1,4),(2,5),(2,6),(3,4),(3,7),(7,8),(8,9)]
  let t : Plan := sw 0 4 2 (fun | 5 => fin3 0x01426 0x03789 0x12543 | 6 => fin3 0x01425 0x03789 0x12643 | 9 => fin3 0x01425 0x03126 0x34987 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_014,1070935910965850640)),(107,(c3_018,1070935842514809360)),(122,(c3_011,1070935901621916930)),(79,(c3_020,1070935705093681680)),(94,(c3_020,1070935773812109840)),(124,(c3_023,1070935910965850640)),(139,(c3_025,1070935975390360080)),(110,(c3_028,1070935842514809360)),(125,(c3_030,1070935910965850640)),(111,(c3_028,1070935842499080720)),(126,(c3_030,1070935910950122000))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_031 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,7),(0,9),(1,2),(1,3),(1,4),(2,3),(2,8),(3,4),(5,6),(6,7),(8,9)]
  let t : Plan := sw 1 5 2 (fun | 3 => fin3 0x01432 0x03567 0x05289 | 4 => fin3 0x01345 0x02567 0x03289 | 6 => fin3 0x01432 0x03167 0x05289 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_005,1070935773812109840)),(92,(c3_018,1070935773812109840)),(93,(c3_005,1070935773812101680)),(79,(c3_032,1070935705093681680)),(94,(c3_034,1070935773812109840)),(109,(c3_032,1070935842499080720)),(124,(c3_037,1070935910965850640)),(139,(c3_039,1070935975390360080)),(125,(c3_040,1070935910965850640)),(126,(c3_041,1070935910965850640)),(141,(c3_042,1070935975390360080)),(127,(c3_040,1070935910431076880))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_043 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,7),(0,9),(1,2),(1,3),(1,4),(2,8),(2,9),(3,4),(3,8),(5,6),(6,7)]
  let t : Plan := sw 4 5 0 (fun | 1 => fin3 0x01567 0x02134 0x03829 | 3 => fin3 0x01382 0x03567 0x04129 | 6 => fin3 0x01382 0x03467 0x04129 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_010,1070935773812109840)),(92,(c3_011,1070935768478979330)),(93,(c3_044,1070935773812109840)),(79,(c3_045,1070935705093681680)),(94,(c3_046,1070935773812109840)),(109,(c3_045,1070935842499080720)),(139,(c3_039,1070935975390298640)),(125,(c3_028,1070935902157812240)),(126,(c3_047,1070935910965850640)),(141,(c3_048,1070935975390360080)),(127,(c3_028,1070935893569974800))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_067 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,7),(0,9),(1,2),(1,3),(1,4),(3,4),(3,5),(5,6),(5,8),(6,7),(8,9)]
  let t : Plan := sw 0 1 4 (fun | 5 => fin3 0x01567 0x02134 0x03589 | 7 => fin3 0x01765 0x02134 0x03589 | 9 => fin3 0x01985 0x02134 0x03567 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_005,1070935773808964880)),(121,(c3_005,1070935902154667280)),(92,(c3_028,1070935773812109840)),(122,(c3_028,1070935902157812240)),(94,(c3_060,1070935773812109840)),(109,(c3_056,1070935842499080720)),(124,(c3_060,1070935902157812240)),(139,(c3_056,1070935970813325840)),(141,(c3_068,1070935975390360080)),(127,(c3_068,1070935898634596880))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_069 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,7),(0,9),(1,2),(1,3),(1,4),(3,4),(3,8),(5,6),(5,8),(5,9),(6,7)]
  let t : Plan := fin3 0x01385 0x02143 0x07659
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_010,1070935773808964880)),(92,(c3_030,1070935773812109840)),(122,(c3_040,1070935910965850640)),(93,(c3_050,1070935773812109840)),(79,(c3_052,1070935705093681680)),(94,(c3_062,1070935773812109840)),(109,(c3_057,1070935842499080720)),(139,(c3_056,1070935970813264400)),(127,(c3_068,1070935898603139600))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_070 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,7),(0,9),(1,2),(1,3),(1,4),(3,4),(3,6),(5,6),(6,7),(6,8),(8,9)]
  let t : Plan := fin3 0x01365 0x02143 0x07689
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_016,1070935910177452560)),(92,(c3_018,1070935773812109840)),(122,(c3_047,1070935910965850640)),(79,(c3_053,1070935705093681680)),(109,(c3_053,1070935842499080720)),(124,(c3_064,1070935910965850640)),(139,(c3_054,1070935971348038160))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_071 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,7),(0,9),(1,2),(1,3),(1,4),(3,4),(3,8),(5,6),(6,7),(6,8),(6,9)]
  let t : Plan := sw 0 1 4 (fun | 5 => fin3 0x01567 0x02134 0x03869 | 7 => fin3 0x01765 0x02134 0x03869 | 9 => fin3 0x01965 0x02134 0x03867 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_004,1070935773812109840)),(92,(c3_011,1070935768478979330)),(122,(c3_041,1070935910965850640)),(79,(c3_054,1070935705093681680)),(94,(c3_059,1070935773812109840)),(109,(c3_054,1070935842499080720)),(139,(c3_054,1070935971348099600))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_002 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,7),(0,10),(1,2),(1,3),(1,4),(3,4),(3,8),(5,6),(6,7),(8,9),(9,10)]
  let t : Plan := sw 4 6 1 (fun | 3 => fin3 0x01365 0x02167 0x0389a | 5 => fin3 0x01345 0x02167 0x0389a | 7 => fin3 0x01347 0x02165 0x0389a | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_003,1070931650643505680)),(136,(c3_013,1070934944598209040)),(92,(c3_017,1070931650643505680)),(122,(c3_031,1070933849381548560)),(137,(c3_043,1070934944598209040)),(93,(c3_049,1070931650643505680)),(79,(c3_051,1070930551132926480)),(94,(c3_058,1070931650643505680)),(109,(c3_051,1070932750122627600)),(139,(c3_063,1070934944598209040)),(154,(c3_066,1070935975390360080)),(125,(c3_067,1070933849381548560)),(140,(c3_069,1070934944598209040)),(126,(c3_070,1070933849381548560)),(141,(c3_071,1070934944598209040)),(156,(c3_072,1070935975390360080)),(127,(c3_067,1070933848846774800)),(142,(c3_069,1070934944063435280))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_357 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,9),(1,2),(1,3),(1,4),(3,4),(3,5),(3,6),(3,8),(3,9),(5,7),(5,8),(6,7)]
  let t : Plan := fin3 0x01435 0x02139 0x36758
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_050,1070935765255729680)),(106,(c3_044,1070935812717686865)),(92,(c3_062,1070935769281995795)),(107,(c3_339,1070935842514809360)),(122,(c3_060,1070935898131014675)),(109,(c3_087,1070935838468085315)),(142,(c3_312,1070935967085495315))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_207 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(1,2),(1,4),(1,6),(2,4),(2,6),(3,4),(3,5),(3,7),(4,5),(6,8),(7,8)]
  let t : Plan := sw 0 5 1 (fun | 2 => fin3 0x03786 0x12435 0x14526 | 4 => fin3 0x02614 0x03786 0x12435 | 6 => fin3 0x02143 0x15426 0x35687 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_029,1070935971360751665)),(107,(c3_029,1070935971359703090)),(124,(c3_038,1070935975339778580)),(95,(c3_021,1070935967083413525)),(125,(c3_169,1070935974868288545))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_200 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,4),(1,6),(2,4),(2,6),(3,4),(3,5),(3,7),(4,5),(7,8),(8,9)]
  let t : Plan := sw 0 5 1 (fun | 2 => fin3 0x03789 0x12435 0x14526 | 4 => fin3 0x02614 0x03789 0x12435 | 9 => fin3 0x02143 0x15426 0x35987 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_028,1070935838483100225)),(121,(c3_087,1070935910865126945)),(107,(c3_028,1070935838483099970)),(122,(c3_087,1070935910865126930)),(93,(c3_020,1070935765255586835)),(124,(c3_094,1070935902813033780)),(139,(c3_040,1070935962788700180)),(95,(c3_201,1070935773812109840)),(125,(c3_202,1070935910965850640)),(140,(c3_204,1070935975390360080)),(111,(c3_205,1070935842514809360)),(126,(c3_206,1070935910965850640)),(141,(c3_207,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_358 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,9),(1,2),(1,3),(1,4),(3,4),(3,5),(3,6),(4,8),(4,9),(5,7),(5,8),(6,7)]
  let t : Plan := sw 0 7 1 (fun | 2 => fin3 0x05349 0x12763 0x14857 | 6 => fin3 0x02135 0x06349 0x14857 | 9 => fin3 0x02135 0x14367 0x48579 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_287,1070935772752910160)),(106,(c3_138,1070935838487085845)),(92,(c3_351,1070935773812109840)),(107,(c3_341,1070935842514809360)),(122,(c3_163,1070935910963746080)),(109,(c3_087,1070935838468085300)),(126,(c3_177,1070935881333298275)),(141,(c3_217,1070935975370167140)),(142,(c3_353,1070935975107101460))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_173 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,8),(1,2),(1,3),(1,4),(2,5),(2,7),(3,4),(3,5),(5,6),(5,7),(6,7),(7,8)]
  let t : Plan := sw 0 7 1 (fun | 3 => fin3 0x02578 0x12734 0x13567 | 5 => fin3 0x02143 0x05278 0x13567 | 6 => fin3 0x02143 0x06578 0x13527 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_029,1070935967085638160)),(91,(c3_026,1070935967030256465)),(94,(c3_159,1070935967085638160)),(109,(c3_024,1070935971361461540)),(124,(c3_169,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_171 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,3),(1,4),(2,5),(2,7),(3,4),(3,5),(5,6),(5,8),(6,7),(8,9)]
  let t : Plan := sw 0 7 1 (fun | 3 => fin3 0x02589 0x12734 0x13567 | 6 => fin3 0x02143 0x06589 0x13527 | 9 => fin3 0x02143 0x13527 0x56798 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_028,1070935773812109840)),(91,(c3_137,1070935773812109840)),(121,(c3_146,1070935910178435600)),(108,(c3_055,1070935838488134675)),(94,(c3_158,1070935773812109840)),(109,(c3_155,1070935838488200210)),(124,(c3_163,1070935910965850640)),(139,(c3_168,1070935975390360080)),(141,(c3_172,1070935975390360080)),(127,(c3_173,1070935910965850640)),(142,(c3_166,1070935958463125250))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_360 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,7),(1,2),(1,3),(1,4),(3,4),(3,5),(3,6),(5,6),(5,7),(6,7),(6,8),(7,8)]
  let t : Plan := sw 0 7 1 (fun | 2 => fin3 0x05687 0x12753 0x14367 | 6 => fin3 0x02136 0x05687 0x14357 | 8 => fin3 0x02135 0x07568 0x14367 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_061,1070935974535852545)),(92,(c3_029,1070935967085637650)),(122,(c3_153,1070935974530385525)),(109,(c3_029,1070935971361592580)),(124,(c3_153,1070935973959259235))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_359 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,9),(1,2),(1,3),(1,4),(3,4),(3,5),(3,6),(5,6),(5,7),(6,7),(6,8),(8,9)]
  let t : Plan := sw 0 7 1 (fun | 2 => fin3 0x05689 0x12753 0x14367 | 6 => fin3 0x02136 0x05689 0x14357 | 9 => fin3 0x02135 0x14367 0x56897 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_055,1070935842442535985)),(121,(c3_065,1070935902809056305)),(92,(c3_028,1070935769780327730)),(107,(c3_342,1070935842514809360)),(122,(c3_237,1070935888337438565)),(138,(c3_068,1070935971363685395)),(109,(c3_207,1070935838484923445)),(124,(c3_177,1070935881333298275)),(139,(c3_173,1070935975138558740)),(142,(c3_360,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_361 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,9),(1,2),(1,3),(1,4),(3,4),(3,5),(3,6),(5,7),(5,8),(6,7),(6,8),(6,9)]
  let t : Plan := sw 0 7 1 (fun | 2 => fin3 0x05869 0x12753 0x14367 | 6 => fin3 0x02136 0x05869 0x14357 | 9 => fin3 0x02135 0x14367 0x57968 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_138,1070935838455628565)),(121,(c3_138,1070935902880138005)),(92,(c3_047,1070935773780652050)),(107,(c3_217,1070935842513687120)),(122,(c3_217,1070935910964728400)),(109,(c3_206,1070935838484923445)),(124,(c3_206,1070935902909432885)),(139,(c3_166,1070935949874042435))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_362 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,6),(1,2),(1,3),(1,4),(3,4),(3,5),(3,6),(5,7),(5,8),(6,7),(6,9),(8,9)]
  let t : Plan := fin3 0x01435 0x02136 0x57698
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_137,1070935838422216725)),(121,(c3_285,1070935910965850625)),(136,(c3_285,1070935975374631425)),(107,(c3_205,1070935838487032325)),(122,(c3_217,1070935910964727890)),(137,(c3_217,1070935975372460130)),(109,(c3_205,1070935838484923445)),(124,(c3_217,1070935910962434900)),(139,(c3_217,1070935975370167140))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_363 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,9),(1,2),(1,3),(1,4),(3,4),(3,5),(3,6),(5,7),(5,8),(6,7),(7,8),(7,9)]
  let t : Plan := sw 0 7 1 (fun | 2 => fin3 0x05879 0x12753 0x14367 | 6 => fin3 0x02136 0x05879 0x14357 | 8 => fin3 0x02135 0x08579 0x14367 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_068,1070935769785578000)),(106,(c3_135,1070935837730156565)),(121,(c3_278,1070935881440047185)),(92,(c3_172,1070935769785577490)),(107,(c3_087,1070935837665073410)),(122,(c3_218,1070935910964728400)),(138,(c3_068,1070935975138558995)),(109,(c3_087,1070935838468085300)),(124,(c3_218,1070935898127864915)),(139,(c3_172,1070935975138558740))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_364 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,7),(1,2),(1,3),(1,4),(3,4),(3,5),(3,6),(5,7),(5,8),(6,7),(7,9),(8,9)]
  let t : Plan := sw 0 7 1 (fun | 2 => fin3 0x05897 0x12753 0x14367 | 6 => fin3 0x02136 0x05897 0x14357 | 9 => fin3 0x02135 0x07589 0x14367 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_287,1070935910965707825)),(136,(c3_062,1070935957973594625)),(92,(c3_164,1070935752622413600)),(122,(c3_218,1070935910964727890)),(137,(c3_220,1070935975104024690)),(138,(c3_312,1070935967085495315)),(109,(c3_028,1070935842514666260)),(124,(c3_344,1070935898131137555)),(139,(c3_353,1070935975107101460)),(126,(c3_360,1070935910965850640))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_356 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,10),(1,2),(1,3),(1,4),(3,4),(3,5),(3,6),(5,7),(5,8),(6,7),(8,9),(9,10)]
  let t : Plan := sw 0 7 1 (fun | 2 => fin3 0x0589a 0x12753 0x14367 | 6 => fin3 0x02136 0x0589a 0x14357 | 10 => fin3 0x02135 0x14367 0x57a98 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_310,1070931650643505680)),(106,(c3_136,1070932613235082005)),(121,(c3_286,1070933784956896305)),(136,(c3_333,1070934944598209040)),(92,(c3_350,1070931650643505680)),(107,(c3_338,1070932750138356240)),(122,(c3_216,1070933849380426320)),(137,(c3_248,1070934798557643825)),(138,(c3_357,1070934944598209040)),(153,(c3_067,1070935975138558995)),(109,(c3_200,1070932613232919605)),(124,(c3_343,1070933784956896020)),(139,(c3_358,1070934944598209040)),(154,(c3_171,1070935975138558740)),(126,(c3_359,1070933849381548560)),(141,(c3_361,1070934944598209040)),(156,(c3_362,1070935975390360080)),(142,(c3_363,1070934944598209040)),(157,(c3_364,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_366 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,9),(1,2),(1,3),(1,4),(3,4),(3,6),(3,7),(3,8),(3,9),(5,6),(5,7),(5,8)]
  let t : Plan := sw 2 5 1 (fun | 6 => fin3 0x01362 0x05739 0x14385 | 7 => fin3 0x01365 0x02739 0x14385 | 8 => fin3 0x01365 0x02839 0x14375 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(92,(c3_064,1070935773780386835)),(107,(c3_064,1070935842498814995)),(122,(c3_064,1070935910949856275)),(79,(c3_011,1070935703500625475))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_367 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,9),(1,2),(1,3),(1,4),(3,4),(3,6),(3,7),(4,8),(4,9),(5,6),(5,7),(5,8)]
  let t : Plan := fin3 0x01365 0x02149 0x34857
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(92,(c3_337,1070935773812109840)),(107,(c3_337,1070935842514809360)),(122,(c3_165,1070935910916560160)),(141,(c3_344,1070935970592982035)),(142,(c3_344,1070935966299063315))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_178 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,3),(1,4),(2,5),(2,7),(3,4),(3,6),(5,6),(6,7),(6,8),(8,9)]
  let t : Plan := sw 0 2 3 (fun | 5 => fin3 0x01432 0x05689 0x12763 | 7 => fin3 0x01432 0x07689 0x12563 | 9 => fin3 0x01432 0x12563 0x27689 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_140,1070935901018011920)),(122,(c3_065,1070935889490942210)),(79,(c3_152,1070935705093681680)),(109,(c3_152,1070935842499080720)),(124,(c3_165,1070935910965850640)),(139,(c3_170,1070935975390360080)),(140,(c3_177,1070935975390360080)),(142,(c3_177,1070935974855586320))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_368 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,9),(1,2),(1,3),(1,4),(3,4),(3,6),(3,7),(5,6),(5,7),(5,8),(6,8),(6,9)]
  let t : Plan := sw 2 5 1 (fun | 6 => fin3 0x01362 0x05869 0x14375 | 7 => fin3 0x01372 0x05869 0x14365 | 8 => fin3 0x01365 0x02869 0x14375 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_279,1070935881455775825)),(92,(c3_030,1070935769282261010)),(107,(c3_177,1070935838488277010)),(122,(c3_220,1070935910964728400)),(79,(c3_030,1070935701067006740)),(124,(c3_220,1070935902892594275)),(139,(c3_177,1070935975374488340)),(142,(c3_360,1070935974855586320))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_365 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,10),(1,2),(1,3),(1,4),(3,4),(3,6),(3,7),(5,6),(5,7),(5,8),(8,9),(9,10)]
  let t : Plan := sw 2 5 1 (fun | 6 => fin3 0x01362 0x0589a 0x14375 | 7 => fin3 0x01372 0x0589a 0x14365 | 8 => fin3 0x01365 0x0289a 0x14375 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_297,1070933784956896305)),(136,(c3_334,1070934944598209040)),(92,(c3_336,1070931650643505680)),(107,(c3_336,1070932750138356240)),(122,(c3_219,1070933849380426320)),(137,(c3_249,1070934802332517425)),(123,(c3_311,1070933784956896275)),(138,(c3_366,1070934944598209040)),(153,(c3_070,1070935975374488595)),(79,(c3_017,1070930414230700820)),(124,(c3_352,1070933784956896020)),(139,(c3_367,1070934944598209040)),(154,(c3_178,1070935975374488340)),(141,(c3_368,1070934944598209040)),(156,(c3_364,1070935910446805520)),(142,(c3_368,1070934944346550800)),(157,(c3_364,1070935910431076880))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_369 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,10),(1,2),(1,3),(1,4),(3,4),(3,5),(3,9),(5,6),(5,8),(6,7),(7,8),(9,10)]
  let t : Plan := sw 1 7 6 (fun | 0 => sw 8 3 7 (fun | 1 => fin3 0x02165 0x0739a 0x14358 | 4 => fin3 0x02135 0x0739a 0x14856 | 9 => fin3 0x02137 0x0589a 0x14356 | _ => .finish []) | 2 => fin3 0x0139a 0x02785 0x14356 | 3 => sw 8 0 7 (fun | 1 => fin3 0x02165 0x0739a 0x14358 | 2 => fin3 0x01285 0x0739a 0x14356 | 10 => fin3 0x01437 0x02165 0x358a9 | _ => .finish []) | 4 => fin3 0x0139a 0x02165 0x34785 | 8 => fin3 0x0139a 0x02165 0x14358 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(105,(c3_311,1070932750138356240)),(91,(c3_326,1070931650643505680)),(106,(c3_330,1070932750138356240)),(121,(c3_326,1070933849129890320)),(92,(c3_343,1070931650643505680)),(107,(c3_352,1070932750138356240)),(122,(c3_343,1070933849129890320)),(137,(c3_187,1070934532281729825)),(108,(c3_311,1070932685713703955)),(94,(c3_343,1070931586218853395)),(109,(c3_352,1070932685713703955)),(124,(c3_343,1070933784705238035)),(154,(c3_187,1070935494354350145)),(141,(c3_364,1070934738238309395)),(156,(c3_364,1070935837733302800)),(142,(c3_361,1070934944346550800)),(157,(c3_361,1070935975138558995)),(143,(c3_364,1070934730185245715)),(158,(c3_364,1070935829680239120))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_371 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,9),(1,2),(1,3),(1,4),(3,4),(3,7),(3,9),(5,6),(5,7),(5,8),(6,7),(7,8)]
  let t : Plan := sw 2 5 1 (fun | 6 => fin3 0x01439 0x02675 0x13785 | 7 => fin3 0x01439 0x02765 0x13785 | 8 => fin3 0x01439 0x02875 0x13765 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_085,1070935772674609665)),(121,(c3_085,1070935910111465985)),(92,(c3_177,1070935752534683730)),(107,(c3_048,1070935842499080210)),(122,(c3_177,1070935889973506130)),(79,(c3_048,1070935705093538580)),(94,(c3_177,1070935743894410100)),(124,(c3_177,1070935881333232500)),(141,(c3_360,1070935974871314960)),(143,(c3_360,1070935966283477520))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_370 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,10),(1,2),(1,3),(1,4),(3,4),(3,9),(3,10),(5,6),(5,8),(5,9),(6,7),(7,8)]
  let t : Plan := sw 4 7 1 (fun | 3 => fin3 0x01765 0x0213a 0x37859 | 6 => fin3 0x01785 0x0213a 0x34659 | 8 => fin3 0x01765 0x0213a 0x34859 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(105,(c3_313,1070932750138356240)),(91,(c3_327,1070931650643505680)),(106,(c3_331,1070932750138356240)),(121,(c3_327,1070933849129890320)),(92,(c3_345,1070931650643505680)),(107,(c3_354,1070932750138356240)),(122,(c3_345,1070933849129890320)),(137,(c3_162,1070934927704528160)),(93,(c3_357,1070931650643505680)),(108,(c3_366,1070932750138356240)),(123,(c3_357,1070933849129890320)),(79,(c3_043,1070930486708273940)),(94,(c3_358,1070931650643444240)),(109,(c3_367,1070932750138294800)),(124,(c3_358,1070933849129828880)),(156,(c3_364,1070935901890425360)),(142,(c3_371,1070934944598209040)),(157,(c3_361,1070935975107101715)),(158,(c3_364,1070935764453569040))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_189 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(1,2),(1,3),(1,4),(3,4),(3,5),(5,6),(5,8),(5,9),(6,7),(6,9),(7,8)]
  let t : Plan := fin3 0x01356 0x02143 0x58769
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(120,(c3_068,1070935910965850640)),(106,(c3_087,1070935820993913345)),(121,(c3_087,1070935880804750385)),(136,(c3_146,1070935948835239440)),(77,(c3_040,1070935705093681170)),(107,(c3_177,1070935842499080720)),(122,(c3_172,1070935910965850640)),(137,(c3_164,1070935958243972610)),(108,(c3_068,1070935842498937875)),(94,(c3_040,1070935773560312580)),(109,(c3_172,1070935842498937875)),(124,(c3_177,1070935910965707795)),(139,(c3_164,1070935949906548020))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_190 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,3),(1,4),(3,4),(3,5),(5,6),(5,7),(5,8),(6,7),(7,8),(7,9)]
  let t : Plan := sw 0 7 1 (fun | 2 => sw 4 5 7 (fun | 1 => fin3 0x03179 0x12765 0x34785 | 6 => fin3 0x03179 0x12764 0x34785 | 8 => fin3 0x03179 0x12784 0x34765 | _ => .finish []) | 3 => sw 7 4 5 (fun | 6 => fin3 0x02179 0x13564 0x34587 | 8 => fin3 0x02179 0x13584 0x34567 | 9 => fin3 0x02149 0x13567 0x34587 | _ => .finish []) | 5 => fin3 0x02143 0x05679 0x13587 | 6 => fin3 0x02143 0x06579 0x13587 | 8 => fin3 0x02143 0x08579 0x13567 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_068,1070935769785578000)),(120,(c3_068,1070935898634596880)),(91,(c3_030,1070935743960478545)),(106,(c3_135,1070935821087297555)),(121,(c3_030,1070935881399300945)),(77,(c3_042,1070935705093681170)),(92,(c3_173,1070935773560451600)),(107,(c3_065,1070935821024172290)),(122,(c3_173,1070935910965850640)),(94,(c3_175,1070935773025534995)),(109,(c3_023,1070935840938530100)),(124,(c3_175,1070935910430934035)),(139,(c3_185,1070935974855447555))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_191 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,7),(1,2),(1,3),(1,4),(3,4),(3,5),(5,6),(5,8),(5,9),(6,7),(7,8),(7,9)]
  let t : Plan := sw 0 7 1 (fun | 2 => sw 4 5 1 (fun | 6 => fin3 0x03467 0x12785 0x13597 | 8 => fin3 0x03487 0x12765 0x13597 | 9 => fin3 0x03497 0x12765 0x13587 | _ => .finish []) | 3 => sw 6 4 7 (fun | 1 => fin3 0x02137 0x16587 0x34795 | 3 => fin3 0x02147 0x13587 0x36597 | 5 => fin3 0x02137 0x14587 0x34795 | _ => .finish []) | 6 => fin3 0x02143 0x06587 0x13597 | 8 => fin3 0x02143 0x07658 0x13597 | 9 => fin3 0x02143 0x07659 0x13587 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_140,1070935773560451600)),(121,(c3_140,1070935910965850640)),(136,(c3_140,1070935975390360080)),(77,(c3_041,1070935705093681170)),(92,(c3_166,1070935752575227650)),(122,(c3_166,1070935890012083970)),(137,(c3_166,1070935958463125250)),(94,(c3_166,1070935744018650420)),(109,(c3_041,1070935842498941700)),(124,(c3_166,1070935881455506740)),(139,(c3_166,1070935949906548020))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_188 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,10),(1,2),(1,3),(1,4),(3,4),(3,5),(5,6),(5,8),(5,9),(6,7),(7,8),(9,10)]
  let t : Plan := sw 0 7 6 (fun | 1 => fin3 0x02143 0x0659a 0x13587 | 2 => sw 3 8 0 (fun | 1 => fin3 0x01278 0x0659a 0x14358 | 4 => fin3 0x01278 0x0659a 0x13584 | 7 => fin3 0x01356 0x0859a 0x12734 | _ => .finish []) | 3 => sw 8 2 5 (fun | 0 => fin3 0x01378 0x0659a 0x12534 | 1 => fin3 0x01352 0x0659a 0x14378 | 7 => fin3 0x01352 0x0659a 0x12734 | _ => .finish []) | 8 => fin3 0x01356 0x02143 0x0859a | 10 => fin3 0x01356 0x02143 0x587a9 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_067,1070931650391847440)),(105,(c3_070,1070932750122627600)),(120,(c3_067,1070933849381548560)),(91,(c3_139,1070931650391847440)),(106,(c3_142,1070932750122627600)),(121,(c3_139,1070933849381548560)),(136,(c3_145,1070934541157401875)),(77,(c3_031,1070930486708416530)),(92,(c3_171,1070931650391847440)),(107,(c3_178,1070932750122627600)),(122,(c3_171,1070933849381548560)),(137,(c3_187,1070934944598209040)),(108,(c3_072,1070932685697975315)),(94,(c3_176,1070931585967195155)),(109,(c3_180,1070932685697975315)),(124,(c3_176,1070933784956896275)),(139,(c3_162,1070934919114396980)),(154,(c3_184,1070935975390221060)),(156,(c3_189,1070935975390360080)),(142,(c3_190,1070934944598209040)),(157,(c3_191,1070935975390360080)),(158,(c3_189,1070935966833979920))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_373 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,8),(1,2),(1,3),(1,4),(3,4),(5,6),(5,8),(5,9),(6,7),(6,8),(6,9),(7,8)]
  let t : Plan := sw 3 6 1 (fun | 4 => fin3 0x01465 0x02168 0x58769 | 5 => fin3 0x01435 0x02168 0x58769 | 7 => sw 9 4 6 (fun | 1 => fin3 0x01658 0x02195 0x34687 | 3 => fin3 0x01465 0x02168 0x37859 | 5 => fin3 0x01458 0x02165 0x34687 | _ => .finish []) | 8 => fin3 0x01438 0x02165 0x58769 | 9 => sw 7 4 6 (fun | 1 => fin3 0x01685 0x02178 0x34659 | 3 => fin3 0x01465 0x02168 0x37859 | 8 => fin3 0x01465 0x02168 0x34859 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_273,1070935765507387905)),(106,(c3_107,1070935840803808305)),(136,(c3_107,1070935969655776305)),(92,(c3_077,1070935765506265170)),(107,(c3_222,1070935825602253440)),(137,(c3_222,1070935975389237840)),(78,(c3_068,1070935696757359635)),(93,(c3_312,1070935765507245075)),(108,(c3_360,1070935841712648720)),(123,(c3_068,1070935910965707795)),(138,(c3_360,1070935971363828240)),(79,(c3_068,1070935696757359380)),(94,(c3_312,1070935765507244820)),(109,(c3_360,1070935841712587280)),(124,(c3_068,1070935910965707540)),(139,(c3_360,1070935971363766800))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_372 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,10),(1,2),(1,3),(1,4),(3,4),(5,6),(5,8),(5,9),(6,7),(6,9),(6,10),(7,8)]
  let t : Plan := sw 3 10 0 (fun | 1 => fin3 0x01a65 0x02143 0x58769 | 4 => sw 1 10 0 (fun | 2 => fin3 0x02a65 0x0314a 0x58769 | 3 => fin3 0x0214a 0x03a65 0x58769 | 6 => fin3 0x0214a 0x03165 0x58769 | _ => .finish []) | 6 => fin3 0x01365 0x02143 0x58769 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(105,(c3_314,1070932750138356240)),(91,(c3_272,1070931440637851985)),(106,(c3_122,1070932204581119025)),(121,(c3_292,1070933643021791745)),(136,(c3_277,1070934403466932305)),(92,(c3_088,1070931573299419650)),(107,(c3_355,1070932750138356240)),(122,(c3_348,1070933849129890320)),(137,(c3_221,1070934944597086800)),(78,(c3_069,1070930486708274195)),(93,(c3_357,1070931650643505680)),(108,(c3_368,1070932750138356240)),(123,(c3_363,1070933849129890320)),(138,(c3_364,1070934738238309395)),(153,(c3_189,1070935971348099600)),(79,(c3_069,1070930486708273940)),(94,(c3_357,1070931650643444240)),(109,(c3_368,1070932750138294800)),(124,(c3_363,1070933849129828880)),(139,(c3_364,1070934738238309140)),(154,(c3_189,1070935971348038160)),(158,(c3_373,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_374 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,6),(1,2),(1,3),(1,4),(3,4),(5,6),(5,8),(5,9),(6,7),(6,10),(7,8),(9,10)]
  let t : Plan := sw 3 7 1 (fun | 4 => sw 0 5 1 (fun | 2 => fin3 0x059a6 0x12567 0x14785 | 8 => fin3 0x02178 0x059a6 0x14765 | 9 => fin3 0x02176 0x056a9 0x14785 | _ => .finish []) | 6 => sw 5 8 7 (fun | 0 => sw 2 10 6 (fun | 0 => fin3 0x01436 0x0859a 0x12657 | 1 => fin3 0x01436 0x02658 0x1759a | 9 => fin3 0x01436 0x02658 0x12957 | _ => .finish []) | 6 => fin3 0x01436 0x02175 0x586a9 | 9 => fin3 0x01436 0x02175 0x56a98 | _ => .finish []) | 8 => sw 10 4 6 (fun | 1 => fin3 0x01a95 0x02176 0x34658 | 3 => fin3 0x01465 0x02176 0x3859a | 9 => fin3 0x01465 0x02176 0x34958 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_300,1070932617247076865)),(121,(c3_300,1070933644028424705)),(136,(c3_300,1070934944598209025)),(151,(c3_300,1070935971348099585)),(107,(c3_221,1070932617244905570)),(122,(c3_221,1070933644027301970)),(137,(c3_221,1070934944597086290)),(152,(c3_221,1070935971345928290)),(78,(c3_067,1070930486708274195)),(93,(c3_067,1070931650391704595)),(108,(c3_364,1070932684943143440)),(123,(c3_364,1070933849129890320)),(138,(c3_364,1070934738238452240)),(153,(c3_364,1070935901890425360)),(79,(c3_067,1070930486708273940)),(94,(c3_067,1070931650391704340)),(109,(c3_364,1070932684943082000)),(124,(c3_364,1070933849129828880)),(139,(c3_364,1070934738238390800)),(154,(c3_364,1070935901890363920)),(142,(c3_373,1070934799391404560)),(158,(c3_373,1070935966833979920))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_375 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,10),(1,2),(1,3),(1,4),(3,4),(5,6),(5,7),(5,8),(6,7),(7,8),(7,9),(9,10)]
  let t : Plan := sw 3 9 1 (fun | 4 => sw 2 5 1 (fun | 6 => fin3 0x0149a 0x02675 0x15879 | 7 => fin3 0x0149a 0x02765 0x15879 | 8 => fin3 0x0149a 0x02875 0x15679 | _ => .finish []) | 7 => sw 7 4 5 (fun | 1 => fin3 0x01765 0x0219a 0x34587 | 6 => fin3 0x01465 0x0219a 0x34587 | 8 => fin3 0x01485 0x0219a 0x34567 | _ => .finish []) | 10 => sw 5 2 7 (fun | 1 => fin3 0x0143a 0x02765 0x15879 | 6 => fin3 0x0143a 0x02785 0x12679 | 8 => fin3 0x0143a 0x02765 0x12879 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_114,1070931648918680625)),(106,(c3_272,1070932685713846785)),(121,(c3_114,1070933847939839025)),(136,(c3_124,1070934813804164145)),(92,(c3_346,1070931650643505680)),(107,(c3_076,1070932685712724050)),(122,(c3_346,1070933849129890320)),(137,(c3_261,1070934794021575200)),(78,(c3_072,1070930486708274195)),(93,(c3_359,1070931650643505680)),(108,(c3_311,1070932685713703955)),(123,(c3_359,1070933849129890320)),(138,(c3_371,1070934944598209040)),(153,(c3_190,1070935975390217235)),(79,(c3_072,1070930486708273940)),(94,(c3_359,1070931650643444240)),(109,(c3_311,1070932685713703700)),(124,(c3_359,1070933849129828880)),(139,(c3_371,1070934944598147600)),(154,(c3_190,1070935975390216980)),(156,(c3_373,1070935898634596880)),(158,(c3_373,1070935769785578000))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_376 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,10),(1,2),(1,3),(1,4),(3,4),(5,6),(5,8),(5,9),(6,7),(7,8),(7,9),(7,10)]
  let t : Plan := sw 3 6 1 (fun | 4 => sw 0 8 1 (fun | 2 => fin3 0x0597a 0x12856 0x14678 | 7 => fin3 0x02167 0x0597a 0x14658 | 10 => fin3 0x02165 0x14678 0x58a79 | _ => .finish []) | 5 => sw 5 2 8 (fun | 1 => fin3 0x01435 0x0287a 0x15976 | 3 => fin3 0x01432 0x0597a 0x12876 | 9 => fin3 0x01435 0x0287a 0x12976 | _ => .finish []) | 7 => sw 5 1 2 (fun | 4 => fin3 0x01652 0x0587a 0x34597 | 8 => fin3 0x01652 0x0597a 0x14378 | 9 => fin3 0x01652 0x0587a 0x14379 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_296,1070931105469968465)),(106,(c3_329,1070932750138356240)),(121,(c3_296,1070933304459669585)),(136,(c3_296,1070934403702861905)),(92,(c3_223,1070931650390725200)),(107,(c3_089,1070932676317485570)),(122,(c3_223,1070933849380426320)),(137,(c3_223,1070934944597086800)),(78,(c3_071,1070930486708274195)),(93,(c3_361,1070931650643505680)),(108,(c3_366,1070932750138356240)),(123,(c3_361,1070933849129890320)),(138,(c3_361,1070934944346550800)),(153,(c3_191,1070935974855586320)),(79,(c3_071,1070930486708273940)),(94,(c3_361,1070931650643444240)),(109,(c3_366,1070932750138294800)),(124,(c3_361,1070933849129828880)),(139,(c3_361,1070934944346489360)),(154,(c3_191,1070935974855524880))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_377 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,7),(1,2),(1,3),(1,4),(3,4),(5,6),(5,8),(5,9),(6,7),(7,8),(7,10),(9,10)]
  let t : Plan := sw 3 6 1 (fun | 4 => fin3 0x01465 0x02167 0x587a9 | 5 => fin3 0x01435 0x02167 0x587a9 | 7 => fin3 0x01437 0x02165 0x587a9 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_291,1070931650643505665)),(121,(c3_291,1070933849129890305)),(136,(c3_290,1070934944346550785)),(151,(c3_290,1070935975107244545)),(92,(c3_347,1070931650643505680)),(122,(c3_347,1070933849129890320)),(137,(c3_223,1070934944597086290)),(152,(c3_223,1070935974852366450)),(78,(c3_070,1070930486708274195)),(93,(c3_362,1070931650643505680)),(108,(c3_070,1070932750122484755)),(123,(c3_362,1070933849129890320)),(138,(c3_361,1070934944346407955)),(153,(c3_361,1070935975107101715)),(79,(c3_070,1070930486708273940)),(94,(c3_362,1070931650643444240)),(109,(c3_070,1070932750122484500)),(124,(c3_362,1070933849129828880)),(139,(c3_361,1070934944346407700)),(154,(c3_361,1070935975107101460))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_323 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,5),(0,11),(1,2),(1,3),(1,4),(3,4),(5,6),(5,8),(5,9),(6,7),(7,8),(9,10),(10,11)]
  let t : Plan := sw 7 11 0 (fun | 6 => sw 3 8 1 (fun | 4 => fin3 0x01485 0x02187 0x56ba9 | 5 => fin3 0x01435 0x02187 0x56ba9 | 7 => fin3 0x01437 0x02185 0x56ba9 | _ => .finish []) | 8 => sw 3 6 1 (fun | 4 => fin3 0x01465 0x02167 0x58ba9 | 5 => fin3 0x01435 0x02167 0x58ba9 | 7 => fin3 0x01437 0x02165 0x58ba9 | _ => .finish []) | 10 => sw 3 6 1 (fun | 4 => fin3 0x01465 0x02167 0x587a9 | 5 => fin3 0x01435 0x02167 0x587a9 | 7 => fin3 0x01437 0x02165 0x587a9 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(105,(c3_309,1070866779440689680)),(91,(c3_324,1070849187271422480)),(106,(c3_328,1070866779440689680)),(121,(c3_324,1070884371106640400)),(136,(c3_299,1070900928457224705)),(151,(c3_332,1070919482715943440)),(92,(c3_335,1070849187271422480)),(107,(c3_349,1070866779440689680)),(122,(c3_335,1070884371106640400)),(137,(c3_215,1070901959248253520)),(152,(c3_260,1070917210391911170)),(78,(c3_002,1070829404652962835)),(93,(c3_356,1070849187271422480)),(108,(c3_365,1070866779440689680)),(123,(c3_356,1070884371106640400)),(138,(c3_369,1070901959249375760)),(153,(c3_370,1070919482715943440)),(168,(c3_188,1070935975390217235)),(79,(c3_002,1070829404652962580)),(94,(c3_356,1070849187271361040)),(109,(c3_365,1070866779440628240)),(124,(c3_356,1070884371106578960)),(139,(c3_369,1070901959249314320)),(154,(c3_370,1070919482715882000)),(169,(c3_188,1070935975390216980)),(156,(c3_372,1070919482715943440)),(171,(c3_374,1070935975390360080)),(142,(c3_375,1070901959249375760)),(157,(c3_376,1070919482715943440)),(172,(c3_377,1070935975390360080)),(158,(c3_372,1070919474159563280)),(173,(c3_374,1070935966833979920))]
  ⟨E,close E t (by decide +kernel) 12 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_106 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,7),(0,8),(1,2),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6),(5,8),(6,7)]
  let t : Plan := sw 1 3 2 (fun | 4 => fin3 0x01453 0x02364 0x07658 | 5 => fin3 0x01543 0x02364 0x07658 | 6 => fin3 0x01643 0x02354 0x07658 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_006,1070935962536002320)),(91,(c3_006,1070935967082562320)),(77,(c3_006,1070935962534953760)),(92,(c3_006,1070935967081513760))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_381 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,8),(1,2),(1,3),(1,6),(2,3),(2,6),(3,4),(3,5),(4,5),(4,7),(4,8),(6,7)]
  let t : Plan := sw 0 8 1 (fun | 2 => fin3 0x06128 0x13548 0x23476 | 4 => fin3 0x02354 0x06218 0x13476 | 6 => fin3 0x02168 0x13548 0x23476 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(75,(c3_022,1070935962789503760)),(95,(c3_022,1070935966832788245))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_380 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,9),(1,2),(1,3),(1,6),(2,3),(2,6),(3,4),(3,5),(4,5),(6,7),(7,8),(8,9)]
  let t : Plan := sw 1 4 0 (fun | 2 => fin3 0x02354 0x06789 0x13426 | 5 => fin3 0x02134 0x06789 0x15326 | 6 => fin3 0x02134 0x06789 0x23546 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(60,(c3_020,1070935636373037840)),(75,(c3_020,1070935705091466000)),(121,(c3_077,1070935902912786945)),(122,(c3_077,1070935902912786690)),(108,(c3_102,1070935838388524355)),(123,(c3_106,1070935910960469315)),(138,(c3_102,1070935975387006275)),(94,(c3_020,1070935765255586580)),(109,(c3_207,1070935842414084630)),(124,(c3_381,1070935910965850640)),(139,(c3_207,1070935971363766800)),(95,(c3_020,1070935765254538005)),(110,(c3_207,1070935842413040150)),(125,(c3_381,1070935910964867600)),(140,(c3_207,1070935971362722320))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_211 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,8),(1,2),(1,6),(1,7),(2,6),(2,7),(3,4),(3,5),(3,6),(4,5),(6,7),(7,8)]
  let t : Plan := sw 4 6 1 (fun | 2 => fin3 0x01278 0x02453 0x14367 | 5 => fin3 0x01278 0x02653 0x14367 | 7 => fin3 0x01453 0x02178 0x26347 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_026,1070935958457099105)),(76,(c3_026,1070935962735289185)),(62,(c3_026,1070935958457095010)),(77,(c3_026,1070935962735285090)),(109,(c3_036,1070935970589713940)),(124,(c3_169,1070935974566387745)),(110,(c3_036,1070935970321278485)),(125,(c3_169,1070935974818045985))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_213 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,7),(1,2),(1,6),(1,7),(2,6),(2,7),(3,4),(3,5),(3,8),(4,5),(6,7),(6,8)]
  let t : Plan := sw 1 4 2 (fun | 0 => sw 0 7 4 (fun | 1 => fin3 0x01627 0x02453 0x34768 | 3 => fin3 0x02617 0x24537 0x34768 | 6 => fin3 0x02716 0x03547 0x24386 | _ => .finish []) | 3 => fin3 0x01627 0x02453 0x13867 | 5 => fin3 0x01672 0x03517 0x24386 | 6 => fin3 0x01762 0x03427 0x35468 | 7 => fin3 0x01627 0x02453 0x34768 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_022,1070935957705285665)),(76,(c3_022,1070935961731817505)),(62,(c3_022,1070935957705285650)),(77,(c3_022,1070935961731817490)),(94,(c3_038,1070935967018283540)),(109,(c3_022,1070935970589859860)),(95,(c3_038,1070935967017234965)),(110,(c3_022,1070935970321424405))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_214 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(1,2),(1,6),(1,7),(2,6),(2,7),(3,4),(3,5),(3,8),(4,5),(6,9),(8,9)]
  let t : Plan := sw 0 4 1 (fun | 2 => sw 1 5 6 (fun | 2 => fin3 0x03426 0x14527 0x35698 | 3 => fin3 0x03896 0x12654 0x13427 | 7 => fin3 0x03426 0x12754 0x35698 | _ => .finish []) | 5 => sw 2 5 7 (fun | 1 => fin3 0x02615 0x03896 0x14357 | 3 => fin3 0x02143 0x05716 0x23896 | 6 => fin3 0x02143 0x05716 0x35698 | _ => .finish []) | 6 => sw 1 5 7 (fun | 2 => fin3 0x02753 0x14526 0x34698 | 3 => fin3 0x02143 0x13896 0x26457 | 6 => fin3 0x02143 0x26457 0x35698 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_055,1070935632310724385)),(76,(c3_055,1070935701013423905)),(121,(c3_077,1070935910965850145)),(62,(c3_055,1070935632310724370)),(77,(c3_055,1070935701013423890)),(122,(c3_077,1070935910965850130)),(108,(c3_102,1070935838484923715)),(94,(c3_040,1070935756915548180)),(109,(c3_207,1070935842514809360)),(139,(c3_185,1070935974298986000)),(95,(c3_040,1070935752620580885)),(110,(c3_207,1070935842513826320)),(140,(c3_185,1070935974283257360)),(127,(c3_211,1070935910596751895)),(142,(c3_213,1070935975138701840))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_382 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,9),(1,2),(1,6),(1,7),(2,6),(2,7),(3,4),(3,5),(3,8),(3,9),(4,5),(6,8)]
  let t : Plan := sw 0 3 4 (fun | 1 => fin3 0x02716 0x04539 0x12683 | 2 => fin3 0x01726 0x04539 0x12386 | 5 => sw 4 6 5 (fun | 1 => fin3 0x01265 0x02714 0x06839 | 2 => fin3 0x01724 0x02165 0x06839 | 8 => fin3 0x01265 0x02716 0x04839 | _ => .finish []) | 6 => sw 1 8 0 (fun | 2 => fin3 0x02638 0x04539 0x16827 | 3 => fin3 0x02168 0x04539 0x13627 | 7 => fin3 0x02168 0x04539 0x26387 | _ => .finish []) | 8 => fin3 0x01268 0x02716 0x04539 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(60,(c3_042,1070935632279709200)),(75,(c3_042,1070935700998137360)),(46,(c3_273,1070935563070425345)),(61,(c3_057,1070935619397879585)),(76,(c3_057,1070935683822389025)),(47,(c3_273,1070935563069376770)),(62,(c3_057,1070935619397879570)),(77,(c3_057,1070935683822389010)),(108,(c3_106,1070935842509428035)),(94,(c3_042,1070935773745192980)),(109,(c3_381,1070935842514747920)),(95,(c3_042,1070935773744144405)),(110,(c3_381,1070935842513703440)),(127,(c3_213,1070935910596751895)),(142,(c3_213,1070935974048182535))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_383 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,9),(1,2),(1,6),(1,7),(2,6),(2,7),(3,4),(3,5),(4,5),(6,7),(7,8),(8,9)]
  let t : Plan := sw 1 3 0 (fun | 2 => sw 4 1 3 (fun | 5 => fin3 0x02613 0x06789 0x15327 | 6 => fin3 0x02713 0x06789 0x23546 | 7 => fin3 0x02613 0x06789 0x23547 | _ => .finish []) | 4 => sw 2 3 7 (fun | 1 => fin3 0x02613 0x06789 0x14537 | 5 => fin3 0x02173 0x06789 0x14526 | 6 => fin3 0x02163 0x06789 0x14537 | _ => .finish []) | 5 => sw 2 3 7 (fun | 1 => fin3 0x02613 0x06789 0x15437 | 4 => fin3 0x02173 0x06789 0x15426 | 6 => fin3 0x02163 0x06789 0x15437 | _ => .finish []) | 6 => sw 4 1 3 (fun | 2 => fin3 0x02453 0x06789 0x13627 | 5 => fin3 0x02153 0x06789 0x13627 | 7 => fin3 0x02789 0x03126 0x35476 | _ => .finish []) | 7 => sw 4 1 2 (fun | 3 => fin3 0x02453 0x06789 0x13726 | 5 => fin3 0x02789 0x03426 0x15376 | 6 => fin3 0x02453 0x06789 0x26437 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_102,1070935567654589760)),(60,(c3_102,1070935636374066480)),(75,(c3_102,1070935705093542960)),(46,(c3_104,1070935563628053825)),(61,(c3_104,1070935632347530545)),(76,(c3_104,1070935701067007025)),(47,(c3_104,1070935563627988290)),(62,(c3_104,1070935632347465010)),(77,(c3_104,1070935701066941490)),(93,(c3_104,1070935769782224195)),(108,(c3_102,1070935838388524355)),(123,(c3_213,1070935910596751895)),(138,(c3_213,1070935975138701840)),(94,(c3_104,1070935769782224180)),(109,(c3_102,1070935838388524340)),(124,(c3_213,1070935910596690455)),(139,(c3_213,1070935975138640400)),(95,(c3_104,1070935769782223925)),(110,(c3_102,1070935838388524085)),(125,(c3_213,1070935910595645975)),(140,(c3_213,1070935975137595920))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_384 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,9),(1,2),(1,6),(1,7),(2,6),(2,7),(3,4),(3,5),(4,5),(6,8),(7,8),(7,9)]
  let t : Plan := sw 3 8 4 (fun | 5 => sw 4 6 1 (fun | 0 => fin3 0x01279 0x02684 0x14587 | 2 => fin3 0x01279 0x02486 0x14587 | 5 => fin3 0x01486 0x02179 0x26587 | _ => .finish []) | 6 => sw 6 5 1 (fun | 0 => fin3 0x01279 0x02635 0x15487 | 2 => fin3 0x01279 0x02536 0x15487 | 4 => fin3 0x01536 0x02179 0x26487 | _ => .finish []) | 7 => sw 6 4 1 (fun | 0 => fin3 0x01279 0x02684 0x14537 | 2 => fin3 0x01279 0x02486 0x14537 | 5 => fin3 0x01486 0x02179 0x26537 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_103,1070935567650350400)),(60,(c3_103,1070935636369827120)),(75,(c3_103,1070935705089303600)),(46,(c3_111,1070935563124614465)),(61,(c3_111,1070935631844091185)),(76,(c3_111,1070935700563567665)),(47,(c3_111,1070935563124610370)),(62,(c3_111,1070935631844087090)),(77,(c3_111,1070935700563563570)),(93,(c3_103,1070935769782224195)),(108,(c3_106,1070935842509428035)),(123,(c3_211,1070935909086802455)),(138,(c3_211,1070935975021261335)),(94,(c3_103,1070935769782224180)),(109,(c3_106,1070935842509428020)),(124,(c3_211,1070935909086741015)),(139,(c3_211,1070935975021199895)),(95,(c3_103,1070935769782223925)),(110,(c3_106,1070935842509427765)),(125,(c3_211,1070935909085696535)),(140,(c3_211,1070935975020155415))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_379 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,10),(1,2),(1,6),(1,7),(2,6),(2,7),(3,4),(3,5),(4,5),(6,8),(8,9),(9,10)]
  let t : Plan := sw 3 7 1 (fun | 2 => sw 1 4 0 (fun | 2 => fin3 0x02354 0x0689a 0x13426 | 5 => fin3 0x02134 0x0689a 0x15326 | 6 => fin3 0x02134 0x0689a 0x23546 | _ => .finish []) | 4 => sw 1 5 0 (fun | 2 => fin3 0x02745 0x0689a 0x13526 | 4 => fin3 0x02135 0x0689a 0x14726 | 6 => fin3 0x02135 0x0689a 0x26547 | _ => .finish []) | 5 => sw 1 4 0 (fun | 2 => fin3 0x02754 0x0689a 0x13426 | 5 => fin3 0x02134 0x0689a 0x15726 | 6 => fin3 0x02134 0x0689a 0x26457 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_101,1070928352105293120)),(60,(c3_101,1070929451616920880)),(75,(c3_101,1070930551128548400)),(46,(c3_325,1070928352109740560)),(61,(c3_325,1070929451621364240)),(76,(c3_325,1070930551132926480)),(136,(c3_316,1070934802528745985)),(47,(c3_325,1070928352109740320)),(62,(c3_325,1070929451621364000)),(77,(c3_325,1070930551132926240)),(137,(c3_316,1070934802511968770)),(93,(c3_101,1070931513738069315)),(108,(c3_380,1070932750138356240)),(123,(c3_214,1070933849280885270)),(138,(c3_382,1070934944598209040)),(153,(c3_214,1070935910965850640)),(94,(c3_101,1070931513738069300)),(109,(c3_380,1070932750138294800)),(124,(c3_214,1070933849280823830)),(139,(c3_382,1070934944598147600)),(154,(c3_214,1070935910965789200)),(95,(c3_101,1070931513738069045)),(110,(c3_380,1070932750137250320)),(125,(c3_214,1070933849279779350)),(140,(c3_382,1070934944597103120)),(155,(c3_214,1070935910964744720)),(127,(c3_383,1070933849381548560)),(142,(c3_384,1070934944598209040)),(157,(c3_383,1070935910898741510))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_228 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,7),(1,2),(1,4),(1,7),(2,7),(2,8),(3,4),(3,5),(3,8),(4,5),(4,6),(6,7)]
  let t : Plan := sw 0 4 2 (fun | 5 => fin3 0x01435 0x03827 0x12467 | 6 => fin3 0x01276 0x03417 0x24538 | 7 => fin3 0x01453 0x12467 0x27438 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(77,(c3_026,1070935962269717250)),(110,(c3_026,1070935971361588245)),(126,(c3_169,1070935974565971570))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_232 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(1,2),(1,6),(1,8),(2,6),(2,9),(3,4),(3,5),(3,9),(4,5),(6,7),(7,8)]
  let t : Plan := sw 0 4 1 (fun | 2 => fin3 0x03416 0x12678 0x24539 | 5 => fin3 0x02935 0x03416 0x12678 | 6 => sw 1 2 4 (fun | 0 => fin3 0x01643 0x12678 0x24539 | 8 => fin3 0x02453 0x12876 0x26439 | 9 => fin3 0x02453 0x12678 0x16439 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_045,1070935619480724225)),(76,(c3_045,1070935683905233665)),(62,(c3_025,1070935627816899330)),(77,(c3_025,1070935696535327490)),(108,(c3_106,1070935838417093955)),(123,(c3_106,1070935910962496835)),(94,(c3_045,1070935756903621380)),(109,(c3_228,1070935840669315680)),(124,(c3_228,1070935910714192400)),(95,(c3_045,1070935752608654085)),(110,(c3_228,1070935840668332640)),(125,(c3_228,1070935910713209360)),(142,(c3_211,1070935973679085095)),(143,(c3_211,1070935970726294040))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_385 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,10),(1,2),(1,6),(1,7),(2,6),(2,9),(3,4),(3,5),(4,5),(6,8),(7,8),(9,10)]
  let t : Plan := sw 3 7 1 (fun | 4 => sw 1 5 6 (fun | 0 => fin3 0x02135 0x0629a 0x45687 | 2 => fin3 0x01352 0x0629a 0x45687 | 4 => sw 7 10 4 (fun | 0 => fin3 0x01356 0x02687 0x129a4 | 8 => fin3 0x01356 0x0214a 0x268a9 | 9 => fin3 0x01356 0x0214a 0x26879 | _ => .finish []) | _ => .finish []) | 5 => sw 1 4 6 (fun | 0 => fin3 0x02134 0x0629a 0x45786 | 2 => fin3 0x01342 0x0629a 0x45786 | 5 => sw 7 10 5 (fun | 0 => fin3 0x01346 0x02687 0x129a5 | 8 => fin3 0x01346 0x0215a 0x268a9 | 9 => fin3 0x01346 0x0215a 0x26879 | _ => .finish []) | _ => .finish []) | 8 => sw 1 4 0 (fun | 2 => sw 0 6 4 (fun | 1 => fin3 0x01342 0x0629a 0x35468 | 8 => fin3 0x02438 0x0629a 0x13546 | 10 => fin3 0x029a6 0x13426 0x35468 | _ => .finish []) | 5 => fin3 0x02134 0x0629a 0x15386 | 6 => fin3 0x02134 0x0629a 0x35468 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_110,1070928206651069760)),(60,(c3_110,1070929306162697520)),(75,(c3_110,1070930405674325040)),(46,(c3_110,1070928287429428545)),(61,(c3_110,1070929386941056305)),(76,(c3_110,1070930486452683825)),(47,(c3_110,1070928206399280450)),(62,(c3_110,1070929305910908210)),(77,(c3_110,1070930405422535730)),(93,(c3_110,1070931586215642435)),(108,(c3_232,1070932617195697665)),(123,(c3_232,1070933647987847430)),(138,(c3_232,1070934940571676690)),(153,(c3_232,1070935971363828240)),(94,(c3_110,1070931586215642420)),(109,(c3_232,1070932617195636225)),(124,(c3_232,1070933647987785990)),(139,(c3_232,1070934940571615250)),(154,(c3_232,1070935971363766800)),(95,(c3_110,1070931586215642165)),(110,(c3_232,1070932617194591745)),(125,(c3_232,1070933647986741510)),(140,(c3_232,1070934940570570770)),(155,(c3_232,1070935971362722320)),(142,(c3_384,1070934944598209040)),(157,(c3_384,1070935975390359810)),(143,(c3_384,1070934940487792160)),(158,(c3_384,1070935842447701505))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_105 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,7),(0,9),(1,2),(3,4),(3,5),(3,8),(4,5),(4,6),(5,8),(5,9),(6,7)]
  let t : Plan := sw 0 5 1 (fun | 2 => sw 1 7 5 (fun | 0 => fin3 0x01254 0x03859 0x34675 | 2 => fin3 0x03854 0x07259 0x34675 | 6 => fin3 0x03857 0x04359 0x12546 | _ => .finish []) | 7 => fin3 0x02154 0x03859 0x34675 | 8 => fin3 0x02154 0x03467 0x08359 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_005,1070935695996498960)),(91,(c3_023,1070935773809029440)),(121,(c3_060,1070935902156829200)),(77,(c3_005,1070935695995450400)),(92,(c3_023,1070935773807981120)),(122,(c3_060,1070935902156828960)),(110,(c3_083,1070935829861435445)),(126,(c3_106,1070935910965850640)),(141,(c3_107,1070935975390360080)),(127,(c3_109,1070935910965850640))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_231 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,7),(1,2),(1,6),(1,8),(2,6),(2,7),(3,4),(3,5),(3,6),(4,5),(6,7),(7,8)]
  let t : Plan := sw 0 4 1 (fun | 2 => fin3 0x03427 0x12678 0x14536 | 5 => fin3 0x02143 0x05367 0x16278 | 7 => fin3 0x02143 0x16278 0x35476 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_024,1070935958463390465)),(76,(c3_024,1070935962741580545)),(62,(c3_147,1070935957709402400)),(77,(c3_147,1070935961735934240)),(123,(c3_108,1070935975387006275)),(109,(c3_024,1070935971347899140)),(124,(c3_156,1070935974817984800)),(110,(c3_024,1070935971331121925)),(125,(c3_156,1070935974566326560))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_387 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,9),(1,2),(1,3),(1,6),(2,8),(2,9),(3,4),(3,5),(3,7),(4,5),(6,7),(6,8)]
  let t : Plan := sw 1 4 0 (fun | 2 => sw 2 6 4 (fun | 1 => fin3 0x02134 0x06829 0x35467 | 7 => fin3 0x02734 0x06829 0x13546 | 9 => fin3 0x02869 0x04316 0x35467 | _ => .finish []) | 5 => fin3 0x02134 0x06829 0x15376 | 6 => fin3 0x02134 0x06829 0x35467 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(60,(c3_278,1070935636374270480)),(75,(c3_278,1070935705093681680)),(62,(c3_287,1070935631537440050)),(77,(c3_287,1070935700256916530)),(107,(c3_077,1070935838488277250)),(123,(c3_107,1070935910960407875)),(138,(c3_103,1070935971359368515)),(94,(c3_023,1070935769785434900)),(124,(c3_172,1070935893734925825)),(139,(c3_218,1070935975138639890)),(95,(c3_023,1070935769784386325)),(125,(c3_172,1070935889441007105)),(140,(c3_218,1070935975137595410)),(142,(c3_231,1070935975138701345))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_388 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,9),(1,2),(1,6),(1,7),(2,8),(2,9),(3,4),(3,5),(3,6),(3,7),(4,5),(6,8)]
  let t : Plan := sw 4 9 0 (fun | 2 => fin3 0x01682 0x04536 0x12437 | 3 => fin3 0x01682 0x04536 0x12937 | 5 => sw 0 2 9 (fun | 4 => fin3 0x01682 0x06359 0x12437 | 6 => fin3 0x01682 0x04359 0x12637 | 8 => fin3 0x01734 0x02168 0x06359 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(60,(c3_279,1070935636374270480)),(75,(c3_279,1070935705093681680)),(61,(c3_048,1070935631742969345)),(76,(c3_048,1070935700461397505)),(47,(c3_273,1070935563069376770)),(62,(c3_062,1070935618939656450)),(77,(c3_062,1070935683364165890)),(138,(c3_109,1070935970856174915)),(124,(c3_173,1070935901284673025)),(139,(c3_220,1070935975390298130)),(125,(c3_173,1070935901268944385)),(140,(c3_220,1070935975389253650)),(127,(c3_222,1070935872780908310)),(142,(c3_211,1070935974064959750))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_230 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,6),(1,8),(2,6),(2,9),(3,4),(3,5),(3,6),(4,5),(6,7),(7,8)]
  let t : Plan := sw 0 4 1 (fun | 2 => fin3 0x03429 0x12678 0x14536 | 5 => sw 2 1 0 (fun | 4 => fin3 0x01635 0x03429 0x12678 | 8 => fin3 0x01435 0x03629 0x12876 | 9 => fin3 0x01435 0x03619 0x12678 | _ => .finish []) | 9 => fin3 0x02943 0x12678 0x14536 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(105,(c3_077,1070935842447701520)),(61,(c3_028,1070935631777571585)),(76,(c3_028,1070935700480271105)),(62,(c3_146,1070935635586855200)),(77,(c3_146,1070935704037896480)),(123,(c3_107,1070935910962496835)),(109,(c3_173,1070935837127542305)),(124,(c3_172,1070935893750646305)),(139,(c3_164,1070935962791657730)),(110,(c3_173,1070935837379200545)),(125,(c3_172,1070935889472456225)),(140,(c3_164,1070935958496694530)),(142,(c3_231,1070935975390360080)),(143,(c3_211,1070935971263164950))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_390 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,8),(1,2),(1,6),(1,7),(2,7),(2,8),(3,4),(3,5),(4,5),(6,7),(6,8),(7,8)]
  let t : Plan := sw 0 3 1 (fun | 2 => sw 4 0 3 (fun | 5 => fin3 0x03176 0x05328 0x12786 | 6 => fin3 0x03278 0x12867 0x13546 | 8 => fin3 0x03176 0x12786 0x23548 | _ => .finish []) | 4 => sw 0 5 2 (fun | 3 => fin3 0x03176 0x04528 0x12786 | 6 => fin3 0x04528 0x12786 0x13567 | 8 => fin3 0x04586 0x12876 0x13527 | _ => .finish []) | 5 => sw 0 4 2 (fun | 3 => fin3 0x03176 0x05428 0x12786 | 6 => fin3 0x05428 0x12786 0x13467 | 8 => fin3 0x05486 0x12876 0x13427 | _ => .finish []) | 6 => sw 4 0 3 (fun | 2 => fin3 0x03678 0x12453 0x16827 | 5 => fin3 0x02135 0x03678 0x16827 | 8 => fin3 0x02713 0x12876 0x35486 | _ => .finish []) | 8 => sw 1 4 2 (fun | 5 => fin3 0x02876 0x13427 0x15386 | 6 => fin3 0x02786 0x13467 0x24538 | 7 => fin3 0x02786 0x13476 0x24538 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_108,1070935953682601280)),(60,(c3_108,1070935957977568560)),(75,(c3_108,1070935962272535600)),(46,(c3_108,1070935953666868545)),(61,(c3_108,1070935957961835825)),(76,(c3_108,1070935962256802865)),(47,(c3_108,1070935954201576770)),(62,(c3_108,1070935958496544050)),(77,(c3_108,1070935962791511090)),(93,(c3_108,1070935967082284355)),(108,(c3_108,1070935970855130435)),(123,(c3_108,1070935975134364995)),(94,(c3_108,1070935967082284340)),(109,(c3_108,1070935970855130420)),(124,(c3_108,1070935975134364980)),(95,(c3_108,1070935967082284085)),(110,(c3_108,1070935970855130165)),(125,(c3_108,1070935975134364725))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_389 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,9),(1,2),(1,6),(1,7),(2,7),(2,9),(3,4),(3,5),(4,5),(6,7),(6,8),(7,8)]
  let t : Plan := sw 1 3 4 (fun | 0 => sw 8 3 6 (fun | 0 => fin3 0x02176 0x08729 0x14536 | 5 => fin3 0x02163 0x06729 0x14587 | 7 => fin3 0x02163 0x06729 0x14537 | _ => .finish []) | 2 => sw 8 3 7 (fun | 2 => fin3 0x01672 0x06829 0x14537 | 5 => fin3 0x01729 0x02376 0x14586 | 6 => fin3 0x01632 0x06729 0x14537 | _ => .finish []) | 5 => sw 4 6 5 (fun | 0 => fin3 0x01672 0x04129 0x15687 | 7 => fin3 0x01472 0x06129 0x15687 | 8 => fin3 0x01729 0x02156 0x14876 | _ => .finish []) | 6 => sw 9 3 0 (fun | 2 => fin3 0x01453 0x02176 0x23687 | 5 => fin3 0x01763 0x02786 0x12954 | 6 => fin3 0x01453 0x02176 0x27869 | _ => .finish []) | 7 => sw 9 3 2 (fun | 0 => fin3 0x01453 0x02376 0x12786 | 5 => fin3 0x01459 0x02376 0x12786 | 7 => fin3 0x01672 0x06879 0x12354 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_107,1070935563545175360)),(60,(c3_107,1070935632264652080)),(75,(c3_107,1070935700984128560)),(46,(c3_115,1070935565425665345)),(61,(c3_115,1070935634145142065)),(76,(c3_115,1070935702864618545)),(47,(c3_107,1070935563510576450)),(62,(c3_107,1070935632230053170)),(77,(c3_107,1070935700949529650)),(93,(c3_107,1070935773808756035)),(108,(c3_107,1070935842509366595)),(123,(c3_222,1070935872780908310)),(138,(c3_222,1070935967085638160)),(94,(c3_107,1070935773808756020)),(109,(c3_107,1070935842509366580)),(124,(c3_222,1070935872780846870)),(139,(c3_222,1070935967085576720)),(95,(c3_107,1070935773808755765)),(110,(c3_107,1070935842509366325)),(125,(c3_222,1070935872779802390)),(140,(c3_222,1070935967084532240)),(143,(c3_390,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_391 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,8),(1,2),(1,6),(1,7),(2,8),(2,9),(3,4),(3,5),(4,5),(6,8),(6,9),(7,8)]
  let t : Plan := sw 3 7 1 (fun | 4 => sw 1 5 2 (fun | 0 => fin3 0x02968 0x05316 0x25478 | 4 => fin3 0x01352 0x06928 0x14786 | 6 => fin3 0x01352 0x06928 0x45687 | _ => .finish []) | 5 => sw 1 4 2 (fun | 0 => fin3 0x02968 0x04316 0x24578 | 5 => fin3 0x01342 0x06928 0x15786 | 6 => fin3 0x01342 0x06928 0x45786 | _ => .finish []) | 8 => sw 1 4 2 (fun | 0 => fin3 0x02968 0x04316 0x24538 | 5 => fin3 0x01342 0x06928 0x15386 | 6 => fin3 0x01342 0x06928 0x35468 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_280,1070935567654797840)),(60,(c3_280,1070935636374270480)),(75,(c3_280,1070935705093681680)),(46,(c3_109,1070935558563431745)),(61,(c3_109,1070935627282908465)),(76,(c3_109,1070935696002384945)),(47,(c3_109,1070935567654520130)),(62,(c3_109,1070935636373996850)),(77,(c3_109,1070935705093473330)),(93,(c3_109,1070935773808756035)),(108,(c3_231,1070935842011492385)),(123,(c3_109,1070935902153475395)),(138,(c3_231,1070935971363827730)),(94,(c3_109,1070935773808756020)),(109,(c3_231,1070935842011430945)),(124,(c3_109,1070935902153475380)),(139,(c3_231,1070935971363766290)),(95,(c3_109,1070935773808755765)),(110,(c3_231,1070935842010386465)),(125,(c3_109,1070935902153475125)),(140,(c3_231,1070935971362721810)),(142,(c3_390,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_386 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,10),(1,2),(1,6),(1,7),(2,9),(2,10),(3,4),(3,5),(4,5),(6,8),(6,9),(7,8)]
  let t : Plan := sw 3 7 1 (fun | 4 => sw 10 4 0 (fun | 2 => fin3 0x01692 0x04786 0x12453 | 5 => fin3 0x01692 0x04786 0x12a53 | 7 => sw 2 10 0 (fun | 1 => fin3 0x01354 0x0687a 0x1692a | 7 => fin3 0x01354 0x0612a 0x27869 | 9 => fin3 0x01354 0x0612a 0x687a9 | _ => .finish []) | _ => .finish []) | 5 => sw 10 5 0 (fun | 2 => fin3 0x01692 0x05786 0x12543 | 4 => fin3 0x01692 0x05786 0x12a43 | 7 => sw 2 10 0 (fun | 1 => fin3 0x01345 0x0687a 0x1692a | 7 => fin3 0x01345 0x0612a 0x27869 | 9 => fin3 0x01345 0x0612a 0x687a9 | _ => .finish []) | _ => .finish []) | 8 => sw 1 4 0 (fun | 2 => sw 2 6 4 (fun | 1 => fin3 0x02134 0x0692a 0x35468 | 8 => fin3 0x02834 0x0692a 0x13546 | 10 => fin3 0x0296a 0x04316 0x35468 | _ => .finish []) | 5 => fin3 0x02134 0x0692a 0x15386 | 6 => fin3 0x02134 0x0692a 0x35468 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_277,1070928352109740560)),(60,(c3_277,1070929451621364240)),(75,(c3_277,1070930551132926480)),(46,(c3_116,1070928141157008705)),(61,(c3_116,1070929240668636465)),(76,(c3_116,1070930340180263985)),(47,(c3_300,1070928274778311170)),(62,(c3_300,1070929374289934850)),(77,(c3_300,1070930473801497090)),(122,(c3_316,1070933771719817730)),(93,(c3_105,1070931586215642435)),(108,(c3_387,1070932750138356240)),(123,(c3_388,1070933849381548560)),(138,(c3_230,1070934940571676690)),(153,(c3_221,1070935971363827730)),(94,(c3_105,1070931586215642420)),(109,(c3_387,1070932750138294800)),(124,(c3_388,1070933849381487120)),(139,(c3_230,1070934940571615250)),(154,(c3_221,1070935971363766290)),(95,(c3_105,1070931586215642165)),(110,(c3_387,1070932750137250320)),(125,(c3_388,1070933849380442640)),(140,(c3_230,1070934940570570770)),(155,(c3_221,1070935971362721810)),(142,(c3_389,1070934944598209040)),(157,(c3_384,1070935975138701570)),(158,(c3_391,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_084 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,7),(0,9),(1,2),(1,3),(1,8),(3,4),(3,5),(4,5),(4,6),(6,7),(8,9)]
  let t : Plan := fin3 0x01354 0x02189 0x03467
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_018,1070935773809033520)),(77,(c3_032,1070935705093681440)),(92,(c3_028,1070935773807981120)),(124,(c3_052,1070935910446805520)),(110,(c3_040,1070935812747973440)),(125,(c3_060,1070935902156829200)),(140,(c3_045,1070935949906825520)),(126,(c3_047,1070935881440117040)),(141,(c3_085,1070935975390360080)),(127,(c3_030,1070935910632472880))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_093 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,7),(0,9),(1,2),(1,8),(1,9),(3,4),(3,5),(3,8),(4,5),(4,6),(6,7)]
  let t : Plan := sw 0 5 1 (fun | 2 => fin3 0x03467 0x04519 0x12538 | 7 => fin3 0x02154 0x03819 0x34675 | 9 => fin3 0x02154 0x03467 0x18359 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_005,1070935695996498960)),(91,(c3_011,1070935768747426305)),(77,(c3_045,1070935705093681440)),(92,(c3_030,1070935773807981120)),(110,(c3_042,1070935838401385280)),(140,(c3_045,1070935949906817360)),(126,(c3_094,1070935910965850640)),(141,(c3_030,1070935949901641280)),(127,(c3_048,1070935898530858800))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_112 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,7),(0,9),(1,2),(3,4),(3,5),(3,6),(4,5),(4,6),(6,7),(6,8),(8,9)]
  let t : Plan := sw 1 3 2 (fun | 4 => fin3 0x01453 0x02364 0x07689 | 5 => fin3 0x01543 0x02364 0x07689 | 6 => fin3 0x01643 0x02354 0x07689 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_053,1070935705093681680)),(91,(c3_018,1070935773809033520)),(121,(c3_094,1070935910965850640)),(77,(c3_053,1070935705093681440)),(92,(c3_018,1070935773807985200)),(122,(c3_094,1070935910965850400)),(110,(c3_102,1070935842514809360)),(125,(c3_106,1070935910965850640)),(140,(c3_103,1070935971362722320))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_117 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,7),(0,9),(1,2),(3,4),(3,5),(3,8),(4,5),(4,6),(6,7),(7,8),(7,9)]
  let t : Plan := sw 1 3 2 (fun | 4 => fin3 0x01453 0x02387 0x04679 | 5 => fin3 0x01543 0x02387 0x04679 | 8 => fin3 0x01879 0x02354 0x03467 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_057,1070935705093681680)),(91,(c3_030,1070935773730386240)),(121,(c3_030,1070935910632472880)),(77,(c3_057,1070935705093681440)),(92,(c3_030,1070935773713609280)),(122,(c3_030,1070935910615695920)),(110,(c3_083,1070935829861435445)),(140,(c3_111,1070935966832874000))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_099 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,7),(0,10),(1,2),(3,4),(3,5),(3,8),(4,5),(4,6),(6,7),(8,9),(9,10)]
  let t : Plan := sw 0 5 1 (fun | 2 => sw 1 7 5 (fun | 0 => fin3 0x01254 0x0389a 0x34675 | 2 => fin3 0x0389a 0x04357 0x25467 | 6 => fin3 0x0389a 0x04357 0x12546 | _ => .finish []) | 7 => fin3 0x02154 0x0389a 0x34675 | 10 => fin3 0x02154 0x03467 0x35a98 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_051,1070930551132926480)),(91,(c3_017,1070931650640425280)),(121,(c3_084,1070933849381548560)),(136,(c3_093,1070934944598209040)),(77,(c3_051,1070930551132926240)),(92,(c3_017,1070931650639376960)),(122,(c3_084,1070933849381548320)),(137,(c3_093,1070934944598208800)),(139,(c3_100,1070934944598209040)),(110,(c3_101,1070932750138356240)),(140,(c3_105,1070934944598209040)),(155,(c3_110,1070935975390360080)),(126,(c3_112,1070933849381548560)),(141,(c3_113,1070934944598209040)),(156,(c3_114,1070935975390360080)),(127,(c3_116,1070933849381548560)),(142,(c3_117,1070934944598209040))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_120 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,9),(1,2),(3,4),(3,5),(3,8),(4,5),(4,6),(4,7),(5,8),(5,9)]
  let t : Plan := sw 1 3 2 (fun | 4 => sw 8 4 3 (fun | 1 => fin3 0x01853 0x02346 0x07459 | 6 => fin3 0x01432 0x03547 0x06859 | 7 => fin3 0x01432 0x03546 0x07859 | _ => .finish []) | 5 => fin3 0x01546 0x02347 0x03859 | 8 => fin3 0x01853 0x02346 0x07459 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_011,1070935636374270480)),(76,(c3_016,1070935705093681680)),(121,(c3_064,1070935910933410320)),(62,(c3_011,1070935636374270240)),(77,(c3_016,1070935705093681440)),(122,(c3_064,1070935910933410080)),(126,(c3_106,1070935902895092240)),(127,(c3_106,1070935898600190480))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_226 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,8),(1,2),(1,4),(1,7),(2,6),(2,8),(3,4),(3,5),(3,6),(4,5),(4,6),(6,7)]
  let t : Plan := sw 0 5 1 (fun | 2 => fin3 0x03528 0x12634 0x15467 | 4 => fin3 0x02143 0x04628 0x15367 | 8 => fin3 0x02143 0x15367 0x26458 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(77,(c3_026,1070935962534953010)),(124,(c3_026,1070935975374430980)),(110,(c3_169,1070935969781657940)),(125,(c3_160,1070935975307522640)),(127,(c3_169,1070935974565971570))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_393 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,9),(1,2),(1,3),(1,6),(3,4),(3,5),(3,7),(4,5),(4,6),(4,8),(6,7),(8,9)]
  let t : Plan := sw 0 8 1 (fun | 2 => fin3 0x06189 0x12843 0x35467 | 4 => fin3 0x02134 0x06189 0x35467 | 6 => fin3 0x02189 0x13486 0x35467 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(75,(c3_282,1070935705093681680)),(121,(c3_048,1070935902809044545)),(62,(c3_045,1070935618945573650)),(77,(c3_158,1070935705091515920)),(107,(c3_207,1070935842414084630)),(122,(c3_172,1070935893734925825)),(138,(c3_094,1070935975387006275)),(140,(c3_226,1070935975387006005)),(127,(c3_173,1070935909015565895)),(142,(c3_172,1070935962738104070))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_394 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,9),(1,2),(1,3),(1,6),(3,4),(3,5),(3,7),(4,5),(4,8),(4,9),(6,7),(6,8)]
  let t : Plan := sw 1 5 0 (fun | 2 => fin3 0x02549 0x05316 0x34867 | 4 => fin3 0x02135 0x06149 0x34867 | 6 => fin3 0x02135 0x06549 0x34867 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(75,(c3_138,1070935696420192515)),(62,(c3_287,1070935631537440050)),(77,(c3_337,1070935705093681440)),(107,(c3_381,1070935842514809360)),(122,(c3_228,1070935900547200545)),(95,(c3_030,1070935769784386325)),(142,(c3_173,1070935974566041350))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_236 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,4),(1,7),(3,4),(3,5),(3,6),(4,5),(4,6),(6,7),(6,8),(8,9)]
  let t : Plan := sw 0 5 1 (fun | 2 => fin3 0x03689 0x12534 0x15467 | 4 => fin3 0x02143 0x04689 0x15367 | 9 => fin3 0x02143 0x15367 0x45986 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_065,1070935894218983265)),(77,(c3_152,1070935705093681440)),(92,(c3_028,1070935769780400450)),(122,(c3_226,1070935910965850640)),(139,(c3_030,1070935975374492420)),(110,(c3_207,1070935838484923715)),(125,(c3_228,1070935910710838595)),(140,(c3_218,1070935975135347525)),(142,(c3_237,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_252 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,6),(1,8),(3,4),(3,5),(3,6),(4,5),(6,7),(6,8),(7,8),(8,9)]
  let t : Plan := sw 2 3 1 (fun | 4 => fin3 0x01689 0x02453 0x13678 | 5 => fin3 0x01689 0x02543 0x13678 | 6 => sw 7 4 6 (fun | 3 => fin3 0x01862 0x03789 0x13546 | 5 => fin3 0x01643 0x02689 0x13578 | 8 => fin3 0x01643 0x02689 0x13548 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(105,(c3_077,1070935840937752080)),(61,(c3_030,1070935606538240865)),(76,(c3_030,1070935675240940385)),(62,(c3_173,1070935636374270240)),(77,(c3_173,1070935705093681440)),(107,(c3_211,1070935842514809360)),(109,(c3_177,1070935812613683270)),(124,(c3_087,1070935894269106020)),(139,(c3_237,1070935947659994435)),(110,(c3_177,1070935812613617750)),(125,(c3_087,1070935889974138725)),(140,(c3_237,1070935947659994195))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_392 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,10),(1,2),(1,3),(1,6),(3,4),(3,5),(3,7),(4,5),(6,7),(6,8),(8,9),(9,10)]
  let t : Plan := sw 1 4 0 (fun | 2 => sw 2 6 4 (fun | 1 => fin3 0x02134 0x0689a 0x35467 | 7 => fin3 0x02734 0x0689a 0x13546 | 8 => fin3 0x0289a 0x04316 0x35467 | _ => .finish []) | 5 => fin3 0x02134 0x0689a 0x15376 | 6 => fin3 0x02134 0x0689a 0x35467 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(60,(c3_281,1070929451621364240)),(75,(c3_281,1070930551132926480)),(136,(c3_078,1070934803602486785)),(62,(c3_336,1070929451621364000)),(77,(c3_336,1070930551132926240)),(107,(c3_380,1070932750138356240)),(122,(c3_232,1070933647987848705)),(137,(c3_387,1070934944598209040)),(123,(c3_289,1070933783510075235)),(138,(c3_120,1070934919108498755)),(153,(c3_112,1070935975387006275)),(94,(c3_017,1070931513741280020)),(124,(c3_393,1070933849381548560)),(139,(c3_394,1070934944598209040)),(154,(c3_236,1070935975387006260)),(95,(c3_017,1070931513740231445)),(125,(c3_393,1070933849380565520)),(140,(c3_394,1070934944597226000)),(155,(c3_236,1070935975387006005)),(142,(c3_252,1070934908812408935)),(157,(c3_230,1070935494907670625))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_396 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,9),(1,2),(1,6),(1,7),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(4,5),(6,8)]
  let t : Plan := sw 2 4 0 (fun | 1 => fin3 0x01436 0x04539 0x16837 | 3 => fin3 0x01236 0x04539 0x16837 | 5 => fin3 0x01634 0x06839 0x12537 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(60,(c3_044,1070935606073766240)),(75,(c3_044,1070935674792194400)),(61,(c3_044,1070935606577082465)),(76,(c3_044,1070935675295510625)),(47,(c3_273,1070935563069376770)),(62,(c3_339,1070935636374270240)),(77,(c3_339,1070935705093681440)),(122,(c3_106,1070935910876849475))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_397 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,9),(1,2),(1,6),(1,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,8),(8,9)]
  let t : Plan := sw 2 5 0 (fun | 1 => fin3 0x01536 0x05489 0x16437 | 3 => fin3 0x01236 0x05489 0x16437 | 4 => fin3 0x01635 0x06489 0x12437 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(75,(c3_045,1070935674796126560)),(76,(c3_055,1070935705003640625)),(121,(c3_023,1070935901886169185)),(47,(c3_055,1070935563592664850)),(62,(c3_045,1070935618945553250)),(77,(c3_340,1070935705093681440)),(122,(c3_173,1070935901284673025)),(138,(c3_023,1070935969786561635)),(140,(c3_173,1070935969412699715)),(127,(c3_202,1070935909601776695)),(142,(c3_202,1070935974785462535))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_398 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,9),(1,2),(1,6),(1,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,8),(4,9),(6,8)]
  let t : Plan := sw 1 3 0 (fun | 2 => fin3 0x02349 0x03716 0x35486 | 4 => fin3 0x02149 0x03716 0x35486 | 5 => fin3 0x02163 0x06849 0x15437 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(75,(c3_279,1070935705093542960)),(61,(c3_135,1070935631840227350)),(76,(c3_138,1070935701064909590)),(47,(c3_057,1070935550695180050)),(62,(c3_062,1070935618939656450)),(77,(c3_341,1070935705093681440)),(122,(c3_228,1070935909371953250)),(127,(c3_175,1070935909874140950)),(142,(c3_202,1070935974785528070))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_242 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,6),(1,7),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7),(6,8),(8,9)]
  let t : Plan := sw 0 5 1 (fun | 2 => fin3 0x03689 0x12546 0x15347 | 4 => fin3 0x02153 0x04689 0x16347 | 9 => fin3 0x02153 0x16347 0x45986 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_055,1070935705003452225)),(62,(c3_137,1070935636374270240)),(77,(c3_158,1070935705093681440)),(122,(c3_173,1070935901552051745)),(139,(c3_087,1070935975387006260)),(125,(c3_228,1070935910173967715)),(140,(c3_220,1070935975387005765)),(127,(c3_177,1070935881333159750)),(142,(c3_226,1070935962787316835))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_399 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,9),(1,2),(1,6),(1,7),(3,4),(3,5),(3,6),(3,7),(4,5),(6,8),(7,8),(7,9)]
  let t : Plan := sw 1 3 0 (fun | 2 => sw 4 7 5 (fun | 1 => fin3 0x02379 0x03416 0x35786 | 8 => fin3 0x02379 0x03486 0x16357 | 9 => fin3 0x02349 0x03716 0x35786 | _ => .finish []) | 4 => fin3 0x02163 0x06879 0x14537 | 5 => fin3 0x02163 0x06879 0x15437 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(60,(c3_285,1070935636374270480)),(75,(c3_285,1070935705093681680)),(61,(c3_138,1070935632315024150)),(76,(c3_138,1070935701017723670)),(47,(c3_111,1070935563124610370)),(62,(c3_217,1070935636373086560)),(77,(c3_217,1070935705091514720)),(122,(c3_211,1070935909086802455)),(124,(c3_202,1070935909601776695)),(139,(c3_226,1070935962770539380)),(125,(c3_202,1070935909584999735)),(140,(c3_226,1070935958475572085))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_210 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,6),(1,7),(2,6),(2,7),(3,4),(3,5),(3,6),(4,5),(6,8),(8,9)]
  let t : Plan := sw 4 7 1 (fun | 2 => fin3 0x01243 0x02689 0x14536 | 3 => fin3 0x01273 0x02689 0x14536 | 5 => fin3 0x01689 0x02143 0x26357 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_137,1070935636374270480)),(76,(c3_137,1070935705093681680)),(62,(c3_137,1070935636374270240)),(77,(c3_137,1070935705093681440)),(108,(c3_104,1070935838484923715)),(109,(c3_205,1070935842514809360)),(124,(c3_202,1070935910444839440)),(139,(c3_202,1070935974868955670)),(110,(c3_205,1070935842513826320)),(125,(c3_202,1070935910177452560)),(140,(c3_202,1070935974601568790)),(127,(c3_211,1070935910965850640)),(142,(c3_211,1070935975289696790))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_395 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,10),(1,2),(1,6),(1,7),(3,4),(3,5),(3,6),(3,7),(4,5),(6,8),(8,9),(9,10)]
  let t : Plan := sw 2 4 0 (fun | 1 => fin3 0x01634 0x0689a 0x14537 | 3 => sw 3 5 4 (fun | 2 => fin3 0x01634 0x0689a 0x12537 | 6 => fin3 0x01234 0x0689a 0x16537 | 7 => fin3 0x01234 0x0689a 0x16357 | _ => .finish []) | 5 => fin3 0x01634 0x0689a 0x12537 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(60,(c3_283,1070929451621364240)),(75,(c3_283,1070930551132926480)),(61,(c3_136,1070929314718024470)),(76,(c3_136,1070930414228603670)),(136,(c3_195,1070934803602485270)),(47,(c3_325,1070928352109740320)),(62,(c3_338,1070929451621364000)),(77,(c3_338,1070930551132926240)),(122,(c3_232,1070933647987847430)),(137,(c3_388,1070934944598209040)),(138,(c3_396,1070934944598209040)),(153,(c3_105,1070935812747953475)),(124,(c3_397,1070933849381548560)),(139,(c3_398,1070934944598209040)),(154,(c3_242,1070935975387006260)),(125,(c3_397,1070933849380565520)),(140,(c3_398,1070934944597226000)),(155,(c3_242,1070935975387006005)),(127,(c3_346,1070933783510074935)),(142,(c3_399,1070934944598209040)),(157,(c3_210,1070935909640450310))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_245 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(1,2),(1,6),(1,8),(3,4),(3,5),(3,9),(4,5),(4,6),(4,9),(6,7),(7,8)]
  let t : Plan := sw 2 3 1 (fun | 4 => fin3 0x01876 0x02453 0x13946 | 5 => fin3 0x01876 0x02543 0x13946 | 9 => fin3 0x01876 0x02943 0x13546 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_028,1070935700446724145)),(136,(c3_028,1070935975324368945)),(62,(c3_025,1070935627816899330)),(77,(c3_164,1070935705093681440)),(107,(c3_185,1070935841155065360)),(137,(c3_164,1070935962791719200)),(108,(c3_023,1070935836659352675)),(123,(c3_094,1070935910962496835)),(124,(c3_065,1070935881387349860)),(110,(c3_173,1070935836268770885)),(125,(c3_226,1070935910962496595)),(142,(c3_173,1070935973707462215)),(143,(c3_226,1070935962502104195))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_212 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,6),(1,7),(2,6),(2,7),(3,4),(3,5),(3,8),(4,5),(6,8),(6,9)]
  let t : Plan := sw 4 7 1 (fun | 2 => fin3 0x01269 0x02453 0x14386 | 3 => fin3 0x01453 0x02169 0x26837 | 5 => fin3 0x01269 0x02753 0x14386 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_138,1070935636374270480)),(76,(c3_138,1070935705093681680)),(62,(c3_138,1070935636374270240)),(77,(c3_138,1070935705093681440)),(108,(c3_103,1070935838484923715)),(94,(c3_094,1070935769670096180)),(109,(c3_206,1070935842514809360)),(139,(c3_202,1070935974867911190)),(95,(c3_094,1070935769670095925)),(110,(c3_206,1070935842513826320)),(140,(c3_202,1070935974599479830)),(127,(c3_211,1070935910714192400)),(142,(c3_213,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_401 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,9),(1,2),(1,6),(1,7),(3,4),(3,5),(3,6),(3,8),(4,5),(6,8),(7,8),(8,9)]
  let t : Plan := sw 2 4 0 (fun | 1 => fin3 0x01689 0x04536 0x14387 | 3 => fin3 0x01689 0x04536 0x12387 | 5 => fin3 0x01786 0x04389 0x12536 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(60,(c3_287,1070935636374270480)),(75,(c3_287,1070935705093681680)),(61,(c3_287,1070935627817890305)),(76,(c3_287,1070935696537301505)),(47,(c3_111,1070935559092856130)),(62,(c3_344,1070935636374270240)),(77,(c3_344,1070935705093681440)),(122,(c3_077,1070935902828901890)),(109,(c3_173,1070935840296093240)),(139,(c3_173,1070935969412499000)),(110,(c3_173,1070935840296031800)),(140,(c3_173,1070935969412437560))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_400 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,10),(1,2),(1,6),(1,7),(3,4),(3,5),(3,6),(3,9),(4,5),(6,8),(7,8),(9,10)]
  let t : Plan := sw 2 4 0 (fun | 1 => fin3 0x01786 0x0439a 0x14536 | 3 => sw 1 0 2 (fun | 4 => fin3 0x01786 0x0239a 0x14536 | 7 => fin3 0x01687 0x02354 0x0639a | 10 => fin3 0x01786 0x02354 0x1639a | _ => .finish []) | 5 => fin3 0x01786 0x0439a 0x12536 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(60,(c3_286,1070929451621364240)),(75,(c3_286,1070930551132926480)),(61,(c3_326,1070929451621364240)),(76,(c3_326,1070930551132926480)),(136,(c3_076,1070934739177977345)),(47,(c3_110,1070928206399280450)),(62,(c3_343,1070929451621364000)),(77,(c3_343,1070930551132926240)),(122,(c3_214,1070933849280885270)),(137,(c3_230,1070934940571676690)),(108,(c3_289,1070932683998447715)),(109,(c3_393,1070932750138294800)),(124,(c3_397,1070933849381487120)),(154,(c3_245,1070935971363766800)),(110,(c3_393,1070932750137250320)),(125,(c3_397,1070933849380442640)),(155,(c3_245,1070935971362722320)),(142,(c3_399,1070934944598209040)),(157,(c3_212,1070935909640450310)),(143,(c3_401,1070934944598209040)),(158,(c3_387,1070935490629480800))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_254 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,8),(1,2),(1,6),(1,8),(3,4),(3,5),(3,9),(4,5),(6,7),(6,8),(6,9),(7,8)]
  let t : Plan := sw 2 3 1 (fun | 4 => fin3 0x01678 0x02453 0x13968 | 5 => fin3 0x01678 0x02543 0x13968 | 9 => sw 4 7 3 (fun | 5 => fin3 0x01673 0x02968 0x13578 | 6 => fin3 0x01873 0x02968 0x13546 | 8 => fin3 0x01673 0x02968 0x13548 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_030,1070935619375947905)),(76,(c3_030,1070935683800457345)),(62,(c3_175,1070935636374270240)),(77,(c3_175,1070935705093681440)),(107,(c3_213,1070935842514809360)),(137,(c3_222,1070935975390360080)),(108,(c3_107,1070935812714530115)),(94,(c3_065,1070935743948396420)),(109,(c3_177,1070935825551853080)),(124,(c3_085,1070935910962496820)),(95,(c3_065,1070935743947347845)),(110,(c3_177,1070935821257934360)),(125,(c3_085,1070935910962496565))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_402 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,10),(1,2),(1,6),(1,7),(3,4),(3,5),(3,9),(3,10),(4,5),(6,8),(6,9),(7,8)]
  let t : Plan := sw 2 4 0 (fun | 1 => fin3 0x01786 0x0453a 0x14396 | 3 => fin3 0x01786 0x0453a 0x12396 | 5 => sw 1 0 4 (fun | 2 => fin3 0x01786 0x0253a 0x14396 | 7 => fin3 0x01687 0x0693a 0x12534 | 10 => fin3 0x01786 0x12534 0x1693a | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(60,(c3_288,1070929451621364240)),(75,(c3_288,1070930551132926480)),(46,(c3_272,1070928142103038305)),(61,(c3_327,1070929451621364240)),(76,(c3_327,1070930551132926480)),(47,(c3_300,1070928274778311170)),(62,(c3_345,1070929451621364000)),(77,(c3_345,1070930551132926240)),(122,(c3_382,1070933849381548560)),(137,(c3_232,1070934940571676690)),(108,(c3_120,1070932720370455875)),(123,(c3_396,1070933849381548560)),(94,(c3_093,1070931586215642420)),(109,(c3_394,1070932750138294800)),(124,(c3_398,1070933849381487120)),(95,(c3_093,1070931586215642165)),(110,(c3_394,1070932750137250320)),(125,(c3_398,1070933849380442640)),(142,(c3_254,1070934913090599015)),(157,(c3_212,1070935909623673095)),(158,(c3_388,1070935490629480800))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_233 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,6),(1,8),(2,7),(2,9),(3,4),(3,5),(3,7),(4,5),(6,7),(7,8)]
  let t : Plan := sw 3 9 2 (fun | 4 => fin3 0x01672 0x03549 0x12378 | 5 => fin3 0x01672 0x03459 0x12378 | 7 => sw 4 6 1 (fun | 3 => fin3 0x01872 0x03679 0x12354 | 5 => fin3 0x01879 0x02143 0x23567 | 7 => fin3 0x01872 0x03479 0x12354 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_047,1070935619194659585)),(76,(c3_047,1070935683619169025)),(62,(c3_140,1070935630184528160)),(77,(c3_140,1070935698903939360)),(94,(c3_226,1070935773812109840)),(124,(c3_226,1070935910714192400)),(139,(c3_166,1070935962791657730)),(95,(c3_226,1070935773811126800)),(125,(c3_226,1070935910713209360)),(140,(c3_166,1070935958496694530)),(141,(c3_211,1070935973679085095)),(143,(c3_211,1070935965089151015))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_255 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(1,2),(1,6),(1,8),(3,4),(3,5),(3,9),(4,5),(6,7),(6,10),(7,8),(9,10)]
  let t : Plan := sw 2 3 1 (fun | 4 => fin3 0x01876 0x02453 0x139a6 | 5 => fin3 0x01876 0x02543 0x139a6 | 9 => sw 4 7 3 (fun | 5 => fin3 0x01673 0x029a6 0x13578 | 6 => fin3 0x01873 0x029a6 0x13546 | 8 => fin3 0x01673 0x029a6 0x13548 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_139,1070929387196646675)),(76,(c3_139,1070930486708274195)),(136,(c3_088,1070934944598209025)),(62,(c3_176,1070929451621364000)),(77,(c3_176,1070930551132926240)),(107,(c3_214,1070932750138356240)),(137,(c3_221,1070934944598208530)),(152,(c3_232,1070935975390360080)),(108,(c3_105,1070932582966101315)),(123,(c3_112,1070933784953685315)),(94,(c3_084,1070931650388493620)),(109,(c3_242,1070932685710492995)),(124,(c3_236,1070933784953685315)),(154,(c3_245,1070935975390360080)),(95,(c3_084,1070931650388493365)),(110,(c3_242,1070932685710492755)),(125,(c3_236,1070933784953685075)),(155,(c3_245,1070935975389377040)),(142,(c3_252,1070934775651646055)),(143,(c3_233,1070934403717542240)),(158,(c3_254,1070935966833979920))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_403 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,10),(1,2),(1,6),(1,7),(3,4),(3,5),(4,5),(6,7),(6,8),(7,8),(7,9),(9,10)]
  let t : Plan := sw 2 3 0 (fun | 1 => sw 4 8 3 (fun | 5 => fin3 0x01683 0x0679a 0x13587 | 6 => fin3 0x01783 0x0679a 0x13546 | 7 => fin3 0x01683 0x0679a 0x13547 | _ => .finish []) | 4 => sw 8 5 4 (fun | 3 => fin3 0x01683 0x0679a 0x12487 | 6 => fin3 0x01653 0x0679a 0x12487 | 7 => fin3 0x01753 0x0679a 0x12486 | _ => .finish []) | 5 => sw 8 4 5 (fun | 3 => fin3 0x01683 0x0679a 0x12587 | 6 => fin3 0x01643 0x0679a 0x12587 | 7 => fin3 0x01743 0x0679a 0x12586 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_289,1070928352109740560)),(60,(c3_289,1070929451621364240)),(75,(c3_289,1070930551132926480)),(46,(c3_114,1070928350383863105)),(61,(c3_114,1070929449895490865)),(76,(c3_114,1070930549407118385)),(47,(c3_346,1070928352109740320)),(62,(c3_346,1070929451621364000)),(77,(c3_346,1070930551132926240)),(122,(c3_383,1070933849381548560)),(137,(c3_389,1070934944598209040)),(93,(c3_114,1070931586215642435)),(108,(c3_289,1070932683998447715)),(123,(c3_346,1070933783510074935)),(138,(c3_254,1070934913090599015)),(153,(c3_254,1070935967085638160)),(94,(c3_114,1070931586215642420)),(109,(c3_289,1070932683998443620)),(124,(c3_346,1070933783510070855)),(139,(c3_254,1070934913090537575)),(154,(c3_254,1070935967085576720)),(95,(c3_114,1070931586215642165)),(110,(c3_289,1070932683998378085)),(125,(c3_346,1070933783510005335)),(140,(c3_254,1070934913089493095)),(155,(c3_254,1070935967084532240)),(158,(c3_389,1070935947657623655))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_404 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,10),(1,2),(1,6),(1,7),(3,4),(3,5),(4,5),(6,8),(6,9),(7,8),(7,9),(7,10)]
  let t : Plan := sw 2 3 0 (fun | 1 => sw 4 8 6 (fun | 3 => fin3 0x01783 0x0697a 0x13546 | 5 => fin3 0x01643 0x0697a 0x13587 | 7 => fin3 0x01643 0x0697a 0x13547 | _ => .finish []) | 4 => sw 8 5 6 (fun | 3 => fin3 0x01783 0x0697a 0x12456 | 4 => fin3 0x01653 0x0697a 0x12487 | 7 => fin3 0x01653 0x0697a 0x12457 | _ => .finish []) | 5 => sw 8 4 6 (fun | 3 => fin3 0x01783 0x0697a 0x12546 | 5 => fin3 0x01643 0x0697a 0x12587 | 7 => fin3 0x01643 0x0697a 0x12547 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_290,1070928352109740560)),(60,(c3_290,1070929451621364240)),(75,(c3_290,1070930551132926480)),(46,(c3_296,1070927806935154785)),(61,(c3_296,1070928906446778465)),(76,(c3_296,1070930005958340705)),(47,(c3_223,1070928351856959840)),(62,(c3_223,1070929451368522080)),(77,(c3_223,1070930550879101280)),(122,(c3_384,1070933849381548560)),(137,(c3_384,1070934944598209040)),(93,(c3_113,1070931586215642435)),(108,(c3_120,1070932720370455875)),(123,(c3_399,1070933849381548560)),(138,(c3_399,1070934944598209040)),(153,(c3_233,1070935498682544480)),(94,(c3_113,1070931586215642420)),(109,(c3_120,1070932720370455860)),(124,(c3_399,1070933849381487120)),(139,(c3_399,1070934944598147600)),(154,(c3_233,1070935498682483040)),(95,(c3_113,1070931586215642165)),(110,(c3_120,1070932720370455605)),(125,(c3_399,1070933849380442640)),(140,(c3_399,1070934944597103120)),(155,(c3_233,1070935498681438560))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_405 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,7),(1,2),(1,6),(1,7),(3,4),(3,5),(4,5),(6,8),(6,9),(7,8),(7,10),(9,10)]
  let t : Plan := sw 2 3 0 (fun | 1 => sw 0 4 1 (fun | 5 => fin3 0x03416 0x05317 0x687a9 | 6 => fin3 0x03417 0x13546 0x687a9 | 7 => fin3 0x03416 0x13547 0x687a9 | _ => .finish []) | 4 => sw 0 5 1 (fun | 4 => fin3 0x03516 0x04217 0x687a9 | 6 => fin3 0x03517 0x12456 0x687a9 | 7 => fin3 0x03516 0x12457 0x687a9 | _ => .finish []) | 5 => sw 0 4 1 (fun | 5 => fin3 0x03416 0x05217 0x687a9 | 6 => fin3 0x03417 0x12546 0x687a9 | 7 => fin3 0x03416 0x12547 0x687a9 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_291,1070928352109740560)),(60,(c3_291,1070929451621364240)),(75,(c3_291,1070930551132926480)),(46,(c3_291,1070928352109740545)),(61,(c3_291,1070929451621364225)),(76,(c3_291,1070930551132926465)),(47,(c3_347,1070928352109740320)),(62,(c3_347,1070929451621364000)),(77,(c3_347,1070930551132926240)),(122,(c3_383,1070933784889929990)),(137,(c3_384,1070934944598208770)),(152,(c3_384,1070935975138701570)),(93,(c3_112,1070931586215642435)),(108,(c3_112,1070932750135002435)),(123,(c3_210,1070933783631638790)),(138,(c3_212,1070934814423789830)),(153,(c3_212,1070935909623673095)),(94,(c3_112,1070931586215642420)),(109,(c3_112,1070932750135002420)),(124,(c3_210,1070933783631577350)),(139,(c3_212,1070934814423728390)),(154,(c3_212,1070935909623611655)),(95,(c3_112,1070931586215642165)),(110,(c3_112,1070932750135002165)),(125,(c3_210,1070933783630532870)),(140,(c3_212,1070934814422683910)),(155,(c3_212,1070935909622567175))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_406 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,10),(1,2),(1,6),(1,7),(3,4),(3,5),(4,5),(6,8),(6,9),(7,8),(8,9),(8,10)]
  let t : Plan := sw 3 9 4 (fun | 5 => sw 2 4 0 (fun | 1 => fin3 0x0168a 0x04596 0x14987 | 5 => fin3 0x01786 0x0498a 0x12596 | 9 => fin3 0x0168a 0x04596 0x12987 | _ => .finish []) | 6 => sw 2 4 5 (fun | 0 => fin3 0x01786 0x0498a 0x12536 | 1 => fin3 0x0168a 0x02536 0x14987 | 9 => fin3 0x0168a 0x02536 0x12987 | _ => .finish []) | 8 => sw 2 5 4 (fun | 0 => fin3 0x01786 0x0538a 0x12496 | 1 => fin3 0x0168a 0x02496 0x15387 | 3 => fin3 0x0168a 0x02496 0x12387 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_292,1070928352109740560)),(60,(c3_292,1070929451621364240)),(75,(c3_292,1070930551132926480)),(46,(c3_292,1070928146001641985)),(61,(c3_292,1070929245513265665)),(76,(c3_292,1070930345024827905)),(47,(c3_348,1070928352109740320)),(62,(c3_348,1070929451621364000)),(77,(c3_348,1070930551132926240)),(122,(c3_316,1070933771719817730)),(137,(c3_384,1070934940487792160)),(93,(c3_117,1070931586215642435)),(108,(c3_252,1070932709789153640)),(123,(c3_396,1070933849381548560)),(138,(c3_401,1070934944598209040)),(153,(c3_252,1070935806443796840)),(94,(c3_117,1070931586215642420)),(109,(c3_252,1070932709789092200)),(124,(c3_396,1070933849381487120)),(139,(c3_401,1070934944598147600)),(154,(c3_252,1070935806443735400)),(95,(c3_117,1070931586215642165)),(110,(c3_252,1070932709788047720)),(125,(c3_396,1070933849380442640)),(140,(c3_401,1070934944597103120)),(155,(c3_252,1070935806442690920))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_378 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,11),(1,2),(1,6),(1,7),(3,4),(3,5),(4,5),(6,8),(6,9),(7,8),(9,10),(10,11)]
  let t : Plan := sw 2 3 0 (fun | 1 => sw 4 8 3 (fun | 5 => fin3 0x01683 0x069ab 0x13587 | 6 => fin3 0x01783 0x069ab 0x13546 | 7 => fin3 0x01683 0x069ab 0x13547 | _ => .finish []) | 4 => sw 5 8 3 (fun | 4 => fin3 0x01683 0x069ab 0x12487 | 6 => fin3 0x01783 0x069ab 0x12456 | 7 => fin3 0x01683 0x069ab 0x12457 | _ => .finish []) | 5 => sw 4 8 3 (fun | 5 => fin3 0x01683 0x069ab 0x12587 | 6 => fin3 0x01783 0x069ab 0x12546 | 7 => fin3 0x01683 0x069ab 0x12547 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_276,1070796410714407440)),(60,(c3_276,1070814002900447760)),(75,(c3_276,1070831595086426640)),(46,(c3_324,1070796410714407440)),(61,(c3_324,1070814002900447760)),(76,(c3_324,1070831595086426640)),(151,(c3_315,1070915027392018785)),(47,(c3_335,1070796410714407200)),(62,(c3_335,1070814002900447520)),(77,(c3_335,1070831595086426400)),(122,(c3_379,1070884371358298640)),(137,(c3_385,1070901959249375760)),(152,(c3_386,1070919482715943440)),(93,(c3_099,1070846996834747715)),(108,(c3_392,1070866779440689680)),(123,(c3_395,1070884371358298640)),(138,(c3_400,1070901959249375760)),(153,(c3_402,1070919482715943440)),(168,(c3_255,1070934940571677200)),(94,(c3_099,1070846996834747700)),(109,(c3_392,1070866779440628240)),(124,(c3_395,1070884371358237200)),(139,(c3_400,1070901959249314320)),(154,(c3_402,1070919482715882000)),(169,(c3_255,1070934940571615760)),(95,(c3_099,1070846996834747445)),(110,(c3_392,1070866779439583760)),(125,(c3_395,1070884371357192720)),(140,(c3_400,1070901959248269840)),(155,(c3_402,1070919482714837520)),(170,(c3_255,1070934940570571280)),(142,(c3_403,1070901959249375760)),(157,(c3_404,1070919482715943440)),(172,(c3_405,1070935975390360080)),(158,(c3_406,1070919482715943440)),(173,(c3_386,1070927051018744160))]
  ⟨E,close E t (by decide +kernel) 12 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_119 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,9),(1,2),(3,4),(3,5),(3,8),(4,5),(4,6),(4,7),(4,8),(4,9)]
  let t : Plan := sw 1 3 2 (fun | 4 => sw 0 2 1 (fun | 6 => fin3 0x02147 0x03549 0x23846 | 7 => fin3 0x02146 0x03549 0x23847 | 9 => fin3 0x02146 0x03547 0x23849 | _ => .finish []) | 5 => fin3 0x01546 0x02347 0x03849 | 8 => fin3 0x01846 0x02347 0x03549 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_004,1070935636374270480)),(76,(c3_059,1070935705093681680)),(121,(c3_059,1070935910446805520)),(62,(c3_004,1070935636374270240)),(77,(c3_059,1070935705093681440)),(122,(c3_059,1070935910446805280))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_096 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,8),(0,9),(1,2),(1,7),(1,9),(3,4),(3,5),(3,7),(4,5),(6,7),(7,8)]
  let t : Plan := sw 1 3 2 (fun | 4 => fin3 0x01453 0x02376 0x08719 | 5 => fin3 0x01543 0x02376 0x08719 | 9 => sw 4 7 5 (fun | 1 => fin3 0x01432 0x03576 0x08739 | 6 => fin3 0x01732 0x03578 0x06439 | 8 => fin3 0x01732 0x03576 0x08439 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_016,1070935635585872400)),(76,(c3_016,1070935704036913680)),(62,(c3_047,1070935636374270240)),(77,(c3_047,1070935705093681440)),(94,(c3_094,1070935773812109840)),(124,(c3_094,1070935910714192400)),(139,(c3_047,1070935949906882880)),(95,(c3_094,1070935773811126800)),(125,(c3_094,1070935910713209360)),(140,(c3_047,1070935949906817360))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_408 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,10),(1,2),(1,7),(1,8),(1,9),(1,10),(3,4),(3,5),(4,5),(6,7),(6,8),(6,9)]
  let t : Plan := sw 3 7 1 (fun | 4 => sw 0 7 1 (fun | 2 => fin3 0x0681a 0x12769 0x13547 | 4 => sw 4 6 5 (fun | 7 => fin3 0x02174 0x0681a 0x13569 | 8 => fin3 0x02176 0x0481a 0x13569 | 9 => fin3 0x02176 0x0491a 0x13568 | _ => .finish []) | 10 => fin3 0x02186 0x13547 0x1967a | _ => .finish []) | 5 => sw 0 7 1 (fun | 2 => fin3 0x0681a 0x12769 0x13457 | 5 => sw 5 6 4 (fun | 7 => fin3 0x02175 0x0681a 0x13469 | 8 => fin3 0x02176 0x0581a 0x13469 | 9 => fin3 0x02176 0x0591a 0x13468 | _ => .finish []) | 10 => fin3 0x02186 0x13457 0x1967a | _ => .finish []) | 6 => sw 0 3 2 (fun | 4 => fin3 0x01354 0x0681a 0x12369 | 5 => fin3 0x01345 0x0681a 0x12369 | 10 => sw 4 6 5 (fun | 0 => fin3 0x01234 0x13568 0x1963a | 8 => fin3 0x01236 0x13569 0x1843a | 9 => fin3 0x01236 0x13568 0x1943a | _ => .finish []) | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_294,1070928352109740560)),(60,(c3_294,1070929451621364240)),(75,(c3_294,1070930551132926480)),(46,(c3_329,1070928352109740560)),(61,(c3_329,1070929451621364240)),(76,(c3_329,1070930551132926480)),(47,(c3_089,1070928278557305345)),(62,(c3_089,1070929378068867585)),(77,(c3_089,1070930477579446785)),(93,(c3_119,1070931586215642435)),(108,(c3_096,1070932749635039745)),(123,(c3_096,1070933849129890305)),(138,(c3_096,1070934944346550785)),(153,(c3_089,1070935975138701825)),(94,(c3_119,1070931586215642420)),(109,(c3_096,1070932749634978305)),(124,(c3_096,1070933849129828865)),(139,(c3_096,1070934944346489345)),(154,(c3_089,1070935975138640385)),(95,(c3_119,1070931586215642165)),(110,(c3_096,1070932749633933825)),(125,(c3_096,1070933849128784385)),(140,(c3_096,1070934944345444865)),(155,(c3_089,1070935975137595905))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_227 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(1,2),(1,4),(1,7),(2,6),(2,8),(3,4),(3,5),(3,8),(4,5),(4,6),(6,7)]
  let t : Plan := fin3 0x01453 0x02176 0x26438
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(77,(c3_147,1070935962791719200)),(108,(c3_024,1070935971347956755)),(110,(c3_203,1070935971360474435)),(127,(c3_156,1070935974818046240))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_410 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,9),(1,2),(1,3),(1,7),(2,6),(2,8),(3,4),(3,5),(3,6),(4,5),(6,7),(8,9)]
  let t : Plan := sw 0 3 2 (fun | 4 => fin3 0x01289 0x04536 0x13267 | 5 => fin3 0x01289 0x05436 0x13267 | 9 => sw 1 4 2 (fun | 0 => fin3 0x04536 0x13267 0x24398 | 5 => fin3 0x01326 0x15367 0x24398 | 7 => fin3 0x01326 0x24398 0x35476 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(60,(c3_282,1070935636374066480)),(75,(c3_282,1070935705093542960)),(62,(c3_282,1070935632347403570)),(77,(c3_282,1070935701066880050)),(123,(c3_109,1070935910708749635)),(138,(c3_109,1070935975135348035)),(109,(c3_204,1070935838468473905)),(124,(c3_227,1070935910965788690)),(139,(c3_227,1070935975390298640)),(110,(c3_204,1070935838451696945)),(125,(c3_227,1070935910964744210)),(140,(c3_227,1070935975389254160)),(127,(c3_231,1070935910965850625)),(142,(c3_231,1070935975390359585))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_234 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,7),(1,2),(1,6),(1,8),(2,7),(2,9),(3,4),(3,5),(3,9),(4,5),(6,7),(7,8)]
  let t : Plan := sw 4 6 1 (fun | 3 => fin3 0x01453 0x02187 0x27639 | 5 => fin3 0x01872 0x03567 0x12934 | 7 => fin3 0x01453 0x02187 0x27439 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_046,1070935619479741185)),(76,(c3_046,1070935683904250625)),(62,(c3_149,1070935636374270240)),(77,(c3_149,1070935705093681440)),(93,(c3_109,1070935773557097795)),(123,(c3_109,1070935910962496835)),(94,(c3_227,1070935773812109840)),(109,(c3_046,1070935825637778180)),(124,(c3_227,1070935910714192400)),(95,(c3_227,1070935773811126800)),(110,(c3_046,1070935821342810885)),(125,(c3_227,1070935910713209360)),(141,(c3_231,1070935975390360080)),(143,(c3_231,1070935966833979920))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_409 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,10),(1,2),(1,7),(1,8),(2,6),(2,9),(3,4),(3,5),(4,5),(6,7),(6,8),(9,10)]
  let t : Plan := sw 3 9 2 (fun | 4 => sw 7 4 1 (fun | 5 => fin3 0x0149a 0x02186 0x23576 | 6 => fin3 0x0149a 0x02186 0x23546 | 9 => fin3 0x01862 0x0679a 0x12354 | _ => .finish []) | 5 => sw 7 5 1 (fun | 4 => fin3 0x0159a 0x02186 0x23476 | 6 => fin3 0x0159a 0x02186 0x23456 | 9 => fin3 0x01862 0x0679a 0x12345 | _ => .finish []) | 10 => sw 4 7 1 (fun | 3 => fin3 0x01862 0x0673a 0x12354 | 5 => fin3 0x0143a 0x02186 0x23576 | 6 => fin3 0x0143a 0x02186 0x23546 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_295,1070928352109740560)),(60,(c3_295,1070929451621364240)),(75,(c3_295,1070930551132926480)),(46,(c3_121,1070928287681086785)),(61,(c3_121,1070929387192714545)),(76,(c3_121,1070930486704342065)),(47,(c3_295,1070928287685230610)),(62,(c3_295,1070929387196854290)),(77,(c3_295,1070930486708416530)),(93,(c3_121,1070931586215642435)),(108,(c3_410,1070932750138356240)),(123,(c3_410,1070933849381548560)),(138,(c3_234,1070934944346550290)),(153,(c3_234,1070935975138701840)),(94,(c3_121,1070931586215642420)),(109,(c3_410,1070932750138294800)),(124,(c3_410,1070933849381487120)),(139,(c3_234,1070934944346488850)),(154,(c3_234,1070935975138640400)),(95,(c3_121,1070931586215642165)),(110,(c3_410,1070932750137250320)),(125,(c3_410,1070933849380442640)),(140,(c3_234,1070934944345444370)),(155,(c3_234,1070935975137595920)),(142,(c3_391,1070934936293486610)),(157,(c3_391,1070935967085638160)),(143,(c3_391,1070934936041828370)),(158,(c3_391,1070935966833979920))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_086 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,9),(1,2),(1,3),(1,8),(3,4),(3,5),(4,5),(4,6),(4,7),(8,9)]
  let t : Plan := fin3 0x01346 0x02189 0x03547
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(62,(c3_005,1070935636374270240)),(77,(c3_034,1070935705093681440)),(124,(c3_059,1070935910446805520)),(139,(c3_044,1070935949906886960)),(125,(c3_064,1070935910933410320)),(140,(c3_046,1070935949906825520)),(126,(c3_087,1070935910965850640)),(127,(c3_087,1070935910714192400))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_095 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,9),(1,2),(1,8),(1,9),(3,4),(3,5),(3,8),(4,5),(4,6),(4,7)]
  let t : Plan := sw 0 4 1 (fun | 2 => fin3 0x03546 0x07419 0x12438 | 5 => fin3 0x02146 0x03819 0x05347 | 9 => fin3 0x02146 0x03547 0x18349 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_004,1070935636374270480)),(76,(c3_016,1070935705093681680)),(62,(c3_010,1070935636374270240)),(77,(c3_046,1070935705093681440)),(139,(c3_010,1070935949906882880)),(140,(c3_046,1070935949906817360)),(126,(c3_023,1070935901886230880)),(127,(c3_023,1070935897591263600))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_118 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,10),(1,2),(3,4),(3,5),(3,8),(4,5),(4,6),(4,7),(8,9),(9,10)]
  let t : Plan := sw 1 3 2 (fun | 4 => sw 0 2 1 (fun | 6 => fin3 0x02147 0x0389a 0x23546 | 7 => fin3 0x02146 0x0389a 0x23547 | 10 => fin3 0x02146 0x03547 0x2389a | _ => .finish []) | 5 => fin3 0x01546 0x02347 0x0389a | 8 => fin3 0x0189a 0x02346 0x03547 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_003,1070929451621364240)),(76,(c3_058,1070930551132926480)),(121,(c3_086,1070933849381548560)),(136,(c3_095,1070934944598209040)),(62,(c3_003,1070929451621364000)),(77,(c3_058,1070930551132926240)),(122,(c3_086,1070933849381548320)),(137,(c3_095,1070934944598208800)),(139,(c3_119,1070934944598209040)),(154,(c3_082,1070935975387006260)),(140,(c3_120,1070934944598209040)),(155,(c3_121,1070935975390360080)),(126,(c3_105,1070933626897969680)),(141,(c3_122,1070934944598209040)),(127,(c3_105,1070933558178558480)),(142,(c3_122,1070934944346550800))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_412 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,9),(1,2),(1,3),(1,7),(3,4),(3,5),(3,6),(4,5),(4,8),(4,9),(6,7),(6,8)]
  let t : Plan := fin3 0x01349 0x02176 0x35486
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(75,(c3_278,1070935674777583920)),(121,(c3_030,1070935881449555505)),(62,(c3_285,1070935631788849410)),(77,(c3_351,1070935705093681440)),(122,(c3_227,1070935910965788690)),(109,(c3_087,1070935838484862260)),(110,(c3_206,1070935838451369270)),(142,(c3_172,1070935962738103815))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_240 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(1,2),(1,4),(1,7),(3,4),(3,5),(3,7),(4,5),(4,6),(6,7),(6,8),(7,8)]
  let t : Plan := fin3 0x01453 0x02176 0x34687
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(77,(c3_156,1070935962791719200)),(122,(c3_156,1070935974818046240)),(125,(c3_156,1070935973959201875))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_239 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(1,2),(1,4),(1,7),(3,4),(3,5),(3,8),(4,5),(4,6),(6,7),(6,9),(8,9)]
  let t : Plan := fin3 0x01453 0x02176 0x34698
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_047,1070935881440116785)),(136,(c3_087,1070935949788268385)),(77,(c3_155,1070935705093681440)),(122,(c3_217,1070935910965850130)),(137,(c3_227,1070935975390360080)),(108,(c3_028,1070935838472406035)),(110,(c3_205,1070935838484923715)),(140,(c3_172,1070935949531690580)),(127,(c3_240,1070935910965850640))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_251 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,7),(1,2),(1,6),(1,8),(3,4),(3,5),(3,6),(4,5),(6,7),(6,9),(7,8),(7,9)]
  let t : Plan := sw 4 8 1 (fun | 3 => fin3 0x01453 0x02167 0x36978 | 5 => fin3 0x01697 0x02143 0x35876 | 7 => fin3 0x01453 0x02167 0x34796 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_087,1070935606195348785)),(76,(c3_087,1070935674914825265)),(62,(c3_172,1070935636374270240)),(77,(c3_172,1070935705093681440)),(137,(c3_231,1070935975390360080)),(123,(c3_115,1070935910962496835)),(109,(c3_087,1070935842511455540)),(124,(c3_240,1070935910714192400)),(139,(c3_172,1070935949799929670)),(110,(c3_087,1070935842511455285)),(125,(c3_240,1070935910713209360)),(140,(c3_172,1070935949799864150))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_411 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,10),(1,2),(1,3),(1,7),(3,4),(3,5),(3,6),(4,5),(6,7),(6,8),(8,9),(9,10)]
  let t : Plan := sw 0 3 2 (fun | 4 => fin3 0x01354 0x0689a 0x12367 | 5 => fin3 0x01345 0x0689a 0x12367 | 10 => sw 4 6 5 (fun | 0 => fin3 0x01234 0x13567 0x3689a | 7 => fin3 0x01356 0x12347 0x3689a | 8 => fin3 0x01236 0x13567 0x3489a | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(60,(c3_281,1070929451621160240)),(75,(c3_281,1070930551132787760)),(121,(c3_088,1070933300330379105)),(136,(c3_096,1070934944346550785)),(62,(c3_350,1070929451621364000)),(77,(c3_350,1070930551132926240)),(122,(c3_410,1070933849381548560)),(137,(c3_399,1070934802511968770)),(138,(c3_122,1070934803666179395)),(153,(c3_116,1070935975135348035)),(109,(c3_200,1070932613216142390)),(124,(c3_393,1070933784953623860)),(139,(c3_412,1070934944598209040)),(154,(c3_239,1070935910965789200)),(110,(c3_200,1070932613199365430)),(125,(c3_393,1070933784953623605)),(140,(c3_412,1070934944597226000)),(155,(c3_239,1070935910964744720)),(142,(c3_251,1070934815749190145)),(157,(c3_230,1070935498917425265))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_246 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,7),(1,2),(1,6),(1,8),(3,4),(3,5),(3,9),(4,5),(4,7),(4,9),(6,7),(7,8)]
  let t : Plan := sw 4 6 1 (fun | 3 => fin3 0x01453 0x02187 0x36749 | 5 => fin3 0x01493 0x02187 0x34765 | 9 => fin3 0x01453 0x02187 0x34769 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_135,1070935606342087440)),(76,(c3_047,1070935675029241905)),(136,(c3_047,1070935949906886705)),(62,(c3_149,1070935636374270240)),(77,(c3_166,1070935705093681440)),(137,(c3_166,1070935962791719200)),(93,(c3_048,1070935769735108355)),(123,(c3_048,1070935898584127235)),(95,(c3_172,1070935743641761605)),(125,(c3_172,1070935880543844165)),(141,(c3_172,1070935949799929670)),(143,(c3_172,1070935949263058760))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_413 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,10),(1,2),(1,7),(1,8),(3,4),(3,5),(3,6),(3,9),(4,5),(6,7),(6,8),(9,10)]
  let t : Plan := sw 1 4 3 (fun | 0 => sw 0 7 1 (fun | 2 => fin3 0x01354 0x0639a 0x12768 | 4 => fin3 0x0139a 0x02186 0x35476 | 10 => fin3 0x01354 0x02186 0x367a9 | _ => .finish []) | 2 => sw 2 7 0 (fun | 1 => fin3 0x01867 0x0639a 0x12453 | 4 => fin3 0x0139a 0x06817 0x35476 | 6 => fin3 0x0139a 0x06817 0x24536 | _ => .finish []) | 5 => fin3 0x0139a 0x02176 0x15368 | 7 => fin3 0x0139a 0x02186 0x35476 | 8 => fin3 0x0139a 0x02176 0x35486 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(60,(c3_297,1070929451621364240)),(75,(c3_297,1070930551132926480)),(46,(c3_272,1070928287685231105)),(61,(c3_330,1070929451621364240)),(76,(c3_330,1070930551132926480)),(136,(c3_096,1070934944346550785)),(47,(c3_295,1070928287685230610)),(62,(c3_352,1070929451621364000)),(77,(c3_352,1070930551132926240)),(137,(c3_233,1070934944346550290)),(109,(c3_393,1070932685710431555)),(124,(c3_393,1070933784953623875)),(154,(c3_246,1070935975138640400)),(110,(c3_393,1070932685710431315)),(125,(c3_393,1070933784953623635)),(155,(c3_246,1070935975137595920)),(142,(c3_355,1070934782105700150)),(157,(c3_388,1070935494890893680)),(143,(c3_355,1070934713386223670)),(158,(c3_388,1070935490595926400))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_414 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,10),(1,2),(1,7),(1,8),(3,4),(3,5),(3,9),(3,10),(4,5),(6,7),(6,8),(6,9)]
  let t : Plan := sw 4 7 1 (fun | 3 => sw 6 1 2 (fun | 4 => fin3 0x01862 0x0673a 0x35469 | 7 => fin3 0x01862 0x0693a 0x14537 | 9 => fin3 0x01862 0x0673a 0x14539 | _ => .finish []) | 5 => fin3 0x0143a 0x02186 0x35769 | 6 => fin3 0x0143a 0x02186 0x35469 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(60,(c3_298,1070929451621364240)),(75,(c3_298,1070930551132926480)),(46,(c3_329,1070928352109740560)),(61,(c3_331,1070929451621364240)),(76,(c3_331,1070930551132926480)),(136,(c3_078,1070934403717541985)),(47,(c3_290,1070928278804843010)),(62,(c3_354,1070929451621364000)),(77,(c3_354,1070930551132926240)),(137,(c3_234,1070934944346550290)),(108,(c3_122,1070932677657367875)),(123,(c3_122,1070933772874028355)),(94,(c3_095,1070931586215642420)),(109,(c3_412,1070932750138294800)),(124,(c3_412,1070933849381487120)),(95,(c3_095,1070931586215642165)),(110,(c3_412,1070932750137250320)),(125,(c3_412,1070933849380442640)),(157,(c3_387,1070935494890893680)),(158,(c3_387,1070935490595926400))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_258 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,7),(1,2),(1,6),(1,8),(3,4),(3,5),(3,9),(4,5),(6,7),(7,8),(7,10),(9,10)]
  let t : Plan := sw 4 6 1 (fun | 3 => fin3 0x01453 0x02187 0x367a9 | 5 => sw 3 1 2 (fun | 5 => fin3 0x01432 0x039a7 0x15678 | 8 => fin3 0x01432 0x03567 0x387a9 | 9 => fin3 0x01432 0x03567 0x187a9 | _ => .finish []) | 7 => fin3 0x01453 0x02187 0x347a9 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_142,1070929387196646675)),(76,(c3_142,1070930486708274195)),(136,(c3_089,1070934944598209025)),(151,(c3_195,1070935498917426960)),(62,(c3_180,1070929451621364000)),(77,(c3_180,1070930551132926240)),(137,(c3_223,1070934944598208530)),(152,(c3_234,1070935975390360080)),(93,(c3_116,1070931585963984195)),(123,(c3_116,1070933784953685315)),(94,(c3_239,1070931650643505680)),(109,(c3_086,1070932750135002420)),(124,(c3_239,1070933849129890320)),(154,(c3_246,1070935975390360080)),(95,(c3_239,1070931650642522640)),(110,(c3_086,1070932750135002165)),(125,(c3_239,1070933849128907280)),(155,(c3_246,1070935975389377040)),(141,(c3_251,1070934944598209040)),(143,(c3_251,1070934936041828880))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_415 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,10),(1,2),(1,7),(1,8),(3,4),(3,5),(4,5),(6,7),(6,8),(6,9),(7,9),(7,10)]
  let t : Plan := sw 3 8 1 (fun | 4 => sw 0 8 1 (fun | 2 => fin3 0x0697a 0x12867 0x13548 | 4 => sw 7 3 10 (fun | 5 => fin3 0x0213a 0x04576 0x17968 | 6 => fin3 0x02136 0x0453a 0x17968 | 9 => fin3 0x02176 0x0453a 0x13968 | _ => .finish []) | 10 => fin3 0x02176 0x13548 0x68a79 | _ => .finish []) | 5 => sw 0 8 1 (fun | 2 => fin3 0x0697a 0x12867 0x13458 | 5 => sw 7 3 10 (fun | 4 => fin3 0x0213a 0x05476 0x17968 | 6 => fin3 0x02136 0x0543a 0x17968 | 9 => fin3 0x02176 0x0543a 0x13968 | _ => .finish []) | 10 => fin3 0x02176 0x13458 0x68a79 | _ => .finish []) | 6 => sw 4 10 0 (fun | 3 => fin3 0x01354 0x02176 0x3697a | 5 => fin3 0x01796 0x02134 0x35a76 | 7 => fin3 0x01354 0x02176 0x34796 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_122,1070927798498452800)),(60,(c3_122,1070928898010080560)),(75,(c3_122,1070929997521708080)),(46,(c3_122,1070927806534677825)),(61,(c3_122,1070928906046305585)),(76,(c3_122,1070930005557933105)),(47,(c3_355,1070928352109740320)),(62,(c3_355,1070929451621364000)),(77,(c3_355,1070930551132926240)),(137,(c3_391,1070934936293486610)),(93,(c3_122,1070931586215642435)),(108,(c3_122,1070932677657367875)),(123,(c3_251,1070933784957039105)),(138,(c3_355,1070934782105700150)),(153,(c3_251,1070935975138701840)),(94,(c3_122,1070931586215642420)),(109,(c3_122,1070932677657367860)),(124,(c3_251,1070933784956977665)),(139,(c3_355,1070934782105696070)),(154,(c3_251,1070935975138640400)),(95,(c3_122,1070931586215642165)),(110,(c3_122,1070932677657367605)),(125,(c3_251,1070933784955933185)),(140,(c3_355,1070934782105630550)),(155,(c3_251,1070935975137595920)),(158,(c3_389,1070935947909281670))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_407 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,11),(1,2),(1,7),(1,8),(3,4),(3,5),(4,5),(6,7),(6,8),(6,9),(9,10),(10,11)]
  let t : Plan := sw 2 3 0 (fun | 1 => sw 4 7 3 (fun | 1 => fin3 0x01453 0x069ab 0x13768 | 5 => fin3 0x01753 0x069ab 0x13768 | 6 => sw 1 6 3 (fun | 4 => fin3 0x01453 0x069ab 0x17368 | 7 => fin3 0x01863 0x069ab 0x35467 | 9 => fin3 0x019ab 0x03546 0x17368 | _ => .finish []) | _ => .finish []) | 4 => sw 1 2 0 (fun | 4 => sw 3 6 5 (fun | 7 => fin3 0x02173 0x069ab 0x14568 | 8 => fin3 0x02183 0x069ab 0x14567 | 9 => fin3 0x02176 0x039ab 0x14568 | _ => .finish []) | 7 => fin3 0x02453 0x069ab 0x12768 | 8 => fin3 0x02453 0x069ab 0x12867 | _ => .finish []) | 5 => sw 1 2 0 (fun | 5 => sw 3 6 4 (fun | 7 => fin3 0x02173 0x069ab 0x15468 | 8 => fin3 0x02183 0x069ab 0x15467 | 9 => fin3 0x02176 0x039ab 0x15468 | _ => .finish []) | 7 => fin3 0x02543 0x069ab 0x12768 | 8 => fin3 0x02543 0x069ab 0x12867 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_293,1070796410714407440)),(60,(c3_293,1070814002900447760)),(75,(c3_293,1070831595086426640)),(46,(c3_328,1070796410714407440)),(61,(c3_328,1070814002900447760)),(76,(c3_328,1070831595086426640)),(136,(c3_315,1070900928457224705)),(151,(c3_408,1070919482715943440)),(47,(c3_349,1070796410714407200)),(62,(c3_349,1070814002900447520)),(77,(c3_349,1070831595086426400)),(137,(c3_409,1070901959249375760)),(152,(c3_404,1070917210325924610)),(93,(c3_118,1070846996834747715)),(108,(c3_411,1070866779440689680)),(123,(c3_411,1070884371358298640)),(138,(c3_413,1070901959249375760)),(153,(c3_414,1070919482715943440)),(168,(c3_258,1070934944346550800)),(94,(c3_118,1070846996834747700)),(109,(c3_411,1070866779440628240)),(124,(c3_411,1070884371358237200)),(139,(c3_413,1070901959249314320)),(154,(c3_414,1070919482715882000)),(169,(c3_258,1070934944346489360)),(95,(c3_118,1070846996834747445)),(110,(c3_411,1070866779439583760)),(125,(c3_411,1070884371357192720)),(140,(c3_413,1070901959248269840)),(155,(c3_414,1070919482714837520)),(170,(c3_258,1070934944345444880)),(157,(c3_415,1070919482715943440)),(172,(c3_386,1070927115678134640)),(158,(c3_415,1070919478689411600)),(173,(c3_386,1070927046958657920))]
  ⟨E,close E t (by decide +kernel) 12 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_080 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,6),(0,7),(1,2),(1,6),(1,7),(3,4),(3,5),(3,8),(4,5),(4,9),(8,9)]
  let t : Plan := sw 0 3 1 (fun | 2 => fin3 0x03216 0x04317 0x35498 | 5 => sw 0 5 2 (fun | 3 => fin3 0x04316 0x05217 0x35498 | 6 => fin3 0x03894 0x05217 0x13456 | 7 => fin3 0x03894 0x05216 0x13457 | _ => .finish []) | 6 => fin3 0x02134 0x03617 0x35498 | 7 => fin3 0x02134 0x03716 0x35498 | 8 => sw 2 5 0 (fun | 1 => fin3 0x03498 0x04516 0x05317 | 3 => fin3 0x03216 0x04317 0x05498 | 4 => fin3 0x03498 0x04216 0x05317 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_012,1070935705093681680)),(121,(c3_011,1070935910446805505)),(136,(c3_011,1070935974871253505)),(77,(c3_025,1070935705093681440)),(122,(c3_048,1070935910883082800)),(137,(c3_048,1070935975307588160)),(95,(c3_025,1070935773808963920)),(110,(c3_025,1070935842511663440)),(126,(c3_048,1070935910878889520)),(141,(c3_048,1070935975303394880)),(127,(c3_048,1070935910610454320)),(142,(c3_048,1070935975034959680))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_125 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,6),(0,8),(1,2),(3,4),(3,5),(3,9),(4,5),(4,10),(6,7),(7,8),(9,10)]
  let t : Plan := sw 1 3 2 (fun | 4 => sw 5 7 3 (fun | 4 => fin3 0x01476 0x02378 0x039a4 | 6 => fin3 0x01456 0x02378 0x039a4 | 8 => fin3 0x01458 0x02376 0x039a4 | _ => .finish []) | 5 => sw 7 9 6 (fun | 3 => fin3 0x01543 0x02378 0x04a96 | 8 => fin3 0x01543 0x02396 0x04a98 | 10 => fin3 0x01543 0x02396 0x04a78 | _ => .finish []) | 9 => sw 5 7 3 (fun | 4 => fin3 0x019a4 0x02376 0x03478 | 6 => fin3 0x019a4 0x02378 0x03456 | 8 => fin3 0x019a4 0x02376 0x03458 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_066,1070930551132926480)),(106,(c3_080,1070932750138356240)),(136,(c3_043,1070934403718660400)),(151,(c3_043,1070935498935316800)),(77,(c3_066,1070930551132926240)),(107,(c3_080,1070932750138356000)),(137,(c3_043,1070934334999183920)),(152,(c3_043,1070935430215840320)),(108,(c3_082,1070932685710492995)),(109,(c3_082,1070932750135002420)),(95,(c3_110,1070931650642522640)),(110,(c3_121,1070932750137373200)),(125,(c3_110,1070933849128907280)),(141,(c3_116,1070934802662961680)),(156,(c3_116,1070935902157750800)),(142,(c3_113,1070934815497470480)),(157,(c3_113,1070935910714192400)),(143,(c3_116,1070934665760879120)),(158,(c3_116,1070935765255668240))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_209 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,6),(1,7),(2,6),(2,7),(3,4),(3,5),(3,8),(4,5),(4,9),(8,9)]
  let t : Plan := sw 1 3 2 (fun | 4 => fin3 0x01623 0x02714 0x35498 | 5 => sw 2 3 4 (fun | 6 => fin3 0x01542 0x03894 0x16327 | 7 => fin3 0x01542 0x03894 0x16237 | 8 => fin3 0x01623 0x02894 0x15427 | _ => .finish []) | 6 => fin3 0x01723 0x02634 0x35498 | 7 => fin3 0x01623 0x02734 0x35498 | 8 => sw 3 6 0 (fun | 1 => fin3 0x01726 0x02354 0x13498 | 4 => fin3 0x01726 0x02354 0x16498 | 5 => fin3 0x01894 0x02716 0x23456 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_025,1070935705093681665)),(121,(c3_023,1070935910446805505)),(136,(c3_023,1070935974871253505)),(77,(c3_025,1070935705093681410)),(122,(c3_023,1070935910446805250)),(137,(c3_023,1070935974871253250)),(93,(c3_040,1070935756664938515)),(108,(c3_040,1070935825384349715)),(94,(c3_040,1070935756915548180)),(109,(c3_040,1070935825634959380)),(95,(c3_204,1070935773811126800)),(110,(c3_204,1070935842513826320)),(126,(c3_202,1070935910444446230)),(141,(c3_202,1070935974867911190)),(127,(c3_202,1070935910427669015)),(142,(c3_202,1070935974851133975))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_225 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,4),(1,7),(2,8),(2,9),(3,4),(3,5),(3,8),(4,5),(4,6),(6,7)]
  let t : Plan := sw 6 9 0 (fun | 2 => fin3 0x01453 0x02176 0x26438 | 4 => fin3 0x01453 0x02176 0x28349 | 7 => fin3 0x01792 0x03546 0x12834 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_030,1070935773809029440)),(77,(c3_146,1070935705093681440)),(92,(c3_087,1070935773694609170)),(108,(c3_023,1070935838488134675)),(139,(c3_045,1070935962775790340)),(110,(c3_202,1070935838484923715)),(140,(c3_163,1070935975389253890)),(126,(c3_226,1070935910965850640)),(141,(c3_227,1070935975390360080)),(127,(c3_172,1070935893482211105)),(142,(c3_228,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_417 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,10),(1,2),(1,6),(1,9),(3,4),(3,5),(3,6),(3,7),(4,5),(6,8),(7,8),(9,10)]
  let t : Plan := sw 2 4 0 (fun | 1 => sw 0 8 1 (fun | 4 => fin3 0x0619a 0x14368 0x35487 | 7 => fin3 0x04537 0x0619a 0x14368 | 10 => fin3 0x04536 0x14378 0x168a9 | _ => .finish []) | 3 => sw 0 8 1 (fun | 4 => fin3 0x0619a 0x12368 0x35487 | 7 => fin3 0x04537 0x0619a 0x12368 | 10 => fin3 0x04536 0x12378 0x168a9 | _ => .finish []) | 5 => sw 1 8 0 (fun | 2 => fin3 0x04368 0x0619a 0x25378 | 7 => fin3 0x04368 0x0619a 0x12537 | 9 => fin3 0x04378 0x0689a 0x12536 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(60,(c3_286,1070929451621160240)),(75,(c3_286,1070930551132787760)),(105,(c3_088,1070932204862060640)),(61,(c3_286,1070929387196646705)),(76,(c3_286,1070930486708274225)),(106,(c3_088,1070932200818751585)),(47,(c3_110,1070928287428379970)),(62,(c3_216,1070929451620180320)),(77,(c3_216,1070930551130759520)),(107,(c3_410,1070932750138356000)),(122,(c3_232,1070933647971070470)),(138,(c3_105,1070934918856840515)),(153,(c3_105,1070935949650036035)),(124,(c3_209,1070933784936907830)),(139,(c3_225,1070934403717480545)),(154,(c3_225,1070935498934141280)),(125,(c3_209,1070933784920130870)),(140,(c3_225,1070934403716436065)),(155,(c3_225,1070935498933096800)),(142,(c3_399,1070934944598209040)),(157,(c3_399,1070935975390360065)),(143,(c3_387,1070934403465883745)),(158,(c3_387,1070935498682544480))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_229 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,6),(1,7),(2,8),(2,9),(3,4),(3,5),(3,8),(4,5),(4,6),(4,7)]
  let t : Plan := sw 0 5 1 (fun | 2 => fin3 0x03829 0x12546 0x15347 | 4 => fin3 0x02164 0x03829 0x15347 | 9 => sw 4 3 0 (fun | 6 => fin3 0x02154 0x16347 0x28359 | 7 => fin3 0x02154 0x16437 0x28359 | 8 => fin3 0x02164 0x15347 0x28459 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_048,1070935700480271105)),(62,(c3_135,1070935636374270240)),(77,(c3_140,1070935694606088480)),(139,(c3_046,1070935962791518980)),(140,(c3_165,1070935975357796610)),(126,(c3_173,1070935901552051745)),(141,(c3_228,1070935973796524640)),(127,(c3_173,1070935897257084705)),(142,(c3_228,1070935973779747440))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_418 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,10),(1,2),(1,6),(1,9),(3,4),(3,5),(3,7),(3,8),(4,5),(6,7),(6,8),(9,10)]
  let t : Plan := sw 2 4 0 (fun | 1 => sw 0 6 4 (fun | 7 => fin3 0x01437 0x0619a 0x35468 | 8 => fin3 0x01438 0x0619a 0x35467 | 10 => fin3 0x019a6 0x14376 0x35468 | _ => .finish []) | 3 => sw 0 6 7 (fun | 4 => fin3 0x01237 0x0619a 0x35468 | 8 => fin3 0x01237 0x04538 0x0619a | 10 => fin3 0x019a6 0x04537 0x12386 | _ => .finish []) | 5 => sw 1 6 7 (fun | 2 => fin3 0x01734 0x0619a 0x25386 | 8 => fin3 0x01734 0x0619a 0x12538 | 9 => fin3 0x0169a 0x04386 0x12537 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_272,1070928352109740560)),(60,(c3_297,1070929451621160240)),(75,(c3_297,1070930551132787760)),(46,(c3_272,1070928287685231105)),(61,(c3_297,1070929387196646705)),(76,(c3_297,1070930486708274225)),(47,(c3_121,1070928287680038210)),(62,(c3_219,1070929451620180320)),(77,(c3_219,1070930551130759520)),(107,(c3_232,1070932617178920450)),(122,(c3_232,1070933647971071490)),(138,(c3_120,1070934919108498755)),(153,(c3_120,1070935949901694275)),(94,(c3_080,1070931586215642420)),(139,(c3_229,1070934403717480545)),(154,(c3_229,1070935498934141280)),(95,(c3_080,1070931586215642165)),(140,(c3_229,1070934403716436065)),(155,(c3_229,1070935498933096800)),(142,(c3_388,1070934403717541985)),(157,(c3_388,1070935498934202720)),(143,(c3_388,1070934403465883745)),(158,(c3_388,1070935498682544480))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_224 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,10),(1,2),(1,6),(1,8),(2,9),(2,10),(3,4),(3,5),(3,9),(4,5),(6,7),(7,8)]
  let t : Plan := sw 2 3 1 (fun | 4 => sw 10 7 0 (fun | 2 => fin3 0x01672 0x03187 0x24539 | 6 => fin3 0x016a2 0x03187 0x24539 | 8 => fin3 0x018a2 0x03167 0x24539 | _ => .finish []) | 5 => sw 10 7 0 (fun | 2 => fin3 0x01672 0x03187 0x25439 | 6 => fin3 0x016a2 0x03187 0x25439 | 8 => fin3 0x018a2 0x03167 0x25439 | _ => .finish []) | 10 => sw 4 7 3 (fun | 5 => fin3 0x01673 0x0293a 0x13578 | 6 => fin3 0x01873 0x0293a 0x13546 | 8 => fin3 0x01673 0x0293a 0x13548 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(105,(c3_078,1070932750138356240)),(61,(c3_043,1070929108024304385)),(76,(c3_043,1070930138816455425)),(62,(c3_145,1070929451621364000)),(77,(c3_145,1070930551132926240)),(107,(c3_195,1070932750138356000)),(93,(c3_105,1070931585963984195)),(108,(c3_120,1070932685710492995)),(123,(c3_105,1070933784953685315)),(94,(c3_225,1070931650643505680)),(109,(c3_229,1070932750138356240)),(124,(c3_225,1070933849129890320)),(154,(c3_162,1070935962791657730)),(95,(c3_225,1070931650642522640)),(110,(c3_229,1070932750137373200)),(125,(c3_225,1070933849128907280)),(155,(c3_162,1070935958496694530)),(141,(c3_230,1070934944598209040)),(156,(c3_232,1070935975390360080)),(142,(c3_233,1070934944598209040)),(157,(c3_234,1070935975390360080)),(143,(c3_230,1070934936041828880)),(158,(c3_232,1070935966833979920))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_416 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,11),(1,2),(1,6),(1,10),(3,4),(3,5),(4,5),(6,7),(6,9),(7,8),(8,9),(10,11)]
  let t : Plan := sw 0 6 2 (fun | 7 => sw 2 3 6 (fun | 1 => sw 4 11 3 (fun | 0 => fin3 0x01354 0x06987 0x163ba | 5 => fin3 0x0135b 0x06987 0x163ba | 10 => fin3 0x0163b 0x06987 0x1354a | _ => .finish []) | 4 => sw 5 11 3 (fun | 0 => fin3 0x01245 0x06987 0x163ba | 4 => fin3 0x0124b 0x06987 0x163ba | 10 => fin3 0x0163b 0x06987 0x1245a | _ => .finish []) | 5 => sw 4 11 3 (fun | 0 => fin3 0x01254 0x06987 0x163ba | 5 => fin3 0x0125b 0x06987 0x163ba | 10 => fin3 0x0163b 0x06987 0x1254a | _ => .finish []) | _ => .finish []) | 9 => sw 2 3 6 (fun | 1 => sw 4 11 3 (fun | 0 => fin3 0x01354 0x06789 0x163ba | 5 => fin3 0x0135b 0x06789 0x163ba | 10 => fin3 0x0163b 0x06789 0x1354a | _ => .finish []) | 4 => sw 5 11 3 (fun | 0 => fin3 0x01245 0x06789 0x163ba | 4 => fin3 0x0124b 0x06789 0x163ba | 10 => fin3 0x0163b 0x06789 0x1245a | _ => .finish []) | 5 => sw 4 11 3 (fun | 0 => fin3 0x01254 0x06789 0x163ba | 5 => fin3 0x0125b 0x06789 0x163ba | 10 => fin3 0x0163b 0x06789 0x1254a | _ => .finish []) | _ => .finish []) | 11 => sw 0 3 6 (fun | 1 => sw 4 8 3 (fun | 5 => fin3 0x126ba 0x13876 0x35896 | 7 => fin3 0x126ba 0x13896 0x35476 | 9 => fin3 0x126ba 0x13876 0x35496 | _ => .finish []) | 4 => sw 8 4 0 (fun | 5 => fin3 0x01678 0x126ba 0x35896 | 7 => fin3 0x01698 0x126ba 0x35476 | 9 => fin3 0x01678 0x126ba 0x35496 | _ => .finish []) | 5 => sw 8 5 0 (fun | 4 => fin3 0x01678 0x126ba 0x34896 | 7 => fin3 0x01698 0x126ba 0x34576 | 9 => fin3 0x01678 0x126ba 0x34596 | _ => .finish []) | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_299,1070796410714407440)),(60,(c3_299,1070814002900447760)),(75,(c3_299,1070831595086426640)),(120,(c3_315,1070884371358298640)),(46,(c3_299,1070795379922256385)),(61,(c3_299,1070812972108296705)),(76,(c3_299,1070830564294275585)),(121,(c3_315,1070883340566147585)),(47,(c3_215,1070796410713284960)),(62,(c3_215,1070814002899263840)),(77,(c3_215,1070831595084259680)),(107,(c3_385,1070866779440689440)),(122,(c3_409,1070884371358298400)),(137,(c3_385,1070901955222843680)),(93,(c3_125,1070848156475917635)),(108,(c3_417,1070866779440689680)),(123,(c3_418,1070884371358298640)),(138,(c3_417,1070901955222843920)),(153,(c3_224,1070909729130426465)),(168,(c3_224,1070927252596994400)),(94,(c3_125,1070848156475917620)),(109,(c3_417,1070866779440628240)),(124,(c3_418,1070884371358237200)),(139,(c3_417,1070901955222782480)),(154,(c3_224,1070909729130365025)),(169,(c3_224,1070927252596932960)),(95,(c3_125,1070848156475917365)),(110,(c3_417,1070866779439583760)),(125,(c3_418,1070884371357192720)),(140,(c3_417,1070901955221738000)),(155,(c3_224,1070909729129320545)),(170,(c3_224,1070927252595888480)),(157,(c3_386,1070909725103894625)),(172,(c3_386,1070927248570462560)),(158,(c3_404,1070919478689411600)),(173,(c3_404,1070935971363828225)),(159,(c3_386,1070909724600578145)),(174,(c3_386,1070927248067146080))]
  ⟨E,close E t (by decide +kernel) 12 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_079 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,9),(1,2),(1,6),(1,7),(3,4),(3,5),(3,8),(4,5),(4,8),(4,9)]
  let t : Plan := sw 2 3 1 (fun | 4 => sw 1 5 0 (fun | 4 => fin3 0x02416 0x03849 0x05317 | 6 => fin3 0x02456 0x03849 0x05317 | 7 => fin3 0x02457 0x03849 0x05316 | _ => .finish []) | 5 => sw 1 8 0 (fun | 4 => fin3 0x02543 0x06138 0x07149 | 6 => fin3 0x02543 0x06849 0x07138 | 7 => fin3 0x02543 0x06138 0x07849 | _ => .finish []) | 8 => sw 1 5 0 (fun | 4 => fin3 0x02843 0x05316 0x07149 | 6 => fin3 0x02843 0x05317 0x06549 | 7 => fin3 0x02843 0x05316 0x07549 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_004,1070935636374270480)),(76,(c3_011,1070935705093681680)),(121,(c3_011,1070935910446805520)),(62,(c3_014,1070935636374270240)),(77,(c3_023,1070935705093681440)),(122,(c3_023,1070935910446805280)),(94,(c3_014,1070935773809029440)),(109,(c3_014,1070935842511728960)),(95,(c3_023,1070935773808963920)),(110,(c3_023,1070935842511663440)),(126,(c3_023,1070935910442611040)),(127,(c3_023,1070935910425833840))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_123 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,8),(0,10),(1,2),(3,4),(3,5),(3,9),(4,5),(4,9),(4,10),(6,7),(7,8)]
  let t : Plan := sw 1 3 2 (fun | 4 => sw 5 7 3 (fun | 4 => fin3 0x01476 0x02378 0x0394a | 6 => fin3 0x01456 0x02378 0x0394a | 8 => fin3 0x01458 0x02376 0x0394a | _ => .finish []) | 5 => sw 9 7 4 (fun | 3 => fin3 0x01543 0x02376 0x0874a | 6 => fin3 0x01543 0x02396 0x0874a | 8 => fin3 0x01543 0x02398 0x0674a | _ => .finish []) | 9 => sw 5 7 4 (fun | 3 => fin3 0x01943 0x02376 0x0874a | 6 => fin3 0x01943 0x02356 0x0874a | 8 => fin3 0x01943 0x02358 0x0674a | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_013,1070929451621364240)),(76,(c3_063,1070930551132926480)),(106,(c3_079,1070932750138356240)),(136,(c3_063,1070934931999568400)),(62,(c3_013,1070929451621364000)),(77,(c3_063,1070930551132926240)),(107,(c3_079,1070932750138356000)),(137,(c3_063,1070934931999568160)),(108,(c3_092,1070932685710492995)),(94,(c3_100,1070931650643505680)),(109,(c3_119,1070932750138356240)),(124,(c3_100,1070933849129890320)),(95,(c3_105,1070931650642522640)),(110,(c3_120,1070932750137373200)),(125,(c3_105,1070933849128907280)),(141,(c3_105,1070934931997602320)),(142,(c3_120,1070934931980890640)),(157,(c3_124,1070935975390360080)),(143,(c3_105,1070934931460862480))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_208 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,6),(1,7),(2,6),(2,7),(3,4),(3,5),(3,8),(4,5),(4,8),(4,9)]
  let t : Plan := sw 0 4 1 (fun | 2 => sw 1 5 2 (fun | 3 => fin3 0x03849 0x13426 0x14527 | 6 => fin3 0x03849 0x14527 0x24356 | 7 => fin3 0x03849 0x14526 0x24357 | _ => .finish []) | 5 => sw 5 2 3 (fun | 1 => fin3 0x02615 0x03849 0x14327 | 6 => fin3 0x02165 0x03849 0x14327 | 7 => fin3 0x02175 0x03849 0x14326 | _ => .finish []) | 8 => sw 8 2 3 (fun | 1 => fin3 0x02618 0x03549 0x14327 | 6 => fin3 0x02168 0x03549 0x14327 | 7 => fin3 0x02178 0x03549 0x14326 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_135,1070935636374270480)),(76,(c3_048,1070935704741625905)),(121,(c3_048,1070935910899859505)),(62,(c3_135,1070935636374270240)),(77,(c3_048,1070935704724848690)),(122,(c3_048,1070935910883082290)),(93,(c3_042,1070935773761970195)),(108,(c3_042,1070935842481381395)),(94,(c3_094,1070935769670096180)),(109,(c3_094,1070935838388524340)),(95,(c3_202,1070935773811126800)),(110,(c3_202,1070935842513826320)),(126,(c3_202,1070935910444839440)),(141,(c3_185,1070935974298986000)),(127,(c3_202,1070935910428127760)),(142,(c3_185,1070935974298920720))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_420 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,10),(1,2),(1,9),(1,10),(3,4),(3,5),(3,6),(3,7),(4,5),(6,8),(6,9),(7,8)]
  let t : Plan := sw 1 4 0 (fun | 2 => sw 0 8 4 (fun | 2 => fin3 0x0691a 0x24368 0x35487 | 7 => fin3 0x02437 0x0691a 0x35486 | 10 => fin3 0x02436 0x1968a 0x35487 | _ => .finish []) | 3 => sw 0 8 7 (fun | 2 => fin3 0x04536 0x0731a 0x12869 | 4 => fin3 0x02137 0x0691a 0x35486 | 10 => fin3 0x02136 0x04537 0x1968a | _ => .finish []) | 5 => sw 2 8 6 (fun | 0 => fin3 0x04378 0x0621a 0x15369 | 1 => fin3 0x02634 0x0691a 0x15378 | 7 => fin3 0x02634 0x0691a 0x12735 | _ => .finish []) | 9 => sw 1 7 3 (fun | 2 => fin3 0x02786 0x0431a 0x35496 | 8 => fin3 0x02134 0x0681a 0x35496 | 10 => fin3 0x02134 0x0687a 0x35496 | _ => .finish []) | 10 => sw 0 8 4 (fun | 2 => fin3 0x0634a 0x12869 0x35487 | 7 => fin3 0x02196 0x0734a 0x35486 | 10 => fin3 0x02196 0x34a86 0x35487 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(60,(c3_288,1070929451621160240)),(75,(c3_288,1070930551132787760)),(105,(c3_090,1070932683767691360)),(46,(c3_272,1070928142103038305)),(61,(c3_333,1070929451621364240)),(76,(c3_333,1070930551132926480)),(106,(c3_096,1070932749635039745)),(121,(c3_195,1070933772810334230)),(47,(c3_116,1070928141156943170)),(62,(c3_248,1070929374299096370)),(77,(c3_248,1070930473810723890)),(107,(c3_399,1070932676519934465)),(122,(c3_388,1070933849381548320)),(153,(c3_116,1070935837729948995)),(124,(c3_208,1070933784936907830)),(139,(c3_245,1070934940568261940)),(154,(c3_248,1070935971360474420)),(125,(c3_208,1070933784920130870)),(140,(c3_245,1070934940568261685)),(155,(c3_248,1070935971360474165)),(142,(c3_261,1070934908812408950)),(157,(c3_399,1070935975138701825)),(158,(c3_388,1070935498648990080))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_421 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,10),(1,2),(1,9),(1,10),(3,4),(3,5),(3,7),(3,8),(4,5),(6,7),(6,8),(6,9)]
  let t : Plan := sw 2 4 0 (fun | 1 => sw 1 6 4 (fun | 7 => fin3 0x01734 0x0691a 0x35468 | 8 => fin3 0x01834 0x0691a 0x35467 | 10 => fin3 0x0196a 0x04376 0x35468 | _ => .finish []) | 3 => sw 3 5 7 (fun | 2 => fin3 0x01254 0x0691a 0x35768 | 4 => fin3 0x01234 0x0691a 0x35768 | 8 => sw 6 1 10 (fun | 2 => fin3 0x0196a 0x04576 0x23586 | 7 => fin3 0x0196a 0x04586 0x12357 | 8 => fin3 0x0196a 0x04576 0x12358 | _ => .finish []) | _ => .finish []) | 5 => sw 6 1 10 (fun | 2 => fin3 0x0196a 0x04376 0x25386 | 7 => fin3 0x0196a 0x04386 0x12537 | 8 => fin3 0x0196a 0x04376 0x12538 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_274,1070928352109740560)),(60,(c3_298,1070929451621160240)),(75,(c3_298,1070930551132787760)),(46,(c3_329,1070928352109740560)),(61,(c3_334,1070929451621364240)),(76,(c3_334,1070930551132926480)),(106,(c3_078,1070932677593675265)),(121,(c3_078,1070933772810335745)),(47,(c3_113,1070928214389429570)),(62,(c3_249,1070929378073969970)),(77,(c3_249,1070930477585597490)),(107,(c3_387,1070932750138356000)),(122,(c3_387,1070933849381548320)),(138,(c3_124,1070934944343135555)),(153,(c3_113,1070935910962435395)),(94,(c3_079,1070931586215642420)),(139,(c3_246,1070934944343135540)),(154,(c3_249,1070935975135348020)),(95,(c3_079,1070931586215642165)),(140,(c3_246,1070934944343135285)),(155,(c3_249,1070935975135347765)),(157,(c3_387,1070935498917425520)),(158,(c3_387,1070935498648990080))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_263 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,10),(1,2),(1,6),(1,10),(3,4),(3,5),(3,6),(4,5),(6,7),(6,9),(7,8),(8,9)]
  let t : Plan := sw 4 8 3 (fun | 5 => sw 1 7 8 (fun | 0 => fin3 0x02167 0x0381a 0x35896 | 2 => fin3 0x01672 0x0381a 0x35896 | 10 => fin3 0x0167a 0x02183 0x35896 | _ => .finish []) | 7 => sw 9 1 8 (fun | 0 => fin3 0x02169 0x0381a 0x35476 | 2 => fin3 0x01692 0x0381a 0x35476 | 10 => fin3 0x0169a 0x02183 0x35476 | _ => .finish []) | 9 => sw 7 1 8 (fun | 0 => fin3 0x02167 0x0381a 0x35496 | 2 => fin3 0x01672 0x0381a 0x35496 | 10 => fin3 0x0167a 0x02183 0x35496 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(105,(c3_076,1070932613169165840)),(120,(c3_096,1070933849129890320)),(135,(c3_076,1070934803602486800)),(61,(c3_145,1070929112605001235)),(76,(c3_145,1070930143397152275)),(121,(c3_198,1070933849129890320)),(62,(c3_187,1070929451621364000)),(77,(c3_187,1070930551132926240)),(107,(c3_230,1070932746111824160)),(122,(c3_233,1070933849129890080)),(137,(c3_230,1070934944598208800)),(123,(c3_124,1070933849126536515)),(109,(c3_245,1070932746108470595)),(124,(c3_246,1070933849126536515)),(139,(c3_245,1070934944594855235)),(154,(c3_187,1070935498935316800)),(110,(c3_245,1070932746108470355)),(125,(c3_246,1070933849126536275)),(140,(c3_245,1070934944594854995)),(155,(c3_187,1070935498935251280)),(157,(c3_230,1070935494890893680)),(158,(c3_233,1070935498397331840)),(159,(c3_230,1070935494354022800))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_422 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,10),(1,2),(1,8),(1,10),(3,4),(3,5),(4,5),(6,7),(6,8),(6,9),(7,8),(8,9)]
  let t : Plan := sw 0 7 1 (fun | 2 => sw 2 3 1 (fun | 4 => sw 9 5 4 (fun | 3 => fin3 0x0671a 0x13968 0x24987 | 6 => fin3 0x0671a 0x13568 0x24987 | 8 => fin3 0x0681a 0x13587 0x24967 | _ => .finish []) | 5 => sw 9 4 5 (fun | 3 => fin3 0x0671a 0x13968 0x25987 | 6 => fin3 0x0671a 0x13468 0x25987 | 8 => fin3 0x0681a 0x13487 0x25967 | _ => .finish []) | 7 => sw 4 9 3 (fun | 5 => fin3 0x0671a 0x13598 0x37869 | 6 => fin3 0x0681a 0x13987 0x35467 | 8 => fin3 0x0671a 0x13548 0x37869 | _ => .finish []) | _ => .finish []) | 8 => sw 9 3 6 (fun | 4 => sw 2 5 0 (fun | 1 => fin3 0x05368 0x0671a 0x15498 | 3 => fin3 0x05498 0x0671a 0x12368 | 4 => fin3 0x05368 0x0671a 0x12498 | _ => .finish []) | 5 => sw 2 4 0 (fun | 1 => fin3 0x04368 0x0671a 0x14598 | 3 => fin3 0x04598 0x0671a 0x12368 | 5 => fin3 0x04368 0x0671a 0x12598 | _ => .finish []) | 8 => sw 4 2 0 (fun | 1 => fin3 0x04368 0x0671a 0x14538 | 3 => fin3 0x04538 0x0671a 0x12368 | 5 => fin3 0x04368 0x0671a 0x12538 | _ => .finish []) | _ => .finish []) | 10 => sw 10 3 1 (fun | 4 => sw 9 5 4 (fun | 3 => fin3 0x02176 0x13968 0x4987a | 6 => fin3 0x02176 0x13568 0x4987a | 8 => fin3 0x02186 0x13587 0x4967a | _ => .finish []) | 5 => sw 9 4 5 (fun | 3 => fin3 0x02176 0x13968 0x5987a | 6 => fin3 0x02176 0x13468 0x5987a | 8 => fin3 0x02186 0x13487 0x5967a | _ => .finish []) | 7 => sw 4 9 3 (fun | 5 => fin3 0x02176 0x13598 0x37869 | 6 => fin3 0x02186 0x13987 0x35467 | 8 => fin3 0x02176 0x13548 0x37869 | _ => .finish []) | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_124,1070928285723551040)),(60,(c3_124,1070929385235178800)),(75,(c3_124,1070930484746806320)),(46,(c3_124,1070928285454992705)),(61,(c3_124,1070929384966620465)),(76,(c3_124,1070930484478247985)),(47,(c3_261,1070928270252583440)),(62,(c3_261,1070929369764145680)),(77,(c3_261,1070930469274724880)),(107,(c3_389,1070932750138356000)),(137,(c3_389,1070934940571676960)),(93,(c3_124,1070931650640151875)),(108,(c3_261,1070932709789153670)),(123,(c3_124,1070933849126475075)),(138,(c3_261,1070934908812408710)),(153,(c3_261,1070935966833979920)),(94,(c3_124,1070931650640151860)),(109,(c3_261,1070932709789092230)),(124,(c3_124,1070933849126475060)),(139,(c3_261,1070934908812347270)),(154,(c3_261,1070935966833918480)),(95,(c3_124,1070931650640151605)),(110,(c3_261,1070932709788047750)),(125,(c3_124,1070933849126474805)),(140,(c3_261,1070934908811302790)),(155,(c3_261,1070935966832874000)),(157,(c3_389,1070935947909281910)),(159,(c3_389,1070935810470328470))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_419 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,11),(1,2),(1,10),(1,11),(3,4),(3,5),(4,5),(6,7),(6,9),(6,10),(7,8),(8,9)]
  let t : Plan := sw 2 3 0 (fun | 1 => sw 11 8 1 (fun | 0 => sw 4 7 8 (fun | 3 => fin3 0x01376 0x03548 0x1896a | 5 => fin3 0x01348 0x03576 0x1896a | 6 => fin3 0x01346 0x03548 0x1896a | _ => .finish []) | 7 => sw 4 7 6 (fun | 3 => fin3 0x0137b 0x03546 0x1896a | 5 => fin3 0x01346 0x0357b 0x1896a | 11 => fin3 0x01346 0x0354b 0x1896a | _ => .finish []) | 9 => sw 4 9 6 (fun | 3 => fin3 0x0139b 0x03546 0x1876a | 5 => fin3 0x01346 0x0359b 0x1876a | 11 => fin3 0x01346 0x0354b 0x1876a | _ => .finish []) | _ => .finish []) | 4 => sw 1 4 10 (fun | 0 => sw 5 8 3 (fun | 4 => fin3 0x03876 0x0421b 0x4896a | 7 => fin3 0x03896 0x0421b 0x4576a | 9 => fin3 0x03876 0x0421b 0x4596a | _ => .finish []) | 5 => sw 8 2 1 (fun | 4 => fin3 0x01876 0x0351b 0x4896a | 7 => fin3 0x01896 0x0351b 0x24a67 | 9 => fin3 0x01876 0x0351b 0x24a69 | _ => .finish []) | 11 => sw 2 8 1 (fun | 4 => fin3 0x01876 0x0354b 0x4896a | 7 => fin3 0x01896 0x0354b 0x24a67 | 9 => fin3 0x01876 0x0354b 0x24a69 | _ => .finish []) | _ => .finish []) | 5 => sw 1 5 10 (fun | 0 => sw 4 8 3 (fun | 5 => fin3 0x03876 0x0521b 0x5896a | 7 => fin3 0x03896 0x0521b 0x45a67 | 9 => fin3 0x03876 0x0521b 0x45a69 | _ => .finish []) | 4 => sw 8 2 1 (fun | 5 => fin3 0x01876 0x0341b 0x5896a | 7 => fin3 0x01896 0x0341b 0x25a67 | 9 => fin3 0x01876 0x0341b 0x25a69 | _ => .finish []) | 11 => sw 2 8 1 (fun | 5 => fin3 0x01876 0x0345b 0x5896a | 7 => fin3 0x01896 0x0345b 0x25a67 | 9 => fin3 0x01876 0x0345b 0x25a69 | _ => .finish []) | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_301,1070796410714407440)),(60,(c3_301,1070814002900447760)),(75,(c3_301,1070831595086426640)),(120,(c3_317,1070884371358298640)),(46,(c3_332,1070796410714407440)),(61,(c3_332,1070814002900447760)),(76,(c3_332,1070831595086426640)),(106,(c3_315,1070863419064990305)),(121,(c3_408,1070884371358298640)),(136,(c3_315,1070898465998125665)),(47,(c3_260,1070795237902002945)),(62,(c3_260,1070812830087981825)),(77,(c3_260,1070830422272977665)),(107,(c3_386,1070866779440689440)),(122,(c3_404,1070883194201717505)),(137,(c3_386,1070901955222843680)),(93,(c3_123,1070848156475917635)),(108,(c3_420,1070866779440689680)),(123,(c3_421,1070884371358298640)),(138,(c3_420,1070901955222843920)),(153,(c3_263,1070919482715943425)),(168,(c3_260,1070935975390360065)),(94,(c3_123,1070848156475917620)),(109,(c3_420,1070866779440628240)),(124,(c3_421,1070884371358237200)),(139,(c3_420,1070901955222782480)),(154,(c3_263,1070919482715881985)),(169,(c3_260,1070935975390298625)),(95,(c3_123,1070848156475917365)),(110,(c3_420,1070866779439583760)),(125,(c3_421,1070884371357192720)),(140,(c3_420,1070901955221738000)),(155,(c3_263,1070919482714837505)),(170,(c3_260,1070935975389254145)),(172,(c3_386,1070927252580217200)),(158,(c3_422,1070919482715943440)),(173,(c3_404,1070935970860511745)),(174,(c3_386,1070927243990282640))]
  ⟨E,close E t (by decide +kernel) 12 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_074 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,9),(1,2),(1,3),(1,6),(1,7),(1,8),(3,4),(3,5),(4,5),(8,9)]
  let t : Plan := sw 2 4 0 (fun | 1 => fin3 0x01354 0x03416 0x07189 | 3 => fin3 0x01354 0x03216 0x07189 | 5 => fin3 0x01253 0x04316 0x07189 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(62,(c3_018,1070935636374270240)),(77,(c3_018,1070935705093681440)),(94,(c3_018,1070935773809033520)),(109,(c3_018,1070935842511733040)),(124,(c3_011,1070935910446805520)),(139,(c3_011,1070935974871314945)),(95,(c3_018,1070935773808972080)),(110,(c3_018,1070935842511671600)),(125,(c3_011,1070935910178435600)),(140,(c3_011,1070935974602945025))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_075 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,9),(1,2),(1,6),(1,7),(1,8),(1,9),(3,4),(3,5),(3,8),(4,5)]
  let t : Plan := sw 2 3 1 (fun | 4 => sw 1 3 6 (fun | 5 => fin3 0x01542 0x03817 0x06319 | 7 => fin3 0x01836 0x02453 0x07319 | 9 => fin3 0x01836 0x02453 0x07139 | _ => .finish []) | 5 => sw 1 3 6 (fun | 4 => fin3 0x01452 0x03817 0x06319 | 7 => fin3 0x01836 0x02543 0x07319 | 9 => fin3 0x01836 0x02543 0x07139 | _ => .finish []) | 8 => sw 6 4 0 (fun | 1 => fin3 0x01354 0x02817 0x03419 | 3 => fin3 0x01354 0x02817 0x03619 | 5 => fin3 0x01653 0x02817 0x04319 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_004,1070935636374270480)),(76,(c3_004,1070935705093681680)),(62,(c3_011,1070935631308465665)),(77,(c3_011,1070935699759506945)),(94,(c3_011,1070935768747426305)),(109,(c3_011,1070935837465854465)),(139,(c3_011,1070935974871253505)),(95,(c3_011,1070935768478994945)),(110,(c3_011,1070935837197423105)),(140,(c3_011,1070935974602822145))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_073 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,10),(1,2),(1,6),(1,7),(3,4),(3,5),(3,8),(4,5),(8,9),(9,10)]
  let t : Plan := sw 2 3 1 (fun | 4 => sw 1 5 6 (fun | 0 => fin3 0x02456 0x0389a 0x05317 | 4 => fin3 0x01356 0x02417 0x0389a | 7 => fin3 0x01356 0x02457 0x0389a | _ => .finish []) | 5 => sw 1 4 6 (fun | 0 => fin3 0x02546 0x0389a 0x04317 | 5 => fin3 0x01346 0x02517 0x0389a | 7 => fin3 0x01346 0x02547 0x0389a | _ => .finish []) | 8 => sw 1 4 0 (fun | 5 => fin3 0x0289a 0x03516 0x04317 | 6 => fin3 0x0289a 0x03546 0x04317 | 7 => fin3 0x0289a 0x03547 0x04316 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_003,1070929451621364240)),(76,(c3_003,1070930551132926480)),(121,(c3_074,1070933849381548560)),(136,(c3_075,1070934944598209040)),(62,(c3_017,1070929451621364000)),(77,(c3_017,1070930551132926240)),(122,(c3_076,1070933849381548560)),(137,(c3_078,1070934944598209040)),(94,(c3_017,1070931650640425280)),(109,(c3_017,1070932750135275840)),(139,(c3_079,1070934944598209040)),(154,(c3_080,1070935975390360080)),(95,(c3_017,1070931650640359760)),(110,(c3_017,1070932750135210320)),(140,(c3_079,1070934944597226000)),(155,(c3_080,1070935975389377040)),(126,(c3_076,1070933849314440720)),(141,(c3_078,1070934944531101200)),(127,(c3_076,1070933849046005520)),(142,(c3_078,1070934944262666000))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_081 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,8),(0,10),(1,2),(1,3),(1,9),(3,4),(3,5),(4,5),(6,7),(7,8),(9,10)]
  let t : Plan := sw 4 7 3 (fun | 5 => fin3 0x01376 0x0219a 0x03578 | 6 => fin3 0x01378 0x0219a 0x03546 | 8 => fin3 0x01376 0x0219a 0x03548 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_074,1070932750138356240)),(62,(c3_031,1070929451621364000)),(77,(c3_031,1070930551132926240)),(107,(c3_076,1070932750138356000)),(108,(c3_082,1070932750138356240)),(94,(c3_084,1070931650643505680)),(109,(c3_086,1070932750138356240)),(124,(c3_084,1070933849129890320)),(139,(c3_063,1070934931999568400)),(154,(c3_043,1070935498935320880)),(95,(c3_084,1070931650642522640)),(110,(c3_086,1070932750137373200)),(125,(c3_084,1070933849128907280)),(140,(c3_063,1070934927704666640)),(155,(c3_043,1070935498935259440)),(141,(c3_088,1070934944598209040)),(142,(c3_089,1070934944598209040)),(157,(c3_090,1070935975390360080)),(143,(c3_088,1070934936041828880))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_091 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,8),(0,10),(1,2),(1,9),(1,10),(3,4),(3,5),(3,9),(4,5),(6,7),(7,8)]
  let t : Plan := sw 1 3 2 (fun | 4 => sw 9 7 1 (fun | 3 => fin3 0x01453 0x02376 0x0871a | 6 => fin3 0x01453 0x02396 0x0871a | 8 => fin3 0x01453 0x02398 0x0671a | _ => .finish []) | 5 => sw 9 7 1 (fun | 3 => fin3 0x01543 0x02376 0x0871a | 6 => fin3 0x01543 0x02396 0x0871a | 8 => fin3 0x01543 0x02398 0x0671a | _ => .finish []) | 10 => sw 4 7 3 (fun | 5 => fin3 0x01932 0x03576 0x0873a | 6 => fin3 0x01932 0x03546 0x0873a | 8 => fin3 0x01932 0x03548 0x0673a | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_013,1070929451621364240)),(76,(c3_013,1070930551132926480)),(106,(c3_075,1070932750138356240)),(62,(c3_043,1070929451621364000)),(77,(c3_043,1070930551132926240)),(107,(c3_078,1070932750138356000)),(108,(c3_092,1070932750138356240)),(94,(c3_093,1070931650643505680)),(109,(c3_095,1070932750138356240)),(124,(c3_093,1070933849129890320)),(154,(c3_043,1070935498935316800)),(95,(c3_093,1070931650642522640)),(110,(c3_095,1070932750137373200)),(125,(c3_093,1070933849128907280)),(155,(c3_043,1070935498935251280)),(141,(c3_076,1070934803602486800)),(142,(c3_096,1070934944598209040)),(157,(c3_078,1070935498917425520)),(143,(c3_076,1070934666163533840))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_126 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,8),(0,10),(1,2),(3,4),(3,5),(3,6),(4,5),(6,7),(6,9),(7,8),(9,10)]
  let t : Plan := sw 1 3 2 (fun | 4 => sw 0 2 1 (fun | 6 => fin3 0x02678 0x0369a 0x12354 | 8 => fin3 0x02876 0x0369a 0x12354 | 10 => fin3 0x02a96 0x03678 0x12354 | _ => .finish []) | 5 => sw 0 2 1 (fun | 6 => fin3 0x02678 0x0369a 0x12345 | 8 => fin3 0x02876 0x0369a 0x12345 | 10 => fin3 0x02a96 0x03678 0x12345 | _ => .finish []) | 6 => sw 4 7 3 (fun | 5 => fin3 0x0169a 0x02376 0x03578 | 6 => fin3 0x0169a 0x02378 0x03546 | 8 => fin3 0x0169a 0x02376 0x03548 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_067,1070929451621364240)),(76,(c3_067,1070930551132926480)),(106,(c3_076,1070932750071248400)),(136,(c3_076,1070934803602486800)),(62,(c3_067,1070929451621364000)),(77,(c3_067,1070930551132926240)),(107,(c3_076,1070932750054471200)),(137,(c3_076,1070934803585709600)),(109,(c3_105,1070932596105818640)),(124,(c3_116,1070933849129890320)),(139,(c3_105,1070934931997602320)),(154,(c3_116,1070935902157812240)),(110,(c3_105,1070932591811899920)),(125,(c3_116,1070933849128907280)),(140,(c3_105,1070934927703683600)),(155,(c3_116,1070935902156829200)),(157,(c3_127,1070935975390360080)),(143,(c3_127,1070934747298148880))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_128 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,8),(0,10),(1,2),(3,4),(3,5),(3,9),(4,5),(6,7),(6,9),(6,10),(7,8)]
  let t : Plan := sw 1 3 2 (fun | 4 => fin3 0x01453 0x02396 0x0876a | 5 => fin3 0x01543 0x02396 0x0876a | 9 => sw 4 7 3 (fun | 5 => fin3 0x0196a 0x02376 0x03578 | 6 => fin3 0x0196a 0x02378 0x03546 | 8 => fin3 0x0196a 0x02376 0x03548 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_069,1070929451621364240)),(76,(c3_069,1070930551132926480)),(106,(c3_078,1070932750071248400)),(136,(c3_088,1070934944598209040)),(62,(c3_069,1070929451621364000)),(77,(c3_069,1070930551132926240)),(107,(c3_078,1070932750054471200)),(137,(c3_088,1070934944598208800)),(108,(c3_098,1070932750138356240)),(94,(c3_100,1070931650643505680)),(109,(c3_122,1070932750138356240)),(124,(c3_117,1070933849129890320)),(154,(c3_116,1070935902157750800)),(95,(c3_100,1070931650642522640)),(110,(c3_122,1070932750137373200)),(125,(c3_117,1070933849128907280)),(155,(c3_116,1070935902156706320)),(143,(c3_127,1070934746794832400))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_129 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,8),(0,10),(1,2),(3,4),(3,5),(3,7),(4,5),(6,7),(7,8),(7,9),(9,10)]
  let t : Plan := sw 1 4 0 (fun | 2 => fin3 0x02453 0x04376 0x0879a | 3 => sw 1 3 0 (fun | 2 => fin3 0x01354 0x02376 0x0879a | 5 => fin3 0x01376 0x02154 0x0879a | 7 => fin3 0x01354 0x02176 0x0879a | _ => .finish []) | 5 => fin3 0x02153 0x04376 0x0879a | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_070,1070929451621364240)),(76,(c3_070,1070930551132926480)),(106,(c3_074,1070932750138356240)),(136,(c3_096,1070934944598209040)),(62,(c3_070,1070929451621364000)),(77,(c3_070,1070930551132926240)),(107,(c3_074,1070932750138356000)),(137,(c3_096,1070934944598208800)),(94,(c3_112,1070931650643505680)),(124,(c3_112,1070933849129890320)),(139,(c3_120,1070934931980890640)),(154,(c3_113,1070935910714130960)),(95,(c3_112,1070931650642522640)),(125,(c3_112,1070933849128907280)),(140,(c3_120,1070934927686971920)),(155,(c3_113,1070935910713086480))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_130 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,8),(0,10),(1,2),(3,4),(3,5),(3,9),(4,5),(6,7),(7,8),(7,9),(7,10)]
  let t : Plan := sw 1 3 2 (fun | 4 => sw 0 2 6 (fun | 1 => fin3 0x02678 0x0397a 0x12354 | 8 => fin3 0x01453 0x0267a 0x23978 | 10 => fin3 0x01453 0x02678 0x2397a | _ => .finish []) | 5 => sw 0 2 6 (fun | 1 => fin3 0x02678 0x0397a 0x12345 | 8 => fin3 0x01543 0x0267a 0x23978 | 10 => fin3 0x01543 0x02678 0x2397a | _ => .finish []) | 9 => sw 4 6 0 (fun | 3 => fin3 0x01978 0x02354 0x0367a | 5 => sw 3 6 0 (fun | 2 => fin3 0x01978 0x0267a 0x04356 | 4 => fin3 0x01978 0x02356 0x0467a | 7 => fin3 0x01978 0x02356 0x0437a | _ => .finish []) | 7 => fin3 0x01978 0x02354 0x0347a | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_071,1070929451621364240)),(76,(c3_071,1070930551132926480)),(106,(c3_075,1070932750138356240)),(136,(c3_089,1070934944598209040)),(62,(c3_071,1070929451621364000)),(77,(c3_071,1070930551132926240)),(107,(c3_075,1070932750138356000)),(137,(c3_089,1070934944598208800)),(94,(c3_113,1070931650643505680)),(109,(c3_119,1070932750138356240)),(124,(c3_113,1070933849129890320)),(154,(c3_113,1070935910714192400)),(95,(c3_113,1070931650642522640)),(110,(c3_119,1070932750137373200)),(125,(c3_113,1070933849128907280)),(155,(c3_113,1070935910713209360))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_001 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,8),(0,11),(1,2),(3,4),(3,5),(3,9),(4,5),(6,7),(7,8),(9,10),(10,11)]
  let t : Plan := sw 1 3 2 (fun | 4 => sw 5 7 4 (fun | 3 => fin3 0x01476 0x02378 0x039ab | 6 => fin3 0x01478 0x02356 0x039ab | 8 => fin3 0x01476 0x02358 0x039ab | _ => .finish []) | 5 => sw 4 7 5 (fun | 3 => fin3 0x01576 0x02378 0x039ab | 6 => fin3 0x01578 0x02346 0x039ab | 8 => fin3 0x01576 0x02348 0x039ab | _ => .finish []) | 9 => sw 4 7 3 (fun | 5 => fin3 0x019ab 0x02376 0x03578 | 6 => fin3 0x019ab 0x02378 0x03546 | 8 => fin3 0x019ab 0x02376 0x03548 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_002,1070814002900447760)),(76,(c3_002,1070831595086426640)),(106,(c3_073,1070866779440689680)),(136,(c3_081,1070901959249375760)),(151,(c3_091,1070919482715943440)),(62,(c3_002,1070814002900447520)),(77,(c3_002,1070831595086426400)),(107,(c3_073,1070866779440689440)),(137,(c3_081,1070901959249375520)),(152,(c3_091,1070919482715943200)),(108,(c3_097,1070866779440689680)),(94,(c3_099,1070849187271422480)),(109,(c3_118,1070866779440689680)),(124,(c3_099,1070884371106640400)),(154,(c3_123,1070919482715943440)),(169,(c3_125,1070935975390360080)),(95,(c3_099,1070849187270439440)),(110,(c3_118,1070866779439706640)),(125,(c3_099,1070884371105657360)),(155,(c3_123,1070919482714960400)),(170,(c3_125,1070935975389377040)),(141,(c3_126,1070901959249375760)),(156,(c3_128,1070919482715943440)),(142,(c3_129,1070901959249375760)),(157,(c3_130,1070919482715943440)),(172,(c3_131,1070935975390360080)),(143,(c3_126,1070901950692995600)),(158,(c3_128,1070919474159563280))]
  ⟨E,close E t (by decide +kernel) 12 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_424 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,10),(1,2),(3,4),(3,5),(3,6),(3,7),(3,9),(3,10),(4,5),(6,8),(6,9),(7,8)]
  let t : Plan := sw 1 4 0 (fun | 2 => fin3 0x02436 0x0453a 0x37869 | 3 => fin3 0x02136 0x0453a 0x37869 | 5 => sw 8 2 6 (fun | 0 => fin3 0x04378 0x0693a 0x12635 | 1 => fin3 0x02634 0x0693a 0x15378 | 7 => fin3 0x02634 0x0693a 0x12735 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(60,(c3_082,1070929241666816355)),(75,(c3_082,1070930341161666915)),(105,(c3_098,1070932613236273680)),(46,(c3_272,1070928142103038305)),(61,(c3_357,1070929451621364240)),(76,(c3_357,1070930551132926480)),(106,(c3_122,1070932677657367875)),(121,(c3_396,1070933849381548560)),(136,(c3_105,1070934918856840515)),(47,(c3_272,1070928142086261090)),(62,(c3_357,1070929451621364000)),(77,(c3_357,1070930551132926240)),(107,(c3_122,1070932677656323395)),(122,(c3_396,1070933849381548320)),(137,(c3_105,1070934914561877315)),(124,(c3_195,1070933784936907830)),(125,(c3_195,1070933784920130870)),(158,(c3_320,1070935842511455555))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_199 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,10),(1,2),(1,6),(1,7),(2,6),(2,7),(3,4),(3,5),(3,8),(4,5),(8,9),(9,10)]
  let t : Plan := sw 0 4 1 (fun | 2 => sw 1 5 2 (fun | 3 => fin3 0x0389a 0x13426 0x14527 | 6 => fin3 0x0389a 0x14527 0x24356 | 7 => fin3 0x0389a 0x14526 0x24357 | _ => .finish []) | 5 => sw 2 5 1 (fun | 3 => fin3 0x02615 0x0389a 0x14327 | 6 => fin3 0x02715 0x0389a 0x14356 | 7 => fin3 0x02615 0x0389a 0x14357 | _ => .finish []) | 10 => sw 1 5 2 (fun | 3 => fin3 0x02613 0x14527 0x34a98 | 6 => fin3 0x02653 0x14527 0x34a98 | 7 => fin3 0x02753 0x14526 0x34a98 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_136,1070929451621364240)),(76,(c3_136,1070930551132926480)),(121,(c3_076,1070933784957038625)),(136,(c3_195,1070934944598209040)),(62,(c3_136,1070929451621364000)),(77,(c3_136,1070930551132926240)),(122,(c3_076,1070933784957038610)),(137,(c3_195,1070934944598208800)),(93,(c3_101,1070931513738069315)),(108,(c3_101,1070932613232919875)),(94,(c3_200,1070931650643505680)),(109,(c3_200,1070932750138356240)),(139,(c3_208,1070934944598209040)),(154,(c3_209,1070935975390360080)),(95,(c3_200,1070931650642522640)),(110,(c3_200,1070932750137373200)),(140,(c3_208,1070934944597226000)),(155,(c3_209,1070935975389377040)),(126,(c3_210,1070933849381548560)),(141,(c3_212,1070934944598209040)),(156,(c3_214,1070935975390360080)),(127,(c3_210,1070933849129890320)),(142,(c3_212,1070934944346550800)),(157,(c3_214,1070935975138701840))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_425 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,10),(1,2),(3,4),(3,5),(3,6),(3,7),(4,5),(4,9),(4,10),(6,8),(6,9),(7,8)]
  let t : Plan := sw 1 7 0 (fun | 2 => fin3 0x02786 0x0734a 0x35496 | 3 => sw 8 3 7 (fun | 1 => fin3 0x02186 0x0734a 0x35496 | 4 => fin3 0x02137 0x0684a 0x35496 | 5 => fin3 0x02136 0x0734a 0x45869 | _ => .finish []) | 8 => fin3 0x02186 0x0734a 0x35496 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(75,(c3_277,1070930551132787760)),(105,(c3_292,1070932731932842080)),(46,(c3_327,1070928352109740560)),(61,(c3_333,1070929451621364240)),(76,(c3_358,1070930551132926480)),(106,(c3_412,1070932750138356240)),(121,(c3_398,1070933849381548560)),(136,(c3_225,1070934403717480545)),(47,(c3_327,1070928352109740320)),(62,(c3_333,1070929451621364000)),(77,(c3_358,1070930551132926240)),(107,(c3_412,1070932750138356000)),(122,(c3_398,1070933849381548320)),(137,(c3_225,1070934334998003810)),(124,(c3_195,1070933784936907590)),(125,(c3_212,1070933784920130870)),(142,(c3_254,1070934922549594230)),(157,(c3_399,1070935975135348020)),(158,(c3_355,1070935962469668870))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_250 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,10),(1,2),(1,6),(1,8),(3,4),(3,5),(3,6),(4,5),(6,7),(6,9),(7,8),(9,10)]
  let t : Plan := sw 2 3 1 (fun | 4 => fin3 0x0169a 0x02453 0x13678 | 5 => fin3 0x0169a 0x02543 0x13678 | 6 => sw 4 7 6 (fun | 3 => fin3 0x01873 0x0269a 0x13546 | 5 => fin3 0x01643 0x0269a 0x13578 | 8 => fin3 0x01643 0x0269a 0x13548 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(105,(c3_076,1070932750071248400)),(61,(c3_139,1070929451621364240)),(76,(c3_139,1070930551132926480)),(62,(c3_171,1070929451621364000)),(77,(c3_171,1070930551132926240)),(107,(c3_210,1070932750138356240)),(137,(c3_230,1070934944598209040)),(123,(c3_114,1070933784953685315)),(109,(c3_242,1070932750138356240)),(124,(c3_239,1070933784953685315)),(139,(c3_225,1070934609620960355)),(154,(c3_248,1070935975390360080)),(110,(c3_242,1070932750137373200)),(125,(c3_239,1070933784953685075)),(140,(c3_225,1070934540901483875)),(155,(c3_248,1070935975389377040)),(157,(c3_251,1070935975390360080)),(143,(c3_252,1070934944598209040)),(158,(c3_233,1070935498397331840))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_427 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,8),(1,2),(3,4),(3,5),(3,6),(3,7),(4,5),(6,7),(6,8),(7,8),(7,9),(8,9)]
  let t : Plan := sw 1 4 0 (fun | 2 => sw 0 8 4 (fun | 2 => fin3 0x06798 0x24368 0x35487 | 7 => fin3 0x02437 0x06798 0x35486 | 9 => fin3 0x02436 0x08679 0x35487 | _ => .finish []) | 3 => sw 0 8 7 (fun | 2 => fin3 0x04537 0x06798 0x12863 | 4 => fin3 0x02137 0x06798 0x35486 | 9 => fin3 0x02136 0x04537 0x08679 | _ => .finish []) | 5 => sw 7 5 6 (fun | 1 => fin3 0x02178 0x04356 0x36897 | 8 => fin3 0x02156 0x04358 0x36897 | 9 => fin3 0x02156 0x04368 0x35987 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(60,(c3_107,1070935635502989840)),(75,(c3_107,1070935703954031120)),(46,(c3_107,1070935565928920385)),(61,(c3_360,1070935636374270480)),(76,(c3_360,1070935705093681680)),(106,(c3_077,1070935840937752065)),(136,(c3_222,1070935939604559750)),(47,(c3_107,1070935565660484930)),(62,(c3_360,1070935636374270240)),(77,(c3_360,1070935705093681440)),(107,(c3_077,1070935840669316610)),(137,(c3_222,1070935939352901510)),(124,(c3_077,1070935910442403380)),(139,(c3_222,1070935953341745270)),(125,(c3_077,1070935910173967925)),(140,(c3_222,1070935953090087030))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_426 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,10),(1,2),(3,4),(3,5),(3,6),(3,7),(4,5),(6,7),(6,8),(7,8),(7,9),(9,10)]
  let t : Plan := sw 1 4 0 (fun | 2 => sw 0 8 4 (fun | 2 => fin3 0x0679a 0x24368 0x35487 | 7 => fin3 0x02437 0x0679a 0x35486 | 10 => fin3 0x02436 0x35487 0x679a8 | _ => .finish []) | 3 => sw 8 0 7 (fun | 2 => fin3 0x04537 0x0679a 0x12863 | 4 => fin3 0x02137 0x0679a 0x35486 | 10 => fin3 0x02136 0x04537 0x679a8 | _ => .finish []) | 5 => sw 8 2 1 (fun | 0 => fin3 0x04368 0x0679a 0x15378 | 6 => fin3 0x02634 0x0679a 0x15378 | 7 => fin3 0x02734 0x0679a 0x15368 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(60,(c3_289,1070929451621160240)),(75,(c3_289,1070930551132787760)),(46,(c3_114,1070928350383863105)),(61,(c3_359,1070929451621364240)),(76,(c3_359,1070930551132926480)),(106,(c3_088,1070932200818751585)),(121,(c3_346,1070933783510074935)),(136,(c3_261,1070934908812408950)),(47,(c3_114,1070928350115427650)),(62,(c3_359,1070929451621364000)),(77,(c3_359,1070930551132926240)),(107,(c3_088,1070932132099274850)),(122,(c3_346,1070933783242688055)),(137,(c3_261,1070934908560750710)),(153,(c3_127,1070935910962496835)),(124,(c3_214,1070933784433591350)),(139,(c3_254,1070934922549594230)),(154,(c3_252,1070935971360474420)),(125,(c3_214,1070933784165156150)),(140,(c3_254,1070934922297935990)),(155,(c3_252,1070935971360474165)),(158,(c3_427,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_428 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,10),(1,2),(3,4),(3,5),(3,6),(3,7),(4,5),(6,8),(6,9),(7,8),(7,9),(7,10)]
  let t : Plan := sw 1 4 0 (fun | 2 => sw 0 8 4 (fun | 2 => fin3 0x0697a 0x24368 0x35487 | 7 => fin3 0x02437 0x0697a 0x35486 | 10 => fin3 0x02436 0x35487 0x68a79 | _ => .finish []) | 3 => sw 0 8 7 (fun | 2 => fin3 0x04537 0x0697a 0x12863 | 4 => fin3 0x02137 0x0697a 0x35486 | 10 => fin3 0x02136 0x04537 0x68a79 | _ => .finish []) | 5 => sw 2 8 0 (fun | 1 => fin3 0x04368 0x0697a 0x15378 | 6 => fin3 0x04378 0x0697a 0x12635 | 7 => fin3 0x04368 0x0697a 0x12735 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(60,(c3_290,1070929451621160240)),(75,(c3_290,1070930551132787760)),(46,(c3_296,1070927806935154785)),(61,(c3_361,1070929451621364240)),(76,(c3_361,1070930551132926480)),(106,(c3_096,1070932749635039745)),(121,(c3_399,1070933849381548560)),(136,(c3_399,1070934944598209040)),(47,(c3_296,1070927738215678050)),(62,(c3_361,1070929451621364000)),(77,(c3_361,1070930551132926240)),(107,(c3_096,1070932749635039490)),(122,(c3_399,1070933849381548320)),(137,(c3_399,1070934944598208800)),(124,(c3_212,1070933784433591350)),(139,(c3_212,1070934815225742390)),(154,(c3_233,1070935704569185140)),(125,(c3_212,1070933784165156150)),(140,(c3_212,1070934814957307190)),(155,(c3_233,1070935635849708405))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_429 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,7),(1,2),(3,4),(3,5),(3,6),(3,7),(4,5),(6,8),(6,9),(7,8),(7,10),(9,10)]
  let t : Plan := sw 1 4 0 (fun | 2 => fin3 0x02436 0x04537 0x687a9 | 3 => fin3 0x02136 0x04537 0x687a9 | 5 => sw 0 2 4 (fun | 1 => fin3 0x01536 0x02437 0x687a9 | 6 => fin3 0x02437 0x12635 0x687a9 | 7 => fin3 0x02436 0x12735 0x687a9 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(60,(c3_291,1070929451621160240)),(75,(c3_291,1070930551132787760)),(46,(c3_291,1070928352109740545)),(61,(c3_362,1070929451621364240)),(76,(c3_362,1070930551132926480)),(121,(c3_210,1070933783631638790)),(136,(c3_399,1070934944598209025)),(151,(c3_399,1070935975138701825)),(47,(c3_291,1070928352109740290)),(62,(c3_362,1070929451621364000)),(77,(c3_362,1070930551132926240)),(122,(c3_210,1070933783363203590)),(137,(c3_399,1070934944598208770)),(152,(c3_399,1070935975138701570)),(124,(c3_210,1070933784433591350)),(139,(c3_399,1070934944594855220)),(154,(c3_399,1070935975135348020)),(125,(c3_210,1070933784165156150)),(140,(c3_399,1070934944594854965)),(155,(c3_399,1070935975135347765))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_430 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,10),(1,2),(3,4),(3,5),(3,6),(3,7),(4,5),(6,8),(6,9),(7,8),(8,9),(8,10)]
  let t : Plan := sw 1 4 0 (fun | 2 => sw 0 8 4 (fun | 2 => fin3 0x0698a 0x24368 0x35487 | 7 => fin3 0x02437 0x0698a 0x35486 | 9 => fin3 0x02436 0x0968a 0x35487 | _ => .finish []) | 3 => sw 0 8 9 (fun | 2 => fin3 0x04536 0x0968a 0x12873 | 4 => fin3 0x02136 0x0968a 0x35487 | 7 => fin3 0x02136 0x04537 0x0968a | _ => .finish []) | 5 => sw 0 2 4 (fun | 1 => sw 0 8 9 (fun | 1 => fin3 0x02436 0x0968a 0x15378 | 2 => fin3 0x01536 0x0968a 0x24378 | 7 => fin3 0x01536 0x02437 0x0968a | _ => .finish []) | 6 => fin3 0x0268a 0x12435 0x36987 | 10 => fin3 0x02a86 0x12435 0x36987 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(60,(c3_292,1070929451621160240)),(75,(c3_292,1070930551132787760)),(105,(c3_127,1070932685713846800)),(46,(c3_292,1070928146001641985)),(61,(c3_363,1070929451621364240)),(76,(c3_363,1070930551132926480)),(106,(c3_251,1070932685713846785)),(121,(c3_195,1070933772810334230)),(136,(c3_387,1070934403465883745)),(47,(c3_292,1070928146001641730)),(62,(c3_363,1070929451621364000)),(77,(c3_363,1070930551132926240)),(107,(c3_251,1070932685713846530)),(122,(c3_195,1070933772793557030)),(137,(c3_387,1070934334746407010)),(153,(c3_127,1070935971360474435)),(124,(c3_195,1070933784936907590)),(139,(c3_387,1070934597541364580)),(154,(c3_251,1070935971360474420)),(125,(c3_195,1070933784920130390)),(140,(c3_387,1070934528821887845)),(155,(c3_251,1070935971360474165))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_431 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,8),(1,2),(3,4),(3,5),(3,6),(3,7),(4,5),(6,8),(6,9),(7,8),(8,10),(9,10)]
  let t : Plan := sw 1 4 0 (fun | 2 => sw 0 8 4 (fun | 2 => fin3 0x069a8 0x24368 0x35487 | 7 => fin3 0x02437 0x069a8 0x35486 | 10 => fin3 0x02436 0x0869a 0x35487 | _ => .finish []) | 3 => sw 8 0 7 (fun | 2 => fin3 0x04537 0x069a8 0x12863 | 4 => fin3 0x02137 0x069a8 0x35486 | 10 => fin3 0x02136 0x04537 0x0869a | _ => .finish []) | 5 => sw 1 10 2 (fun | 5 => fin3 0x02a86 0x04378 0x35a96 | 8 => fin3 0x02a96 0x04368 0x15378 | 9 => fin3 0x02a86 0x04378 0x15369 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(60,(c3_277,1070929100006364000)),(75,(c3_277,1070930130798515040)),(46,(c3_300,1070928146504958465)),(61,(c3_364,1070929451621364240)),(76,(c3_364,1070930551132926480)),(106,(c3_230,1070932204945944705)),(136,(c3_387,1070934403465884000)),(151,(c3_388,1070935498648990080)),(47,(c3_300,1070928146504958210)),(62,(c3_364,1070929451621364000)),(77,(c3_364,1070930551132926240)),(107,(c3_230,1070932136226467970)),(137,(c3_387,1070934334746407520)),(152,(c3_388,1070935429929513600)),(153,(c3_320,1070935842511455555)),(124,(c3_076,1070933849361417780)),(139,(c3_401,1070934739241731395)),(154,(c3_355,1070935962469668870)),(125,(c3_076,1070933849344640565)),(140,(c3_401,1070934739241731155)),(155,(c3_355,1070935958191478790)),(142,(c3_427,1070934944598209040))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_423 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,11),(1,2),(3,4),(3,5),(3,6),(3,7),(4,5),(6,8),(6,9),(7,8),(9,10),(10,11)]
  let t : Plan := sw 1 4 0 (fun | 2 => sw 0 8 4 (fun | 2 => fin3 0x069ab 0x24368 0x35487 | 7 => fin3 0x02437 0x069ab 0x35486 | 11 => fin3 0x02436 0x35487 0x68ba9 | _ => .finish []) | 3 => sw 0 8 2 (fun | 4 => fin3 0x069ab 0x12863 0x35487 | 7 => fin3 0x04537 0x069ab 0x12863 | 11 => fin3 0x04536 0x12873 0x68ba9 | _ => .finish []) | 5 => sw 2 8 0 (fun | 1 => fin3 0x04368 0x069ab 0x15378 | 6 => fin3 0x04378 0x069ab 0x12635 | 7 => fin3 0x04368 0x069ab 0x12735 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(60,(c3_276,1070814002900243760)),(75,(c3_276,1070831595086287920)),(105,(c3_318,1070866779440689680)),(46,(c3_324,1070796410714407440)),(61,(c3_356,1070814002900447760)),(76,(c3_356,1070831595086426640)),(106,(c3_411,1070866779440689680)),(121,(c3_395,1070884371358298640)),(136,(c3_417,1070901959249375760)),(151,(c3_420,1070919482715943440)),(47,(c3_324,1070796410714407200)),(62,(c3_356,1070814002900447520)),(77,(c3_356,1070831595086426400)),(107,(c3_411,1070866779440689440)),(122,(c3_395,1070884371358298400)),(137,(c3_417,1070901959249375520)),(152,(c3_420,1070919482715943200)),(153,(c3_424,1070919482715943440)),(168,(c3_126,1070935971360474435)),(124,(c3_199,1070882180904846390)),(139,(c3_400,1070900928453870900)),(154,(c3_425,1070919482715943440)),(169,(c3_250,1070935971360474420)),(125,(c3_199,1070882180888069430)),(140,(c3_400,1070900928453870645)),(155,(c3_425,1070919482714960400)),(170,(c3_250,1070935971360474165)),(142,(c3_426,1070901959249375760)),(157,(c3_428,1070919482715943440)),(172,(c3_429,1070935975390360080)),(158,(c3_430,1070919482715943440)),(173,(c3_431,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 12 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_433 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,10),(1,2),(3,4),(3,5),(3,7),(3,8),(3,9),(3,10),(4,5),(6,7),(6,8),(6,9)]
  let t : Plan := sw 0 7 1 (fun | 2 => sw 4 1 3 (fun | 2 => fin3 0x0683a 0x13967 0x24537 | 5 => fin3 0x0683a 0x12735 0x13967 | 7 => sw 2 7 3 (fun | 1 => fin3 0x0683a 0x13547 0x23967 | 4 => fin3 0x0683a 0x12453 0x23967 | 6 => fin3 0x0683a 0x12693 0x23547 | _ => .finish []) | _ => .finish []) | 3 => sw 3 4 0 (fun | 8 => fin3 0x02176 0x0453a 0x34869 | 9 => fin3 0x02176 0x0453a 0x34968 | 10 => sw 10 6 4 (fun | 7 => fin3 0x0217a 0x04386 0x35469 | 8 => fin3 0x02176 0x0438a 0x35469 | 9 => fin3 0x02176 0x0439a 0x35468 | _ => .finish []) | _ => .finish []) | 10 => sw 3 4 7 (fun | 8 => fin3 0x02176 0x34869 0x3547a | 9 => fin3 0x02176 0x34968 0x3547a | 10 => sw 10 6 4 (fun | 0 => fin3 0x0217a 0x34768 0x35469 | 8 => fin3 0x02176 0x347a8 0x35469 | 9 => fin3 0x02176 0x347a9 0x35468 | _ => .finish []) | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(60,(c3_294,1070929451621160240)),(75,(c3_294,1070930551132787760)),(46,(c3_329,1070928352109740560)),(61,(c3_366,1070929451621364240)),(76,(c3_366,1070930551132926480)),(106,(c3_120,1070932720370455875)),(121,(c3_120,1070933819865306435)),(136,(c3_120,1070934919108498755)),(47,(c3_329,1070928352109740320)),(62,(c3_366,1070929451621364000)),(77,(c3_366,1070930551132926240)),(107,(c3_120,1070932716075492675)),(122,(c3_120,1070933815570343235)),(137,(c3_120,1070934914813535555)),(94,(c3_075,1070931586215642420)),(95,(c3_075,1070931586215642165))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_434 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,10),(1,2),(3,4),(3,5),(3,7),(3,8),(4,5),(4,9),(4,10),(6,7),(6,8),(6,9)]
  let t : Plan := sw 1 3 0 (fun | 2 => fin3 0x02376 0x0354a 0x34968 | 4 => sw 3 5 0 (fun | 4 => fin3 0x0214a 0x05376 0x34968 | 7 => fin3 0x02145 0x0694a 0x35768 | 8 => fin3 0x02145 0x0694a 0x35867 | _ => .finish []) | 5 => sw 5 7 4 (fun | 1 => fin3 0x02173 0x0674a 0x34968 | 3 => fin3 0x02153 0x0674a 0x34968 | 6 => fin3 0x02156 0x0374a 0x34968 | _ => .finish []) | 7 => fin3 0x02176 0x0354a 0x34968 | 8 => fin3 0x02186 0x0354a 0x34967 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_274,1070928352109532480)),(75,(c3_296,1070930551132787760)),(46,(c3_331,1070928352109740560)),(61,(c3_334,1070929451621364240)),(76,(c3_367,1070930551132926480)),(106,(c3_394,1070932750138356240)),(121,(c3_394,1070933849381548560)),(136,(c3_229,1070934403717480545)),(47,(c3_331,1070928352109740320)),(62,(c3_334,1070929451621364000)),(77,(c3_367,1070930551132926240)),(107,(c3_394,1070932750138356000)),(122,(c3_394,1070933849381548320)),(137,(c3_229,1070934334998003810)),(95,(c3_078,1070931586215642165)),(157,(c3_401,1070935898631243075)),(158,(c3_401,1070935829928543555))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_256 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,10),(1,2),(1,6),(1,8),(3,4),(3,5),(3,7),(4,5),(6,7),(7,8),(7,9),(9,10)]
  let t : Plan := sw 1 4 5 (fun | 0 => sw 7 4 6 (fun | 0 => fin3 0x02187 0x0379a 0x15346 | 8 => fin3 0x02164 0x0379a 0x15348 | 9 => fin3 0x02164 0x0349a 0x15378 | _ => .finish []) | 2 => sw 7 4 2 (fun | 6 => fin3 0x01643 0x0279a 0x15378 | 8 => fin3 0x01672 0x0379a 0x15348 | 9 => fin3 0x01672 0x0349a 0x15378 | _ => .finish []) | 3 => sw 0 1 5 (fun | 6 => fin3 0x01873 0x02135 0x0679a | 8 => fin3 0x01673 0x02135 0x0879a | 10 => fin3 0x01673 0x02135 0x1879a | _ => .finish []) | 6 => sw 4 0 6 (fun | 1 => fin3 0x02143 0x0679a 0x15378 | 2 => fin3 0x01243 0x0679a 0x15378 | 10 => fin3 0x01876 0x02153 0x34a97 | _ => .finish []) | 8 => sw 4 0 8 (fun | 1 => fin3 0x02143 0x0879a 0x15376 | 2 => fin3 0x01243 0x0879a 0x15376 | 10 => fin3 0x01678 0x02153 0x34a97 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_142,1070929451621364240)),(76,(c3_142,1070930551132926480)),(136,(c3_198,1070934944598209040)),(62,(c3_178,1070929451621364000)),(77,(c3_178,1070930551132926240)),(107,(c3_076,1070932685713846290)),(137,(c3_233,1070934944598209040)),(94,(c3_236,1070931650643505680)),(124,(c3_236,1070933849129890320)),(139,(c3_229,1070934609855841395)),(154,(c3_249,1070935975390360080)),(95,(c3_236,1070931650642522640)),(125,(c3_236,1070933849128907280)),(140,(c3_229,1070934541136364915)),(155,(c3_249,1070935975389377040)),(156,(c3_252,1070935875163273575)),(158,(c3_252,1070935737724320135))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_435 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,10),(1,2),(3,4),(3,5),(3,7),(3,8),(4,5),(6,7),(6,8),(6,9),(7,9),(7,10)]
  let t : Plan := sw 1 4 0 (fun | 2 => sw 2 6 4 (fun | 7 => fin3 0x02734 0x0697a 0x35468 | 8 => fin3 0x02834 0x0697a 0x35467 | 9 => fin3 0x02976 0x0437a 0x35468 | _ => .finish []) | 3 => sw 0 2 1 (fun | 4 => sw 7 5 10 (fun | 4 => fin3 0x0135a 0x02476 0x37968 | 6 => fin3 0x01356 0x0245a 0x37968 | 9 => fin3 0x01376 0x0245a 0x35968 | _ => .finish []) | 6 => fin3 0x01354 0x0267a 0x37968 | 10 => fin3 0x01354 0x02a76 0x37968 | _ => .finish []) | 5 => sw 7 5 10 (fun | 1 => fin3 0x02176 0x0435a 0x37968 | 6 => fin3 0x02156 0x0435a 0x37968 | 9 => fin3 0x0215a 0x04376 0x35968 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_275,1070928352109740560)),(60,(c3_122,1070929104202064400)),(75,(c3_122,1070930134994215440)),(46,(c3_122,1070927806534677825)),(61,(c3_368,1070929451621364240)),(76,(c3_368,1070930551132926480)),(106,(c3_078,1070932677593675265)),(121,(c3_252,1070933809300781415)),(136,(c3_388,1070934403717541985)),(47,(c3_122,1070927737815201090)),(62,(c3_368,1070929451621364000)),(77,(c3_368,1070930551132926240)),(107,(c3_078,1070932677576898050)),(122,(c3_252,1070933809049123175)),(137,(c3_388,1070934334998065250)),(94,(c3_078,1070931586182088500)),(139,(c3_388,1070934601802777460)),(154,(c3_252,1070935884622268790)),(95,(c3_078,1070931586165311285)),(140,(c3_388,1070934533083300725)),(155,(c3_252,1070935884370610550)),(158,(c3_427,1070935966833979920))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_432 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,11),(1,2),(3,4),(3,5),(3,7),(3,8),(4,5),(6,7),(6,8),(6,9),(9,10),(10,11)]
  let t : Plan := sw 1 4 0 (fun | 2 => sw 2 6 4 (fun | 7 => fin3 0x02734 0x069ab 0x35468 | 8 => fin3 0x02834 0x069ab 0x35467 | 9 => fin3 0x029ab 0x04376 0x35468 | _ => .finish []) | 3 => sw 1 3 2 (fun | 5 => sw 4 6 5 (fun | 7 => fin3 0x02374 0x069ab 0x13865 | 8 => fin3 0x02384 0x069ab 0x13765 | 9 => fin3 0x02376 0x049ab 0x13865 | _ => .finish []) | 7 => fin3 0x02354 0x069ab 0x13867 | 8 => fin3 0x02354 0x069ab 0x13768 | _ => .finish []) | 5 => sw 2 6 1 (fun | 7 => fin3 0x02734 0x069ab 0x15386 | 8 => fin3 0x02834 0x069ab 0x15376 | 9 => fin3 0x029ab 0x04376 0x15386 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_271,1070796410714407440)),(60,(c3_293,1070814002900243760)),(75,(c3_293,1070831595086287920)),(46,(c3_328,1070796410714407440)),(61,(c3_365,1070814002900447760)),(76,(c3_365,1070831595086426640)),(106,(c3_392,1070866779440689680)),(121,(c3_392,1070884371358298640)),(136,(c3_418,1070901959249375760)),(151,(c3_421,1070919482715943440)),(47,(c3_328,1070796410714407200)),(62,(c3_365,1070814002900447520)),(77,(c3_365,1070831595086426400)),(107,(c3_392,1070866779440689440)),(122,(c3_392,1070884371358298400)),(137,(c3_418,1070901959249375520)),(152,(c3_421,1070919482715943200)),(138,(c3_319,1070900928453870915)),(153,(c3_433,1070919482715943440)),(168,(c3_129,1070935975135348035)),(94,(c3_073,1070846996834747700)),(139,(c3_413,1070900928453870900)),(154,(c3_434,1070919482715943440)),(169,(c3_256,1070935975135348020)),(95,(c3_073,1070846996834747445)),(140,(c3_413,1070900928453870645)),(155,(c3_434,1070919482714960400)),(170,(c3_256,1070935975135347765)),(157,(c3_435,1070919482715943440)),(172,(c3_431,1070934936293487120)),(158,(c3_435,1070919478689411600)),(173,(c3_431,1070934936041828880))]
  ⟨E,close E t (by decide +kernel) 12 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_436 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,11),(1,2),(3,4),(3,5),(3,6),(3,10),(4,5),(6,7),(6,9),(7,8),(8,9),(10,11)]
  let t : Plan := sw 1 8 0 (fun | 2 => sw 8 4 3 (fun | 0 => sw 0 7 8 (fun | 2 => fin3 0x04536 0x083ab 0x27698 | 4 => fin3 0x02896 0x083ab 0x35476 | 11 => fin3 0x02896 0x04538 0x367ba | _ => .finish []) | 2 => sw 2 7 0 (fun | 4 => fin3 0x063ab 0x07698 0x35478 | 6 => fin3 0x06987 0x083ab 0x24536 | 8 => fin3 0x063ab 0x07698 0x24538 | _ => .finish []) | 5 => fin3 0x02876 0x083ab 0x35896 | 7 => fin3 0x02896 0x083ab 0x35476 | 9 => fin3 0x02876 0x083ab 0x35496 | _ => .finish []) | 7 => sw 8 4 9 (fun | 0 => fin3 0x02176 0x043ab 0x35496 | 3 => fin3 0x02176 0x083ab 0x35496 | 5 => sw 0 9 8 (fun | 2 => fin3 0x063ab 0x12967 0x34985 | 4 => fin3 0x02176 0x043ab 0x35896 | 11 => fin3 0x02176 0x34985 0x369ba | _ => .finish []) | _ => .finish []) | 9 => sw 8 4 7 (fun | 0 => fin3 0x02196 0x043ab 0x35476 | 3 => fin3 0x02196 0x083ab 0x35476 | 5 => sw 0 7 8 (fun | 2 => fin3 0x063ab 0x12769 0x34785 | 4 => fin3 0x02196 0x043ab 0x35876 | 11 => fin3 0x02196 0x34785 0x367ba | _ => .finish []) | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(60,(c3_299,1070814002900243760)),(75,(c3_299,1070831595086287920)),(120,(c3_319,1070884371358298640)),(46,(c3_299,1070795379922256385)),(61,(c3_369,1070814002900447760)),(76,(c3_369,1070831595086426640)),(106,(c3_400,1070866779440689680)),(121,(c3_413,1070884371358298640)),(136,(c3_400,1070901955222843920)),(151,(c3_263,1070919482715943425)),(47,(c3_299,1070795379922256130)),(62,(c3_369,1070814002900447520)),(77,(c3_369,1070831595086426400)),(107,(c3_400,1070866779440689440)),(122,(c3_413,1070884371358298400)),(137,(c3_400,1070901955222843680)),(152,(c3_263,1070919482715943170)),(123,(c3_319,1070883340562793795)),(109,(c3_400,1070865748645184835)),(124,(c3_413,1070883340562793795)),(139,(c3_400,1070900924427339075)),(169,(c3_263,1070935975387006260)),(110,(c3_400,1070865748645184595)),(125,(c3_413,1070883340562793555)),(140,(c3_400,1070900924427338835)),(170,(c3_263,1070935975387006005)),(157,(c3_431,1070916180956480835)),(172,(c3_431,1070933772877443600)),(158,(c3_428,1070919478689411600)),(173,(c3_428,1070935971360474435)),(159,(c3_431,1070916052107461955)),(174,(c3_431,1070933644028424720))]
  ⟨E,close E t (by decide +kernel) 12 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_438 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,10),(1,2),(3,4),(3,5),(3,8),(3,10),(4,5),(6,7),(6,8),(6,9),(7,8),(8,9)]
  let t : Plan := sw 1 4 0 (fun | 2 => sw 2 6 4 (fun | 7 => fin3 0x02786 0x0453a 0x34698 | 8 => fin3 0x02876 0x0453a 0x34698 | 9 => fin3 0x02986 0x0453a 0x34678 | _ => .finish []) | 3 => sw 1 8 2 (fun | 6 => fin3 0x02876 0x0453a 0x13896 | 7 => fin3 0x02896 0x0453a 0x13867 | 9 => fin3 0x02876 0x0453a 0x13869 | _ => .finish []) | 5 => sw 0 2 1 (fun | 4 => sw 4 8 2 (fun | 6 => fin3 0x0153a 0x02876 0x34698 | 7 => fin3 0x0153a 0x02896 0x34768 | 9 => fin3 0x0153a 0x02876 0x34968 | _ => .finish []) | 6 => sw 8 4 0 (fun | 6 => fin3 0x0153a 0x02678 0x34698 | 7 => fin3 0x0153a 0x02698 0x34768 | 9 => fin3 0x0153a 0x02678 0x34968 | _ => .finish []) | 10 => sw 5 8 1 (fun | 6 => fin3 0x01876 0x02a34 0x35698 | 7 => fin3 0x01896 0x02a34 0x35768 | 9 => fin3 0x01876 0x02a34 0x35968 | _ => .finish []) | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(60,(c3_124,1070929385822380560)),(75,(c3_124,1070930485317231120)),(46,(c3_124,1070928285454992705)),(61,(c3_371,1070929451621364240)),(76,(c3_371,1070930551132926480)),(106,(c3_254,1070932714067343720)),(121,(c3_078,1070933304474349665)),(136,(c3_254,1070934913090598760)),(47,(c3_124,1070928285438215490)),(62,(c3_371,1070929451621364000)),(77,(c3_371,1070930551132926240)),(107,(c3_254,1070932718093875560)),(122,(c3_078,1070933235754872930)),(137,(c3_254,1070934917117130600)),(94,(c3_078,1070931311606170500)),(109,(c3_254,1070932727804529030)),(139,(c3_254,1070934926827784070)),(95,(c3_078,1070931242886693765)),(110,(c3_254,1070932731831060870)),(140,(c3_254,1070934930854315910)),(157,(c3_427,1070935967085638160)),(159,(c3_427,1070935829680239120))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_437 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,11),(1,2),(3,4),(3,5),(3,10),(3,11),(4,5),(6,7),(6,9),(6,10),(7,8),(8,9)]
  let t : Plan := sw 1 4 0 (fun | 2 => sw 5 8 4 (fun | 3 => fin3 0x0243b 0x04876 0x3896a | 7 => fin3 0x0243b 0x04896 0x3576a | 9 => fin3 0x0243b 0x04876 0x3596a | _ => .finish []) | 3 => sw 1 8 2 (fun | 3 => fin3 0x02876 0x0453b 0x3896a | 7 => fin3 0x02896 0x0453b 0x13a67 | 9 => fin3 0x02876 0x0453b 0x13a69 | _ => .finish []) | 5 => sw 0 2 4 (fun | 1 => sw 4 8 2 (fun | 3 => fin3 0x0153b 0x02876 0x3896a | 7 => fin3 0x0153b 0x02896 0x3476a | 9 => fin3 0x0153b 0x02876 0x3496a | _ => .finish []) | 6 => sw 5 8 1 (fun | 3 => fin3 0x0243b 0x12678 0x3896a | 7 => fin3 0x0243b 0x12698 0x3576a | 9 => fin3 0x0243b 0x12678 0x3596a | _ => .finish []) | 11 => sw 4 8 2 (fun | 3 => fin3 0x02876 0x12b35 0x3896a | 7 => fin3 0x02896 0x12b35 0x3476a | 9 => fin3 0x02876 0x12b35 0x3496a | _ => .finish []) | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(60,(c3_301,1070814002900243760)),(75,(c3_301,1070831595086287920)),(120,(c3_321,1070884371358298640)),(46,(c3_332,1070796410714407440)),(61,(c3_370,1070814002900447760)),(76,(c3_370,1070831595086426640)),(106,(c3_402,1070866779440689680)),(121,(c3_414,1070884371358298640)),(136,(c3_402,1070901955222843920)),(151,(c3_224,1070909729130426465)),(47,(c3_332,1070796410714407200)),(62,(c3_370,1070814002900447520)),(77,(c3_370,1070831595086426400)),(107,(c3_402,1070866779440689440)),(122,(c3_414,1070884371358298400)),(137,(c3_402,1070901955222843680)),(152,(c3_224,1070908629618798690)),(108,(c3_424,1070866779440689680)),(123,(c3_433,1070884371358298640)),(138,(c3_424,1070901955222843920)),(94,(c3_091,1070848156475917620)),(109,(c3_425,1070866779440628240)),(124,(c3_434,1070884371358237200)),(139,(c3_425,1070901955222782480)),(95,(c3_091,1070848156475917365)),(110,(c3_425,1070866779439583760)),(125,(c3_434,1070884371357192720)),(140,(c3_425,1070901955221738000)),(172,(c3_431,1070934799391404560)),(158,(c3_438,1070919482715943440)),(173,(c3_428,1070935970857157955)),(174,(c3_431,1070932600401703440))]
  ⟨E,close E t (by decide +kernel) 12 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_265 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,7),(1,2),(3,4),(3,5),(3,6),(4,5),(6,7),(6,9),(6,10),(7,8),(7,10),(8,9)]
  let t : Plan := sw 1 4 0 (fun | 2 => fin3 0x02453 0x04367 0x6987a | 3 => sw 0 2 7 (fun | 1 => fin3 0x01354 0x02763 0x6987a | 3 => fin3 0x02354 0x12763 0x6987a | 4 => fin3 0x02453 0x12763 0x6987a | _ => .finish []) | 5 => fin3 0x02153 0x04367 0x6987a | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(135,(c3_127,1070934944598209040)),(61,(c3_189,1070929451621364240)),(76,(c3_189,1070930551132926480)),(91,(c3_088,1070931650643505665)),(121,(c3_252,1070933744859495030)),(136,(c3_251,1070934944598209040)),(151,(c3_230,1070935494890893680)),(62,(c3_189,1070929451621364000)),(77,(c3_189,1070930551132926240)),(92,(c3_088,1070931650643505410)),(122,(c3_252,1070933748886026870)),(137,(c3_251,1070934944598208800)),(152,(c3_230,1070935426171417200)),(123,(c3_127,1070933849126536515)),(109,(c3_088,1070932746108470580)),(124,(c3_251,1070933849126536515)),(139,(c3_252,1070934789388831335)),(154,(c3_230,1070935705089279075)),(110,(c3_088,1070932746108470325)),(125,(c3_251,1070933849126536275)),(140,(c3_252,1070934793415363175)),(155,(c3_230,1070935636369802595))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_266 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,10),(1,2),(3,4),(3,5),(3,6),(4,5),(6,7),(6,8),(6,9),(7,8),(8,9),(8,10)]
  let t : Plan := sw 0 4 1 (fun | 2 => sw 1 10 4 (fun | 0 => sw 6 5 8 (fun | 4 => fin3 0x01243 0x35876 0x4698a | 7 => fin3 0x01243 0x35896 0x4578a | 9 => fin3 0x01243 0x35876 0x4598a | _ => .finish []) | 2 => sw 5 6 4 (fun | 7 => fin3 0x0342a 0x35786 0x4698a | 8 => fin3 0x0342a 0x35876 0x4698a | 9 => fin3 0x0342a 0x35986 0x4678a | _ => .finish []) | 8 => sw 8 2 6 (fun | 4 => fin3 0x0354a 0x12678 0x34896 | 7 => fin3 0x0354a 0x12698 0x24367 | 9 => fin3 0x0354a 0x12678 0x24369 | _ => .finish []) | _ => .finish []) | 5 => sw 6 5 8 (fun | 0 => fin3 0x02143 0x0678a 0x35896 | 7 => fin3 0x02143 0x0578a 0x35896 | 9 => fin3 0x02143 0x0598a 0x35876 | _ => .finish []) | 10 => sw 6 5 8 (fun | 4 => fin3 0x02143 0x35876 0x4698a | 7 => fin3 0x02143 0x35896 0x4578a | 9 => fin3 0x02143 0x35876 0x4598a | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(105,(c3_127,1070932685713846800)),(135,(c3_127,1070934747298148880)),(61,(c3_190,1070929451621364240)),(76,(c3_190,1070930551132926480)),(91,(c3_090,1070931650643505665)),(106,(c3_252,1070932746111824400)),(121,(c3_198,1070933849129890320)),(136,(c3_252,1070934944598209040)),(62,(c3_190,1070929451621364000)),(77,(c3_190,1070930551132926240)),(92,(c3_090,1070931650643505410)),(107,(c3_252,1070932746111824160)),(122,(c3_198,1070933849129890080)),(137,(c3_252,1070934944598208800)),(109,(c3_254,1070932737552090435)),(124,(c3_195,1070933510629426755)),(139,(c3_254,1070934936038475075)),(154,(c3_261,1070935966830626115)),(110,(c3_254,1070932737552090195)),(125,(c3_195,1070933441909950035)),(140,(c3_254,1070934936038474835)),(155,(c3_261,1070935966830625875))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_267 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,8),(1,2),(3,4),(3,5),(3,6),(4,5),(6,7),(6,9),(6,10),(7,8),(8,9),(8,10)]
  let t : Plan := sw 0 4 1 (fun | 2 => sw 1 7 4 (fun | 2 => sw 3 9 4 (fun | 0 => fin3 0x08a69 0x24987 0x35476 | 5 => fin3 0x036a8 0x24967 0x45987 | 8 => fin3 0x036a8 0x24967 0x35478 | _ => .finish []) | 6 => sw 6 5 9 (fun | 1 => fin3 0x036a8 0x12435 0x45987 | 4 => fin3 0x03598 0x12436 0x46a87 | 10 => fin3 0x03598 0x12436 0x45a87 | _ => .finish []) | 8 => sw 6 4 5 (fun | 2 => fin3 0x03698 0x126a8 0x34765 | 9 => fin3 0x036a8 0x12498 0x34765 | 10 => fin3 0x03698 0x124a8 0x34765 | _ => .finish []) | _ => .finish []) | 5 => sw 6 7 8 (fun | 3 => sw 8 5 6 (fun | 3 => fin3 0x02143 0x05698 0x376a8 | 9 => fin3 0x02143 0x056a8 0x35967 | 10 => fin3 0x02143 0x05698 0x35a67 | _ => .finish []) | 9 => fin3 0x02143 0x05368 0x6798a | 10 => fin3 0x02143 0x05368 0x67a89 | _ => .finish []) | 8 => sw 6 7 8 (fun | 3 => sw 8 5 6 (fun | 3 => fin3 0x02143 0x37698 0x456a8 | 9 => fin3 0x02143 0x35967 0x456a8 | 10 => fin3 0x02143 0x35a67 0x45698 | _ => .finish []) | 9 => fin3 0x02143 0x35486 0x6798a | 10 => fin3 0x02143 0x35486 0x67a89 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_191,1070929451621364240)),(76,(c3_191,1070930551132926480)),(91,(c3_089,1070931650643505665)),(106,(c3_233,1070932204190970240)),(136,(c3_233,1070934403180671360)),(151,(c3_233,1070935498397331840)),(62,(c3_191,1070929451621364000)),(77,(c3_191,1070930551132926240)),(92,(c3_089,1070931650643505410)),(107,(c3_233,1070932135471493760)),(137,(c3_233,1070934334461194880)),(152,(c3_233,1070935429677855360)),(109,(c3_233,1070932410882917475)),(124,(c3_089,1070933849126536500)),(139,(c3_233,1070934609872618595)),(154,(c3_233,1070935705089279075)),(110,(c3_233,1070932342163440995)),(125,(c3_089,1070933849126536245)),(140,(c3_233,1070934541153142115)),(155,(c3_233,1070935636369802595))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_264 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,11),(1,2),(3,4),(3,5),(3,6),(4,5),(6,7),(6,9),(6,10),(7,8),(8,9),(10,11)]
  let t : Plan := sw 4 8 3 (fun | 5 => sw 1 7 8 (fun | 0 => fin3 0x02183 0x076ab 0x35896 | 2 => sw 0 8 5 (fun | 2 => fin3 0x01835 0x036ab 0x27698 | 9 => fin3 0x01835 0x02763 0x096ab | 11 => fin3 0x01835 0x02763 0x698ba | _ => .finish []) | 6 => fin3 0x016ab 0x02183 0x35896 | _ => .finish []) | 7 => sw 9 1 8 (fun | 0 => fin3 0x02183 0x096ab 0x35476 | 2 => sw 6 8 9 (fun | 1 => fin3 0x016ab 0x02983 0x35476 | 7 => fin3 0x01892 0x036ab 0x35478 | 10 => fin3 0x01892 0x038ab 0x35476 | _ => .finish []) | 6 => fin3 0x016ab 0x02183 0x35476 | _ => .finish []) | 9 => sw 7 1 8 (fun | 0 => fin3 0x02183 0x076ab 0x35496 | 2 => sw 6 8 7 (fun | 1 => fin3 0x016ab 0x02783 0x35496 | 9 => fin3 0x01872 0x036ab 0x35498 | 10 => fin3 0x01872 0x038ab 0x35496 | _ => .finish []) | 6 => fin3 0x016ab 0x02183 0x35496 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(105,(c3_126,1070866775414157840)),(120,(c3_129,1070884371106640400)),(135,(c3_126,1070901959249375760)),(61,(c3_188,1070814002900447760)),(76,(c3_188,1070831595086426640)),(91,(c3_081,1070848156479271425)),(106,(c3_250,1070866775414157840)),(121,(c3_256,1070884371106640400)),(136,(c3_250,1070901959249375760)),(151,(c3_263,1070919482715943440)),(62,(c3_188,1070814002900447520)),(77,(c3_188,1070831595086426400)),(92,(c3_081,1070848156479271170)),(107,(c3_250,1070866775414157600)),(122,(c3_256,1070884371106640160)),(137,(c3_250,1070901959249375520)),(152,(c3_263,1070919482715943200)),(123,(c3_131,1070883340311135555)),(109,(c3_255,1070865744618652995)),(124,(c3_258,1070883340311135555)),(139,(c3_255,1070900928453870915)),(154,(c3_224,1070913027661956195)),(169,(c3_260,1070935975387006260)),(110,(c3_255,1070865744618652755)),(125,(c3_258,1070883340311135315)),(140,(c3_255,1070900928453870675)),(155,(c3_224,1070911928150328675)),(170,(c3_260,1070935975387006005)),(172,(c3_265,1070935975390360080)),(158,(c3_266,1070919482715943440)),(173,(c3_267,1070935975390360080)),(174,(c3_265,1070935838488277520))]
  ⟨E,close E t (by decide +kernel) 12 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_440 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,9),(1,2),(3,4),(3,5),(4,5),(6,7),(6,9),(6,10),(7,8),(7,9),(7,10),(8,9)]
  let t : Plan := sw 1 3 0 (fun | 2 => sw 4 7 3 (fun | 5 => fin3 0x02376 0x03579 0x6987a | 6 => fin3 0x02379 0x03546 0x6987a | 8 => sw 10 5 7 (fun | 3 => fin3 0x02376 0x03a69 0x45798 | 4 => fin3 0x02376 0x03579 0x4896a | 6 => fin3 0x02356 0x03769 0x45798 | _ => .finish []) | 9 => fin3 0x02376 0x03549 0x6987a | 10 => sw 8 5 7 (fun | 3 => fin3 0x02379 0x03896 0x4576a | 4 => fin3 0x02376 0x03579 0x4896a | 9 => fin3 0x02359 0x03796 0x4576a | _ => .finish []) | _ => .finish []) | 4 => sw 7 4 1 (fun | 5 => fin3 0x02176 0x03579 0x6987a | 6 => fin3 0x02179 0x03546 0x6987a | 8 => sw 10 5 4 (fun | 3 => fin3 0x02176 0x03a69 0x4897a | 6 => fin3 0x02176 0x03569 0x4897a | 7 => fin3 0x02176 0x03579 0x4896a | _ => .finish []) | 9 => fin3 0x02176 0x03549 0x6987a | 10 => sw 8 5 4 (fun | 3 => fin3 0x02176 0x03879 0x4896a | 7 => fin3 0x02176 0x03579 0x4896a | 9 => fin3 0x02179 0x03596 0x4876a | _ => .finish []) | _ => .finish []) | 5 => sw 7 5 1 (fun | 4 => fin3 0x02176 0x03479 0x6987a | 6 => fin3 0x02179 0x03456 0x6987a | 8 => sw 10 4 5 (fun | 3 => fin3 0x02176 0x03a69 0x5897a | 6 => fin3 0x02176 0x03469 0x5897a | 7 => fin3 0x02176 0x03479 0x5896a | _ => .finish []) | 9 => fin3 0x02176 0x03459 0x6987a | 10 => sw 8 4 5 (fun | 3 => fin3 0x02176 0x03879 0x5896a | 7 => fin3 0x02176 0x03479 0x5896a | 9 => fin3 0x02179 0x03496 0x5876a | _ => .finish []) | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_303,1070928352109740560)),(60,(c3_303,1070929451621364240)),(75,(c3_303,1070930551132926480)),(46,(c3_373,1070928352109740560)),(61,(c3_373,1070929451621364240)),(76,(c3_373,1070930551132926480)),(106,(c3_316,1070932617262805505)),(121,(c3_389,1070933817605502870)),(151,(c3_389,1070935878938147175)),(47,(c3_373,1070928352109740320)),(62,(c3_373,1070929451621364000)),(77,(c3_373,1070930551132926240)),(107,(c3_316,1070932617262805250)),(122,(c3_389,1070933813578971030)),(152,(c3_389,1070935874659957095)),(93,(c3_127,1070931517261284675)),(108,(c3_320,1070932617259451715)),(123,(c3_427,1070933836546978320)),(138,(c3_127,1070934944594855235)),(153,(c3_427,1070935910965850640)),(94,(c3_127,1070931517261284660)),(109,(c3_320,1070932617259451700)),(124,(c3_427,1070933836546916880)),(139,(c3_127,1070934944594855220)),(154,(c3_427,1070935910965789200)),(95,(c3_127,1070931517261284405)),(110,(c3_320,1070932617259451445)),(125,(c3_427,1070933836545872400)),(140,(c3_127,1070934944594854965)),(155,(c3_427,1070935910964744720))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_439 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,11),(1,2),(3,4),(3,5),(4,5),(6,7),(6,9),(6,10),(7,8),(7,10),(7,11),(8,9)]
  let t : Plan := sw 3 11 0 (fun | 4 => sw 1 4 0 (fun | 2 => fin3 0x02453 0x04b76 0x6987a | 5 => fin3 0x02153 0x04b76 0x6987a | 11 => sw 5 11 7 (fun | 1 => fin3 0x02153 0x04576 0x6987a | 3 => fin3 0x021b3 0x04576 0x6987a | 4 => fin3 0x021b4 0x03576 0x6987a | _ => .finish []) | _ => .finish []) | 5 => sw 1 5 0 (fun | 2 => fin3 0x02543 0x05b76 0x6987a | 4 => fin3 0x02143 0x05b76 0x6987a | 11 => sw 4 11 7 (fun | 1 => fin3 0x02143 0x05476 0x6987a | 3 => fin3 0x021b3 0x05476 0x6987a | 5 => fin3 0x021b5 0x03476 0x6987a | _ => .finish []) | _ => .finish []) | 7 => sw 1 4 0 (fun | 2 => fin3 0x02453 0x04376 0x6987a | 3 => sw 0 2 6 (fun | 1 => fin3 0x01354 0x02673 0x6987a | 3 => fin3 0x02354 0x12673 0x6987a | 4 => fin3 0x02453 0x12673 0x6987a | _ => .finish []) | 5 => fin3 0x02153 0x04376 0x6987a | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_302,1070796410714407440)),(60,(c3_302,1070814002900447760)),(75,(c3_302,1070831595086426640)),(120,(c3_322,1070884371358298640)),(46,(c3_372,1070796410714407440)),(61,(c3_372,1070814002900447760)),(76,(c3_372,1070831595086426640)),(106,(c3_315,1070863419064990305)),(121,(c3_415,1070884371358298640)),(136,(c3_406,1070901955222843920)),(151,(c3_386,1070909725103894625)),(47,(c3_372,1070796410714407200)),(62,(c3_372,1070814002900447520)),(77,(c3_372,1070831595086426400)),(107,(c3_315,1070863418796554850)),(122,(c3_415,1070884371358298400)),(137,(c3_406,1070901955222843680)),(152,(c3_386,1070908625592266850)),(93,(c3_128,1070848156475917635)),(108,(c3_424,1070866779440689680)),(123,(c3_435,1070884371358298640)),(138,(c3_430,1070901955222843920)),(153,(c3_431,1070916180956480835)),(168,(c3_265,1070935910714192400)),(94,(c3_128,1070848156475917620)),(109,(c3_424,1070866779440628240)),(124,(c3_435,1070884371358237200)),(139,(c3_430,1070901955222782480)),(154,(c3_431,1070916180956480820)),(169,(c3_265,1070935910714130960)),(95,(c3_128,1070848156475917365)),(110,(c3_424,1070866779439583760)),(125,(c3_435,1070884371357192720)),(140,(c3_430,1070901955221738000)),(155,(c3_431,1070916180956480565)),(170,(c3_265,1070935910713086480)),(174,(c3_440,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 12 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_441 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,7),(1,2),(3,4),(3,5),(4,5),(6,7),(6,9),(6,10),(7,8),(7,11),(8,9),(10,11)]
  let t : Plan := sw 1 3 0 (fun | 2 => sw 4 8 3 (fun | 5 => sw 0 6 3 (fun | 2 => fin3 0x06ab7 0x23876 0x35896 | 9 => fin3 0x02389 0x06ab7 0x35876 | 10 => fin3 0x02387 0x067ba 0x35896 | _ => .finish []) | 7 => sw 6 9 8 (fun | 0 => sw 2 11 7 (fun | 0 => fin3 0x03547 0x096ab 0x23867 | 3 => fin3 0x02769 0x03547 0x386ab | 10 => fin3 0x02769 0x03547 0x2386a | _ => .finish []) | 7 => fin3 0x02386 0x03547 0x697ba | 10 => fin3 0x02386 0x03547 0x67ba9 | _ => .finish []) | 9 => sw 11 5 7 (fun | 3 => fin3 0x02387 0x03ba6 0x45769 | 4 => fin3 0x02357 0x03876 0x496ab | 10 => fin3 0x02357 0x03876 0x45a69 | _ => .finish []) | _ => .finish []) | 4 => sw 8 4 1 (fun | 5 => sw 6 0 9 (fun | 2 => fin3 0x03589 0x06ab7 0x12678 | 3 => fin3 0x02189 0x06ab7 0x35876 | 10 => fin3 0x02187 0x03589 0x067ba | _ => .finish []) | 7 => sw 1 11 2 (fun | 7 => fin3 0x02ba6 0x03547 0x17698 | 8 => fin3 0x02b76 0x03547 0x698ba | 10 => fin3 0x02b76 0x03547 0x1896a | _ => .finish []) | 9 => sw 5 11 3 (fun | 4 => fin3 0x02187 0x03b76 0x496ab | 7 => fin3 0x02187 0x03ba6 0x45769 | 10 => fin3 0x02187 0x03b76 0x45a69 | _ => .finish []) | _ => .finish []) | 5 => sw 8 5 1 (fun | 4 => sw 6 0 9 (fun | 2 => fin3 0x03489 0x06ab7 0x12678 | 3 => fin3 0x02189 0x06ab7 0x34876 | 10 => fin3 0x02187 0x03489 0x067ba | _ => .finish []) | 7 => sw 1 11 2 (fun | 7 => fin3 0x02ba6 0x03457 0x17698 | 8 => fin3 0x02b76 0x03457 0x698ba | 10 => fin3 0x02b76 0x03457 0x1896a | _ => .finish []) | 9 => sw 4 11 3 (fun | 5 => fin3 0x02187 0x03b76 0x596ab | 7 => fin3 0x02187 0x03ba6 0x45967 | 10 => fin3 0x02187 0x03b76 0x4596a | _ => .finish []) | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_304,1070796410714407440)),(60,(c3_304,1070814002900447760)),(75,(c3_304,1070831595086426640)),(46,(c3_374,1070796410714407440)),(61,(c3_374,1070814002900447760)),(76,(c3_374,1070831595086426640)),(121,(c3_386,1070874412402880880)),(136,(c3_386,1070891939912757600)),(151,(c3_386,1070909725103894880)),(166,(c3_386,1070927252580217200)),(47,(c3_374,1070796410714407200)),(62,(c3_374,1070814002900447520)),(77,(c3_374,1070831595086426400)),(122,(c3_386,1070873312891253360)),(137,(c3_386,1070890840401130080)),(152,(c3_386,1070908625592267360)),(167,(c3_386,1070926153068589680)),(93,(c3_126,1070848156475917635)),(108,(c3_126,1070866775410804035)),(123,(c3_431,1070883328234893840)),(138,(c3_431,1070901955222843920)),(153,(c3_431,1070916180959834640)),(168,(c3_431,1070934799391404560)),(94,(c3_126,1070848156475917620)),(109,(c3_126,1070866775410804020)),(124,(c3_431,1070883328234832400)),(139,(c3_431,1070901955222782480)),(154,(c3_431,1070916180959773200)),(169,(c3_431,1070934799391343120)),(95,(c3_126,1070848156475917365)),(110,(c3_126,1070866775410803765)),(125,(c3_431,1070883328233787920)),(140,(c3_431,1070901955221738000)),(155,(c3_431,1070916180958728720)),(170,(c3_431,1070934799390298640)),(158,(c3_440,1070917159407071760)),(174,(c3_440,1070935838488277520))]
  ⟨E,close E t (by decide +kernel) 12 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_442 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,11),(1,2),(3,4),(3,5),(4,5),(6,7),(6,8),(6,9),(7,8),(8,9),(8,10),(10,11)]
  let t : Plan := sw 0 7 1 (fun | 2 => sw 1 3 2 (fun | 4 => sw 9 5 3 (fun | 4 => fin3 0x068ab 0x14967 0x23987 | 6 => fin3 0x068ab 0x14567 0x23987 | 8 => fin3 0x068ab 0x14587 0x23967 | _ => .finish []) | 5 => sw 9 4 3 (fun | 5 => fin3 0x068ab 0x15967 0x23987 | 6 => fin3 0x068ab 0x15467 0x23987 | 8 => fin3 0x068ab 0x15487 0x23967 | _ => .finish []) | 7 => sw 4 9 3 (fun | 5 => fin3 0x068ab 0x23967 0x35987 | 6 => fin3 0x068ab 0x23987 0x35467 | 8 => fin3 0x068ab 0x23967 0x35487 | _ => .finish []) | _ => .finish []) | 8 => sw 9 3 6 (fun | 4 => sw 5 11 3 (fun | 0 => fin3 0x02176 0x05498 0x368ab | 4 => fin3 0x02176 0x0863b 0x498ab | 10 => fin3 0x02176 0x0863b 0x45a89 | _ => .finish []) | 5 => sw 4 11 3 (fun | 0 => fin3 0x02176 0x04598 0x368ab | 5 => fin3 0x02176 0x0863b 0x598ab | 10 => fin3 0x02176 0x0863b 0x4598a | _ => .finish []) | 8 => sw 4 11 3 (fun | 0 => fin3 0x02176 0x04538 0x368ab | 5 => fin3 0x02176 0x0835b 0x368ab | 10 => fin3 0x02176 0x0863b 0x354a8 | _ => .finish []) | _ => .finish []) | 11 => sw 9 3 6 (fun | 4 => sw 5 11 3 (fun | 4 => fin3 0x02176 0x3687b 0x498ab | 7 => fin3 0x02176 0x368ab 0x45789 | 10 => fin3 0x02176 0x3687b 0x45a89 | _ => .finish []) | 5 => sw 4 11 3 (fun | 5 => fin3 0x02176 0x3687b 0x598ab | 7 => fin3 0x02176 0x368ab 0x45987 | 10 => fin3 0x02176 0x3687b 0x4598a | _ => .finish []) | 8 => sw 4 11 3 (fun | 5 => fin3 0x02176 0x35b78 0x368ab | 7 => fin3 0x02176 0x35478 0x368ab | 10 => fin3 0x02176 0x354a8 0x3687b | _ => .finish []) | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_305,1070796410714407440)),(60,(c3_305,1070814002900447760)),(75,(c3_305,1070831595086426640)),(46,(c3_375,1070796410714407440)),(61,(c3_375,1070814002900447760)),(76,(c3_375,1070831595086426640)),(106,(c3_403,1070866779440689680)),(121,(c3_315,1070883340566147585)),(136,(c3_403,1070901955222843920)),(151,(c3_422,1070919482715943440)),(47,(c3_375,1070796410714407200)),(62,(c3_375,1070814002900447520)),(77,(c3_375,1070831595086426400)),(107,(c3_403,1070866779440689440)),(122,(c3_315,1070883340566147330)),(137,(c3_403,1070901955222843680)),(152,(c3_422,1070919482715943200)),(93,(c3_131,1070848156475917635)),(108,(c3_426,1070866779440689680)),(123,(c3_319,1070883340562793795)),(138,(c3_426,1070901955222843920)),(153,(c3_438,1070919482715943440)),(168,(c3_266,1070935975387006275)),(94,(c3_131,1070848156475917620)),(109,(c3_426,1070866779440628240)),(124,(c3_319,1070883340562793780)),(139,(c3_426,1070901955222782480)),(154,(c3_438,1070919482715882000)),(169,(c3_266,1070935975387006260)),(95,(c3_131,1070848156475917365)),(110,(c3_426,1070866779439583760)),(125,(c3_319,1070883340562793525)),(140,(c3_426,1070901955221738000)),(155,(c3_438,1070919482714837520)),(170,(c3_266,1070935975387006005)),(172,(c3_440,1070934747298148880)),(174,(c3_440,1070932685713846800))]
  ⟨E,close E t (by decide +kernel) 12 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_443 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,11),(1,2),(3,4),(3,5),(4,5),(6,7),(6,9),(6,10),(7,8),(8,9),(8,10),(8,11)]
  let t : Plan := sw 1 3 0 (fun | 2 => sw 4 7 3 (fun | 5 => sw 0 9 3 (fun | 2 => fin3 0x06a8b 0x23769 0x35789 | 8 => fin3 0x02378 0x06a8b 0x35769 | 11 => fin3 0x02376 0x35789 0x69b8a | _ => .finish []) | 6 => sw 6 2 9 (fun | 3 => fin3 0x0298b 0x03546 0x36a87 | 4 => fin3 0x02453 0x06a8b 0x23789 | 10 => fin3 0x0298b 0x03546 0x2378a | _ => .finish []) | 8 => sw 6 3 2 (fun | 5 => fin3 0x02673 0x0698b 0x456a8 | 9 => fin3 0x02673 0x06a8b 0x35489 | 10 => fin3 0x02673 0x0698b 0x3548a | _ => .finish []) | _ => .finish []) | 4 => sw 7 4 1 (fun | 5 => sw 0 9 8 (fun | 2 => fin3 0x03578 0x06a8b 0x12967 | 3 => fin3 0x02178 0x06a8b 0x35769 | 11 => fin3 0x02176 0x03578 0x69b8a | _ => .finish []) | 6 => sw 2 6 1 (fun | 4 => fin3 0x02453 0x0698b 0x16a87 | 9 => fin3 0x0298b 0x03546 0x16a87 | 10 => fin3 0x02a8b 0x03546 0x16987 | _ => .finish []) | 8 => sw 3 6 5 (fun | 7 => fin3 0x02173 0x0698b 0x456a8 | 9 => fin3 0x02176 0x0398b 0x456a8 | 10 => fin3 0x02176 0x03a8b 0x45698 | _ => .finish []) | _ => .finish []) | 5 => sw 7 5 1 (fun | 4 => sw 0 9 8 (fun | 2 => fin3 0x03478 0x06a8b 0x12967 | 3 => fin3 0x02178 0x06a8b 0x34769 | 11 => fin3 0x02176 0x03478 0x69b8a | _ => .finish []) | 6 => sw 2 6 1 (fun | 5 => fin3 0x02543 0x0698b 0x16a87 | 9 => fin3 0x0298b 0x03456 0x16a87 | 10 => fin3 0x02a8b 0x03456 0x16987 | _ => .finish []) | 8 => sw 3 6 4 (fun | 7 => fin3 0x02173 0x0698b 0x458a6 | 9 => fin3 0x02176 0x0398b 0x458a6 | 10 => fin3 0x02176 0x03a8b 0x45896 | _ => .finish []) | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_306,1070796410714407440)),(60,(c3_306,1070814002900447760)),(75,(c3_306,1070831595086426640)),(46,(c3_376,1070796410714407440)),(61,(c3_376,1070814002900447760)),(76,(c3_376,1070831595086426640)),(106,(c3_404,1070866779440689680)),(121,(c3_408,1070884371358298640)),(136,(c3_404,1070901955222843920)),(151,(c3_404,1070919478689411600)),(47,(c3_376,1070796410714407200)),(62,(c3_376,1070814002900447520)),(77,(c3_376,1070831595086426400)),(107,(c3_404,1070866779440689440)),(122,(c3_408,1070884371358298400)),(137,(c3_404,1070901955222843680)),(152,(c3_404,1070919478689411360)),(93,(c3_130,1070848156475917635)),(108,(c3_428,1070866779440689680)),(123,(c3_433,1070884371358298640)),(138,(c3_428,1070901955222843920)),(153,(c3_428,1070919478689411600)),(168,(c3_267,1070935966833979920)),(94,(c3_130,1070848156475917620)),(109,(c3_428,1070866779440628240)),(124,(c3_433,1070884371358237200)),(139,(c3_428,1070901955222782480)),(154,(c3_428,1070919478689350160)),(169,(c3_267,1070935966833918480)),(95,(c3_130,1070848156475917365)),(110,(c3_428,1070866779439583760)),(125,(c3_433,1070884371357192720)),(140,(c3_428,1070901955221738000)),(155,(c3_428,1070919478688305680)),(170,(c3_267,1070935966832874000))]
  ⟨E,close E t (by decide +kernel) 12 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_444 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,8),(1,2),(3,4),(3,5),(4,5),(6,7),(6,9),(6,10),(7,8),(8,9),(8,11),(10,11)]
  let t : Plan := sw 1 3 0 (fun | 2 => sw 4 7 3 (fun | 5 => fin3 0x02376 0x03578 0x698ba | 6 => fin3 0x02378 0x03546 0x698ba | 8 => fin3 0x02376 0x03548 0x698ba | _ => .finish []) | 4 => sw 7 4 1 (fun | 5 => fin3 0x02176 0x03578 0x698ba | 6 => fin3 0x02178 0x03546 0x698ba | 8 => fin3 0x02176 0x03548 0x698ba | _ => .finish []) | 5 => sw 7 5 1 (fun | 4 => fin3 0x02176 0x03478 0x698ba | 6 => fin3 0x02178 0x03456 0x698ba | 8 => fin3 0x02176 0x03458 0x698ba | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_307,1070796410714407440)),(60,(c3_307,1070814002900447760)),(75,(c3_307,1070831595086426640)),(46,(c3_377,1070796410714407440)),(61,(c3_377,1070814002900447760)),(76,(c3_377,1070831595086426640)),(106,(c3_405,1070866779440689680)),(136,(c3_405,1070901955222843920)),(151,(c3_404,1070919478689411585)),(166,(c3_404,1070935970860511745)),(47,(c3_377,1070796410714407200)),(62,(c3_377,1070814002900447520)),(77,(c3_377,1070831595086426400)),(107,(c3_405,1070866779440689440)),(137,(c3_405,1070901955222843680)),(152,(c3_404,1070919478689411330)),(167,(c3_404,1070935970860511490)),(93,(c3_129,1070848156475917635)),(108,(c3_429,1070866779440689680)),(123,(c3_129,1070884371103286595)),(138,(c3_429,1070901955222843920)),(153,(c3_428,1070919478686057795)),(168,(c3_428,1070935970857157955)),(94,(c3_129,1070848156475917620)),(109,(c3_429,1070866779440628240)),(124,(c3_129,1070884371103286580)),(139,(c3_429,1070901955222782480)),(154,(c3_428,1070919478686057780)),(169,(c3_428,1070935970857157940)),(95,(c3_129,1070848156475917365)),(110,(c3_429,1070866779439583760)),(125,(c3_129,1070884371103286325)),(140,(c3_429,1070901955221738000)),(155,(c3_428,1070919478686057525)),(170,(c3_428,1070935970857157685))]
  ⟨E,close E t (by decide +kernel) 12 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_269 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,6),(0,12),(1,2),(3,4),(3,5),(4,5),(6,7),(6,9),(6,10),(7,8),(8,9),(10,11),(11,12)]
  let t : Plan := sw 1 3 0 (fun | 2 => sw 8 12 0 (fun | 7 => sw 4 9 3 (fun | 5 => fin3 0x02396 0x03598 0x67cba | 6 => fin3 0x02398 0x03546 0x67cba | 8 => fin3 0x02396 0x03548 0x67cba | _ => .finish []) | 9 => sw 4 7 3 (fun | 5 => fin3 0x02376 0x03578 0x69cba | 6 => fin3 0x02378 0x03546 0x69cba | 8 => fin3 0x02376 0x03548 0x69cba | _ => .finish []) | 11 => sw 4 7 3 (fun | 5 => fin3 0x02376 0x03578 0x698ba | 6 => fin3 0x02378 0x03546 0x698ba | 8 => fin3 0x02376 0x03548 0x698ba | _ => .finish []) | _ => .finish []) | 4 => sw 4 11 1 (fun | 5 => sw 1 8 2 (fun | 7 => fin3 0x02896 0x035bc 0x176ab | 9 => fin3 0x02876 0x035bc 0x196ab | 11 => fin3 0x02876 0x035bc 0x698ba | _ => .finish []) | 10 => sw 5 8 4 (fun | 3 => fin3 0x021bc 0x03876 0x4896a | 7 => fin3 0x021bc 0x03576 0x4896a | 9 => fin3 0x021bc 0x03596 0x4876a | _ => .finish []) | 12 => sw 1 8 11 (fun | 2 => fin3 0x02876 0x0354c 0x698ba | 7 => fin3 0x02176 0x0354c 0x698ba | 9 => fin3 0x02196 0x0354c 0x678ba | _ => .finish []) | _ => .finish []) | 5 => sw 5 11 1 (fun | 4 => sw 1 8 2 (fun | 7 => fin3 0x02896 0x034bc 0x176ab | 9 => fin3 0x02876 0x034bc 0x196ab | 11 => fin3 0x02876 0x034bc 0x698ba | _ => .finish []) | 10 => sw 4 8 5 (fun | 3 => fin3 0x021bc 0x03876 0x5896a | 7 => fin3 0x021bc 0x03476 0x5896a | 9 => fin3 0x021bc 0x03496 0x5876a | _ => .finish []) | 12 => sw 1 8 11 (fun | 2 => fin3 0x02876 0x0345c 0x698ba | 7 => fin3 0x02176 0x0345c 0x698ba | 9 => fin3 0x02196 0x0345c 0x678ba | _ => .finish []) | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(45,(c3_270,1068421465598411280)),(60,(c3_270,1068702940575117840)),(75,(c3_270,1068984415551762960)),(120,(c3_308,1069828840195633680)),(46,(c3_323,1068421465598411280)),(61,(c3_323,1068702940575117840)),(76,(c3_323,1068984415551762960)),(106,(c3_378,1069547365487358480)),(121,(c3_407,1069828840195633680)),(136,(c3_378,1070110306850845200)),(151,(c3_416,1070391717134610960)),(166,(c3_419,1070672092599693840)),(47,(c3_323,1068421465598411040)),(62,(c3_323,1068702940575117600)),(77,(c3_323,1068984415551762720)),(107,(c3_378,1069547365487358240)),(122,(c3_407,1069828840195633440)),(137,(c3_378,1070110306850844960)),(152,(c3_416,1070391717134610720)),(167,(c3_419,1070672092599693600)),(93,(c3_001,1069230843590935875)),(108,(c3_423,1069547365487358480)),(123,(c3_432,1069828840195633680)),(138,(c3_423,1070110306850845200)),(153,(c3_436,1070391717134610960)),(168,(c3_437,1070672092599693840)),(183,(c3_264,1070935975387006275)),(94,(c3_001,1069230843590935860)),(109,(c3_423,1069547365487297040)),(124,(c3_432,1069828840195572240)),(139,(c3_423,1070110306850783760)),(154,(c3_436,1070391717134549520)),(169,(c3_437,1070672092599632400)),(184,(c3_264,1070935975387006260)),(95,(c3_001,1069230843590935605)),(110,(c3_423,1069547365486252560)),(125,(c3_432,1069828840194527760)),(140,(c3_423,1070110306849739280)),(155,(c3_436,1070391717133505040)),(170,(c3_437,1070672092598587920)),(185,(c3_264,1070935975387006005)),(172,(c3_439,1070672092599693840)),(187,(c3_441,1070935975390360080)),(158,(c3_442,1070391717134610960)),(173,(c3_443,1070672092599693840)),(188,(c3_444,1070935975390360080)),(174,(c3_439,1070671955697611280)),(189,(c3_441,1070935838488277520))]
  ⟨E,close E t (by decide +kernel) 13 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

end BHP.FiveGame.Packed
open BHP.FiveGame.Packed

open SimpleGraph AlspachConjecture
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1_H1_R1.H4 := c3_269.property
