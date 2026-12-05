import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H4_R1_H1_R1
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
private def c3_004 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(3,4),(3,7)]
  let t : Plan := sw 1 3 2 (fun | 5 => fin3 0x01432 0x03716 0x05318 | 6 => fin3 0x01432 0x03715 0x06318 | 8 => fin3 0x01432 0x03715 0x06138 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := []
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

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
private def c3_010 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(1,5),(1,6),(2,7),(2,8),(3,4),(3,7)]
  let t : Plan := fin3 0x01372 0x03415 0x06128
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(124,(c3_007,1070935975390298640)),(110,(c3_009,1070935971360683280)),(111,(c3_009,1070935971343906320))]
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
private def c3_012 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6),(3,4),(3,7),(4,8),(7,8)]
  let t : Plan := sw 0 3 2 (fun | 5 => fin3 0x01234 0x03516 0x13784 | 6 => fin3 0x01234 0x03615 0x13784 | 7 => fin3 0x01487 0x03215 0x04316 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(107,(c3_007,1070935971363828240)),(122,(c3_007,1070935975390298640)),(110,(c3_007,1070935971360748560)),(125,(c3_007,1070935975387284240)),(111,(c3_007,1070935971344036880)),(126,(c3_007,1070935975370572560))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_003 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,9),(1,2),(1,3),(1,4),(1,5),(1,6),(3,4),(3,7),(7,8),(8,9)]
  let t : Plan := sw 1 3 2 (fun | 5 => fin3 0x01432 0x03789 0x05316 | 6 => fin3 0x01432 0x03789 0x05136 | 7 => fin3 0x01789 0x02315 0x03416 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_004,1070935910965850640)),(107,(c3_005,1070935842514809360)),(122,(c3_010,1070935910965850640)),(124,(c3_011,1070935910965850640)),(139,(c3_012,1070935975390360080)),(110,(c3_005,1070935842511664400)),(125,(c3_010,1070935910962705680)),(111,(c3_005,1070935842494887440)),(126,(c3_010,1070935910945928720))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_014 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(1,7),(1,8),(2,5),(2,6),(3,4),(3,7)]
  let t : Plan := sw 0 4 2 (fun | 5 => fin3 0x01426 0x03718 0x12543 | 6 => fin3 0x01425 0x03718 0x12643 | 8 => fin3 0x01425 0x03126 0x17348 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(79,(c3_009,1070935962267628560)),(94,(c3_009,1070935966294160400)),(110,(c3_009,1070935970857366800)),(111,(c3_009,1070935970588931600))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_015 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(1,7),(1,8),(3,4),(3,5),(3,6),(3,7)]
  let t : Plan := fin3 0x01435 0x02136 0x03718
  let rows : List (ℕ × (Cert 3 × ℕ)) := []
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
private def c3_013 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,7),(0,9),(1,2),(1,3),(1,4),(1,8),(1,9),(3,4),(3,8),(5,6),(6,7)]
  let t : Plan := sw 4 6 1 (fun | 3 => fin3 0x01365 0x02167 0x03819 | 5 => fin3 0x01345 0x02167 0x03819 | 7 => fin3 0x01347 0x02165 0x03819 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_004,1070935773812109840)),(92,(c3_014,1070935773812109840)),(93,(c3_015,1070935773812109840)),(79,(c3_005,1070935695996498960)),(94,(c3_016,1070935773812109840)),(109,(c3_005,1070935824845517840)),(125,(c3_005,1070935902154667280)),(126,(c3_016,1070935910177452560)),(141,(c3_014,1070935949905770000)),(127,(c3_005,1070935893564733200))]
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
private def c3_018 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(2,3),(2,5),(2,6),(2,7),(3,4),(7,8)]
  let t : Plan := fin3 0x01325 0x02143 0x06278
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(79,(c3_019,1070935962791719440)),(94,(c3_019,1070935967085638160)),(109,(c3_006,1070935971363828000)),(124,(c3_006,1070935975390359810))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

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
private def c3_024 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(2,5),(2,6),(3,4),(3,5),(4,5),(4,7)]
  let t : Plan := fin3 0x01345 0x02147 0x03526
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(94,(c3_008,1070935975136665920))]
  ⟨E,close E t (by decide +kernel) 8 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_023 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(2,5),(2,6),(3,4),(3,7),(4,7),(4,8)]
  let t : Plan := sw 0 4 2 (fun | 5 => fin3 0x01426 0x03748 0x12543 | 6 => fin3 0x01425 0x03748 0x12643 | 7 => fin3 0x01425 0x03126 0x07348 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(107,(c3_006,1070935971363828000)),(79,(c3_009,1070935962267627840)),(94,(c3_009,1070935966294159680)),(110,(c3_024,1070935971363828240)),(111,(c3_024,1070935971348099600))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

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
private def c3_030 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(2,5),(2,6),(3,4),(3,7),(5,7),(5,8)]
  let t : Plan := fin3 0x01375 0x02143 0x06258
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(79,(c3_009,1070935962267627840)),(94,(c3_022,1070935967085638160)),(124,(c3_026,1070935975390298640)),(111,(c3_029,1070935971348099600))]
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
private def c3_033 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,6),(0,7),(1,2),(1,3),(1,4),(2,3),(2,5),(3,4),(4,5),(5,6),(5,7)]
  let t : Plan := fin3 0x01256 0x02314 0x03457
  let rows : List (ℕ × (Cert 3 × ℕ)) := []
  ⟨E,close E t (by decide +kernel) 8 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_032 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,6),(0,8),(1,2),(1,3),(1,4),(2,3),(2,7),(3,4),(4,5),(5,6),(7,8)]
  let t : Plan := fin3 0x01278 0x02314 0x03456
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(77,(c3_019,1070935962791719440)),(109,(c3_019,1070935970813256720)),(110,(c3_033,1070935971363828240)),(125,(c3_022,1070935975138632720)),(111,(c3_022,1070935971348038160))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_035 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(4,5),(4,6),(4,7)]
  let t : Plan := fin3 0x01245 0x02346 0x03147
  let rows : List (ℕ × (Cert 3 × ℕ)) := []
  ⟨E,close E t (by decide +kernel) 8 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_036 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(2,3),(2,5),(3,4),(4,5),(4,6),(5,7)]
  let t : Plan := fin3 0x01257 0x02345 0x03146
  let rows : List (ℕ × (Cert 3 × ℕ)) := []
  ⟨E,close E t (by decide +kernel) 8 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_034 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(2,3),(2,7),(3,4),(4,5),(4,6),(7,8)]
  let t : Plan := fin3 0x01278 0x02345 0x03146
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(109,(c3_035,1070935971363828240)),(124,(c3_006,1070935975390228740)),(110,(c3_036,1070935971363828240)),(111,(c3_036,1070935971348099600))]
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
private def c3_037 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,7),(0,8),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(4,8),(5,6),(6,7)]
  let t : Plan := sw 1 5 2 (fun | 3 => fin3 0x01423 0x02567 0x05348 | 4 => fin3 0x01345 0x02567 0x03248 | 6 => fin3 0x01425 0x02348 0x03167 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_006,1070935967085638160)),(92,(c3_006,1070935967085637920)),(93,(c3_006,1070935967085633840)),(79,(c3_019,1070935962508534800)),(94,(c3_035,1070935967085638160)),(109,(c3_019,1070935970561598480)),(126,(c3_038,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_039 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(1,3),(1,4),(2,3),(2,8),(3,4),(4,8),(5,6),(6,7)]
  let t : Plan := sw 0 6 1 (fun | 2 => fin3 0x03265 0x04167 0x12843 | 3 => fin3 0x02165 0x04367 0x13284 | 4 => fin3 0x02165 0x03467 0x13284 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_007,1070935967085638160)),(92,(c3_006,1070935967085637890)),(93,(c3_007,1070935967085630000)),(94,(c3_006,1070935967085506820)),(125,(c3_021,1070935975390298640)),(126,(c3_033,1070935975374631440)),(127,(c3_021,1070935974855524880))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_040 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,7),(0,8),(1,2),(1,3),(1,4),(2,3),(2,5),(3,4),(5,6),(5,8),(6,7)]
  let t : Plan := fin3 0x01325 0x02143 0x07658
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_009,1070935967085638160)),(93,(c3_009,1070935967085630000)),(79,(c3_019,1070935962508534800)),(94,(c3_036,1070935967085638160)),(109,(c3_022,1070935971363766800)),(124,(c3_021,1070935975390298640))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_041 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,7),(0,8),(1,2),(1,3),(1,4),(2,3),(2,6),(3,4),(5,6),(6,7),(6,8)]
  let t : Plan := sw 0 1 4 (fun | 5 => fin3 0x01567 0x02134 0x03268 | 7 => fin3 0x01765 0x02134 0x03268 | 8 => fin3 0x01865 0x02134 0x03267 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(79,(c3_033,1070935962791719440)),(94,(c3_035,1070935967085638160)),(109,(c3_033,1070935971348099600)),(124,(c3_033,1070935975374631440))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_042 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(2,3),(2,8),(3,4),(5,6),(6,7),(6,8)]
  let t : Plan := sw 0 1 4 (fun | 5 => fin3 0x01234 0x02867 0x03156 | 6 => fin3 0x01234 0x02865 0x03167 | 7 => fin3 0x01234 0x02865 0x03176 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(79,(c3_022,1070935962539992080)),(94,(c3_006,1070935967085506820)),(109,(c3_022,1070935970593055760)),(124,(c3_038,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_031 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,7),(0,9),(1,2),(1,3),(1,4),(2,3),(2,8),(3,4),(5,6),(6,7),(8,9)]
  let t : Plan := sw 1 5 2 (fun | 3 => fin3 0x01432 0x03567 0x05289 | 4 => fin3 0x01345 0x02567 0x03289 | 6 => fin3 0x01432 0x03167 0x05289 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_005,1070935773812109840)),(92,(c3_018,1070935773812109840)),(93,(c3_005,1070935773812101680)),(79,(c3_032,1070935705093681680)),(94,(c3_034,1070935773812109840)),(109,(c3_032,1070935842499080720)),(124,(c3_037,1070935910965850640)),(139,(c3_039,1070935975390360080)),(125,(c3_040,1070935910965850640)),(126,(c3_041,1070935910965850640)),(141,(c3_042,1070935975390360080)),(127,(c3_040,1070935910431076880))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_044 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(2,7),(2,8),(3,4),(3,5),(3,6),(3,7)]
  let t : Plan := fin3 0x01435 0x02136 0x03728
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(124,(c3_006,1070935975390232835))]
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
private def c3_046 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(2,7),(2,8),(3,4),(3,7),(4,5),(4,6)]
  let t : Plan := fin3 0x01345 0x02146 0x03728
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(124,(c3_007,1070935975390286400)),(110,(c3_024,1070935970860511760)),(111,(c3_024,1070935970593124880))]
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
private def c3_048 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(2,6),(2,8),(3,4),(3,8),(5,6),(6,7)]
  let t : Plan := sw 0 1 4 (fun | 5 => fin3 0x01267 0x02834 0x03156 | 6 => fin3 0x01265 0x02834 0x03167 | 7 => fin3 0x01265 0x02834 0x03176 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(79,(c3_026,1070935962787452480)),(94,(c3_007,1070935967085564480)),(109,(c3_026,1070935971343832640)),(125,(c3_029,1070935975390360080)),(127,(c3_029,1070935974855586320))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_043 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,7),(0,9),(1,2),(1,3),(1,4),(2,8),(2,9),(3,4),(3,8),(5,6),(6,7)]
  let t : Plan := sw 4 5 0 (fun | 1 => fin3 0x01567 0x02134 0x03829 | 3 => fin3 0x01382 0x03567 0x04129 | 6 => fin3 0x01382 0x03467 0x04129 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_010,1070935773812109840)),(92,(c3_011,1070935768478979330)),(93,(c3_044,1070935773812109840)),(79,(c3_045,1070935705093681680)),(94,(c3_046,1070935773812109840)),(109,(c3_045,1070935842499080720)),(139,(c3_039,1070935975390298640)),(125,(c3_028,1070935902157812240)),(126,(c3_047,1070935910965850640)),(141,(c3_048,1070935975390360080)),(127,(c3_028,1070935893569974800))]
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
private def c3_052 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,6),(0,8),(1,2),(1,3),(1,4),(3,4),(3,7),(4,5),(4,7),(4,8),(5,6)]
  let t : Plan := fin3 0x01374 0x02143 0x06548
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(77,(c3_009,1070935962267627840)),(107,(c3_019,1070935970813256720)),(111,(c3_009,1070935969782653760))]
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
private def c3_054 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,6),(0,8),(1,2),(1,3),(1,4),(3,4),(3,7),(4,5),(5,6),(5,7),(5,8)]
  let t : Plan := fin3 0x01456 0x02134 0x03758
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(77,(c3_006,1070935962539999490)),(107,(c3_033,1070935971363828240))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_055 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(3,4),(3,7),(4,5),(5,6),(5,8),(7,8)]
  let t : Plan := fin3 0x01456 0x02134 0x03785
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_009,1070935975055012880)),(107,(c3_022,1070935970860442640)),(122,(c3_026,1070935975387141440)),(111,(c3_029,1070935969667507280))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_056 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,6),(0,8),(1,2),(1,3),(1,4),(3,4),(3,6),(4,5),(5,6),(6,7),(7,8)]
  let t : Plan := fin3 0x01456 0x02134 0x03678
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_007,1070935970589062160)),(77,(c3_021,1070935962791719440)),(107,(c3_026,1070935970593124880)),(109,(c3_009,1070935969782653760)),(125,(c3_029,1070935973962409040))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_057 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,6),(0,8),(1,2),(1,3),(1,4),(3,4),(3,7),(4,5),(5,6),(6,7),(6,8)]
  let t : Plan := fin3 0x01376 0x02143 0x04568
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(77,(c3_022,1070935962791719440)),(107,(c3_022,1070935971348038160))]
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
private def c3_059 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(3,4),(3,7),(4,5),(4,6),(4,7),(4,8)]
  let t : Plan := fin3 0x01345 0x02146 0x03748
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(107,(c3_035,1070935971363828240))]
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
private def c3_060 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(3,4),(3,5),(4,5),(4,6),(5,7),(7,8)]
  let t : Plan := fin3 0x01345 0x02146 0x03578
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_006,1070935970857374480)),(107,(c3_024,1070935970860511760)),(124,(c3_009,1070935974044193600)),(111,(c3_061,1070935971363828240))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_062 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,8),(1,2),(1,3),(1,4),(3,4),(3,7),(4,5),(4,6),(5,7),(5,8)]
  let t : Plan := fin3 0x01345 0x02146 0x03758
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(107,(c3_036,1070935971363828240)),(111,(c3_061,1070935971348099600))]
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
private def c3_064 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,7),(0,8),(1,2),(1,3),(1,4),(3,4),(3,6),(4,6),(4,8),(5,6),(6,7)]
  let t : Plan := fin3 0x01365 0x02143 0x07648
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(92,(c3_006,1070935967085637920))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_065 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(3,4),(3,8),(4,6),(4,8),(5,6),(6,7)]
  let t : Plan := sw 0 1 4 (fun | 5 => fin3 0x01384 0x02156 0x03467 | 6 => fin3 0x01384 0x02165 0x03467 | 7 => fin3 0x01384 0x02176 0x03465 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(122,(c3_038,1070935975390360080)),(125,(c3_061,1070935975390360080)),(127,(c3_061,1070935974855586320))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_063 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,7),(0,9),(1,2),(1,3),(1,4),(3,4),(3,8),(4,8),(4,9),(5,6),(6,7)]
  let t : Plan := sw 6 8 3 (fun | 4 => fin3 0x01365 0x02143 0x07649 | 5 => fin3 0x01367 0x02143 0x05849 | 7 => fin3 0x01365 0x02143 0x07849 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_011,1070935773812109840)),(92,(c3_023,1070935773812109840)),(122,(c3_037,1070935910965850640)),(93,(c3_044,1070935769785435155)),(79,(c3_052,1070935705093681680)),(94,(c3_059,1070935773812109840)),(109,(c3_052,1070935842499080720)),(125,(c3_060,1070935902157812240)),(126,(c3_064,1070935910965850640)),(141,(c3_065,1070935975390360080)),(127,(c3_060,1070935893569974800))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_066 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,7),(1,2),(1,3),(1,4),(3,4),(3,8),(4,9),(5,6),(6,7),(8,9)]
  let t : Plan := sw 6 8 3 (fun | 5 => fin3 0x01367 0x02143 0x04985 | 7 => fin3 0x01365 0x02143 0x04987 | 9 => fin3 0x01365 0x02143 0x04967 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_012,1070935773812109840)),(92,(c3_025,1070935773812109840)),(122,(c3_039,1070935910965850640)),(137,(c3_039,1070935975390298640)),(93,(c3_005,1070935769785439235)),(94,(c3_005,1070935773811970820)),(125,(c3_056,1070935902094897680)),(140,(c3_056,1070935970813264400)),(126,(c3_054,1070935902896996880)),(141,(c3_054,1070935971348099600)),(127,(c3_056,1070935893538517520)),(142,(c3_056,1070935962256884240))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_068 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(3,4),(3,5),(5,6),(5,8),(6,7),(6,8)]
  let t : Plan := fin3 0x01356 0x02143 0x05867
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_009,1070935975324300560)),(122,(c3_029,1070935975390360080)),(94,(c3_009,1070935965471101760)),(109,(c3_029,1070935969668555600)),(124,(c3_061,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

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
private def c3_072 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(3,4),(3,8),(5,6),(6,7),(6,9),(8,9)]
  let t : Plan := sw 6 8 0 (fun | 3 => fin3 0x01365 0x02143 0x07698 | 5 => fin3 0x01385 0x02143 0x07698 | 7 => fin3 0x01387 0x02143 0x05698 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(136,(c3_014,1070935949905770000)),(122,(c3_042,1070935910965850640)),(137,(c3_048,1070935975390360080)),(79,(c3_055,1070935705093681680)),(94,(c3_005,1070935773811970820)),(109,(c3_055,1070935842499080720)),(139,(c3_065,1070935975390360080)),(125,(c3_068,1070935910965850640)),(127,(c3_068,1070935910431076880))]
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
private def c3_078 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,9),(1,2),(1,6),(1,7),(2,8),(2,9),(3,4),(3,5),(3,8),(4,5)]
  let t : Plan := sw 3 6 1 (fun | 4 => fin3 0x01382 0x03546 0x07129 | 5 => fin3 0x01382 0x03456 0x07129 | 8 => sw 1 4 0 (fun | 2 => fin3 0x02453 0x04317 0x06829 | 5 => fin3 0x02134 0x03517 0x06829 | 7 => fin3 0x02134 0x03547 0x06829 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_010,1070935636374270480)),(76,(c3_010,1070935705093681680)),(62,(c3_014,1070935636374270240)),(77,(c3_014,1070935705093681440)),(94,(c3_030,1070935773809029440)),(109,(c3_030,1070935842511728960)),(139,(c3_048,1070935975307588160)),(95,(c3_030,1070935773808963920)),(110,(c3_030,1070935842511663440)),(140,(c3_048,1070935975307522640)),(126,(c3_077,1070935910898742800)),(127,(c3_077,1070935910630307600))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_079 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,9),(1,2),(1,6),(1,7),(3,4),(3,5),(3,8),(4,5),(4,8),(4,9)]
  let t : Plan := sw 2 3 1 (fun | 4 => sw 1 5 0 (fun | 4 => fin3 0x02416 0x03849 0x05317 | 6 => fin3 0x02456 0x03849 0x05317 | 7 => fin3 0x02457 0x03849 0x05316 | _ => .finish []) | 5 => sw 1 8 0 (fun | 4 => fin3 0x02543 0x06138 0x07149 | 6 => fin3 0x02543 0x06849 0x07138 | 7 => fin3 0x02543 0x06138 0x07849 | _ => .finish []) | 8 => sw 1 5 0 (fun | 4 => fin3 0x02843 0x05316 0x07149 | 6 => fin3 0x02843 0x05317 0x06549 | 7 => fin3 0x02843 0x05316 0x07549 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_004,1070935636374270480)),(76,(c3_011,1070935705093681680)),(121,(c3_011,1070935910446805520)),(62,(c3_014,1070935636374270240)),(77,(c3_023,1070935705093681440)),(122,(c3_023,1070935910446805280)),(94,(c3_014,1070935773809029440)),(109,(c3_014,1070935842511728960)),(95,(c3_023,1070935773808963920)),(110,(c3_023,1070935842511663440)),(126,(c3_023,1070935910442611040)),(127,(c3_023,1070935910425833840))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_080 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,6),(0,7),(1,2),(1,6),(1,7),(3,4),(3,5),(3,8),(4,5),(4,9),(8,9)]
  let t : Plan := sw 0 3 1 (fun | 2 => fin3 0x03216 0x04317 0x35498 | 5 => sw 0 5 2 (fun | 3 => fin3 0x04316 0x05217 0x35498 | 6 => fin3 0x03894 0x05217 0x13456 | 7 => fin3 0x03894 0x05216 0x13457 | _ => .finish []) | 6 => fin3 0x02134 0x03617 0x35498 | 7 => fin3 0x02134 0x03716 0x35498 | 8 => sw 2 5 0 (fun | 1 => fin3 0x03498 0x04516 0x05317 | 3 => fin3 0x03216 0x04317 0x05498 | 4 => fin3 0x03498 0x04216 0x05317 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_012,1070935705093681680)),(121,(c3_011,1070935910446805505)),(136,(c3_011,1070935974871253505)),(77,(c3_025,1070935705093681440)),(122,(c3_048,1070935910883082800)),(137,(c3_048,1070935975307588160)),(95,(c3_025,1070935773808963920)),(110,(c3_025,1070935842511663440)),(126,(c3_048,1070935910878889520)),(141,(c3_048,1070935975303394880)),(127,(c3_048,1070935910610454320)),(142,(c3_048,1070935975034959680))]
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
private def c3_085 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,6),(0,7),(1,2),(1,3),(1,8),(3,4),(3,5),(4,5),(4,6),(6,7),(6,8)]
  let t : Plan := fin3 0x01354 0x02186 0x03467
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(77,(c3_022,1070935962539988000)),(110,(c3_022,1070935969782653760)),(125,(c3_061,1070935975389377040))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_084 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,7),(0,9),(1,2),(1,3),(1,8),(3,4),(3,5),(4,5),(4,6),(6,7),(8,9)]
  let t : Plan := fin3 0x01354 0x02189 0x03467
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_018,1070935773809033520)),(77,(c3_032,1070935705093681440)),(92,(c3_028,1070935773807981120)),(124,(c3_052,1070935910446805520)),(110,(c3_040,1070935812747973440)),(125,(c3_060,1070935902156829200)),(140,(c3_045,1070935949906825520)),(126,(c3_047,1070935881440117040)),(141,(c3_085,1070935975390360080)),(127,(c3_030,1070935910632472880))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_087 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,8),(1,2),(1,3),(1,6),(3,4),(3,5),(4,5),(4,6),(4,7),(6,8)]
  let t : Plan := fin3 0x01346 0x02168 0x03547
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(62,(c3_009,1070935958496817440)),(77,(c3_036,1070935962791719200)),(125,(c3_024,1070935975324307760))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_086 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,9),(1,2),(1,3),(1,8),(3,4),(3,5),(4,5),(4,6),(4,7),(8,9)]
  let t : Plan := fin3 0x01346 0x02189 0x03547
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(62,(c3_005,1070935636374270240)),(77,(c3_034,1070935705093681440)),(124,(c3_059,1070935910446805520)),(139,(c3_044,1070935949906886960)),(125,(c3_064,1070935910933410320)),(140,(c3_046,1070935949906825520)),(126,(c3_087,1070935910965850640)),(127,(c3_087,1070935910714192400))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_088 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,8),(0,9),(1,2),(1,3),(1,6),(3,4),(3,5),(4,5),(6,7),(6,9),(7,8)]
  let t : Plan := sw 1 4 0 (fun | 2 => fin3 0x02453 0x04316 0x08769 | 5 => fin3 0x02134 0x03516 0x08769 | 6 => fin3 0x02134 0x03546 0x08769 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(62,(c3_040,1070935636374270240)),(77,(c3_040,1070935705093681440)),(107,(c3_077,1070935842514809120)),(108,(c3_083,1070935842514809360)),(94,(c3_052,1070935773025677840)),(109,(c3_087,1070935842514809360)),(124,(c3_030,1070935910899859760)),(139,(c3_028,1070935975324369200)),(95,(c3_052,1070935772757307920)),(110,(c3_087,1070935842513826320)),(125,(c3_030,1070935910899798320)),(140,(c3_028,1070935975324307760))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_089 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,8),(0,9),(1,2),(1,3),(1,7),(3,4),(3,5),(4,5),(6,7),(7,8),(7,9)]
  let t : Plan := sw 4 6 0 (fun | 3 => fin3 0x01354 0x02178 0x03679 | 5 => sw 3 0 2 (fun | 5 => fin3 0x01234 0x03178 0x05679 | 8 => fin3 0x01234 0x03179 0x35678 | 9 => fin3 0x01234 0x03178 0x35679 | _ => .finish []) | 7 => fin3 0x01354 0x02178 0x03479 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(62,(c3_041,1070935636374270240)),(77,(c3_041,1070935705093681440)),(94,(c3_047,1070935744018989360)),(109,(c3_059,1070935841744106000)),(124,(c3_047,1070935881455845680)),(139,(c3_047,1070935949906886960)),(95,(c3_047,1070935744018927920)),(110,(c3_059,1070935841475736080)),(125,(c3_047,1070935881455784240)),(140,(c3_047,1070935949906825520))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_090 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,8),(1,2),(1,3),(1,9),(3,4),(3,5),(4,5),(6,7),(7,8),(7,9)]
  let t : Plan := sw 4 6 0 (fun | 3 => fin3 0x01354 0x02197 0x03678 | 5 => fin3 0x01978 0x02134 0x03567 | 7 => fin3 0x01354 0x02197 0x03478 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(62,(c3_042,1070935636374270240)),(77,(c3_042,1070935705093681440)),(94,(c3_085,1070935773812109840)),(109,(c3_044,1070935812753146160)),(124,(c3_085,1070935910714192400)),(139,(c3_065,1070935962791719440)),(95,(c3_085,1070935773811126800)),(110,(c3_044,1070935812753084720)),(125,(c3_085,1070935910713209360)),(140,(c3_065,1070935958496817680))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_081 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,8),(0,10),(1,2),(1,3),(1,9),(3,4),(3,5),(4,5),(6,7),(7,8),(9,10)]
  let t : Plan := sw 4 7 3 (fun | 5 => fin3 0x01376 0x0219a 0x03578 | 6 => fin3 0x01378 0x0219a 0x03546 | 8 => fin3 0x01376 0x0219a 0x03548 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_074,1070932750138356240)),(62,(c3_031,1070929451621364000)),(77,(c3_031,1070930551132926240)),(107,(c3_076,1070932750138356000)),(108,(c3_082,1070932750138356240)),(94,(c3_084,1070931650643505680)),(109,(c3_086,1070932750138356240)),(124,(c3_084,1070933849129890320)),(139,(c3_063,1070934931999568400)),(154,(c3_043,1070935498935320880)),(95,(c3_084,1070931650642522640)),(110,(c3_086,1070932750137373200)),(125,(c3_084,1070933849128907280)),(140,(c3_063,1070934927704666640)),(155,(c3_043,1070935498935259440)),(141,(c3_088,1070934944598209040)),(142,(c3_089,1070934944598209040)),(157,(c3_090,1070935975390360080)),(143,(c3_088,1070934936041828880))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_092 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,9),(1,2),(1,8),(1,9),(3,4),(3,5),(3,6),(3,7),(3,8),(4,5)]
  let t : Plan := sw 2 4 0 (fun | 1 => fin3 0x01436 0x03819 0x04537 | 3 => fin3 0x01236 0x03819 0x04537 | 5 => sw 0 9 3 (fun | 4 => fin3 0x01836 0x07349 0x12539 | 6 => fin3 0x01834 0x07369 0x12539 | 7 => fin3 0x01834 0x06379 0x12539 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_015,1070935636374270480)),(76,(c3_015,1070935705093681680)),(62,(c3_044,1070935636374270240)),(77,(c3_044,1070935705093681440)),(139,(c3_044,1070935949906882880)),(140,(c3_044,1070935949906817360))]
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
private def c3_093 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,7),(0,9),(1,2),(1,8),(1,9),(3,4),(3,5),(3,8),(4,5),(4,6),(6,7)]
  let t : Plan := sw 0 5 1 (fun | 2 => fin3 0x03467 0x04519 0x12538 | 7 => fin3 0x02154 0x03819 0x34675 | 9 => fin3 0x02154 0x03467 0x18359 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_005,1070935695996498960)),(91,(c3_011,1070935768747426305)),(77,(c3_045,1070935705093681440)),(92,(c3_030,1070935773807981120)),(110,(c3_042,1070935838401385280)),(140,(c3_045,1070935949906817360)),(126,(c3_094,1070935910965850640)),(141,(c3_030,1070935949901641280)),(127,(c3_048,1070935898530858800))]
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
private def c3_096 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,8),(0,9),(1,2),(1,7),(1,9),(3,4),(3,5),(3,7),(4,5),(6,7),(7,8)]
  let t : Plan := sw 1 3 2 (fun | 4 => fin3 0x01453 0x02376 0x08719 | 5 => fin3 0x01543 0x02376 0x08719 | 9 => sw 4 7 5 (fun | 1 => fin3 0x01432 0x03576 0x08739 | 6 => fin3 0x01732 0x03578 0x06439 | 8 => fin3 0x01732 0x03576 0x08439 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_016,1070935635585872400)),(76,(c3_016,1070935704036913680)),(62,(c3_047,1070935636374270240)),(77,(c3_047,1070935705093681440)),(94,(c3_094,1070935773812109840)),(124,(c3_094,1070935910714192400)),(139,(c3_047,1070935949906882880)),(95,(c3_094,1070935773811126800)),(125,(c3_094,1070935910713209360)),(140,(c3_047,1070935949906817360))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_091 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,8),(0,10),(1,2),(1,9),(1,10),(3,4),(3,5),(3,9),(4,5),(6,7),(7,8)]
  let t : Plan := sw 1 3 2 (fun | 4 => sw 9 7 1 (fun | 3 => fin3 0x01453 0x02376 0x0871a | 6 => fin3 0x01453 0x02396 0x0871a | 8 => fin3 0x01453 0x02398 0x0671a | _ => .finish []) | 5 => sw 9 7 1 (fun | 3 => fin3 0x01543 0x02376 0x0871a | 6 => fin3 0x01543 0x02396 0x0871a | 8 => fin3 0x01543 0x02398 0x0671a | _ => .finish []) | 10 => sw 4 7 3 (fun | 5 => fin3 0x01932 0x03576 0x0873a | 6 => fin3 0x01932 0x03546 0x0873a | 8 => fin3 0x01932 0x03548 0x0673a | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_013,1070929451621364240)),(76,(c3_013,1070930551132926480)),(106,(c3_075,1070932750138356240)),(62,(c3_043,1070929451621364000)),(77,(c3_043,1070930551132926240)),(107,(c3_078,1070932750138356000)),(108,(c3_092,1070932750138356240)),(94,(c3_093,1070931650643505680)),(109,(c3_095,1070932750138356240)),(124,(c3_093,1070933849129890320)),(154,(c3_043,1070935498935316800)),(95,(c3_093,1070931650642522640)),(110,(c3_095,1070932750137373200)),(125,(c3_093,1070933849128907280)),(155,(c3_043,1070935498935251280)),(141,(c3_076,1070934803602486800)),(142,(c3_096,1070934944598209040)),(157,(c3_078,1070935498917425520)),(143,(c3_076,1070934666163533840))]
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
private def c3_100 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,7),(0,9),(1,2),(3,4),(3,5),(3,8),(4,5),(4,6),(4,8),(4,9),(6,7)]
  let t : Plan := sw 1 3 2 (fun | 4 => fin3 0x01453 0x02384 0x07649 | 5 => fin3 0x01543 0x02384 0x07649 | 8 => fin3 0x01843 0x02354 0x07649 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_052,1070935705093681680)),(91,(c3_014,1070935773809029440)),(121,(c3_052,1070935910446805520)),(77,(c3_052,1070935705093681440)),(92,(c3_014,1070935773807981120)),(122,(c3_052,1070935910446805280)),(110,(c3_083,1070935829878212660)),(127,(c3_083,1070935898631243060))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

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
private def c3_106 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,7),(0,8),(1,2),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6),(5,8),(6,7)]
  let t : Plan := sw 1 3 2 (fun | 4 => fin3 0x01453 0x02364 0x07658 | 5 => fin3 0x01543 0x02364 0x07658 | 6 => fin3 0x01643 0x02354 0x07658 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_006,1070935962536002320)),(91,(c3_006,1070935967082562320)),(77,(c3_006,1070935962534953760)),(92,(c3_006,1070935967081513760))]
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
private def c3_109 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,7),(0,8),(1,2),(3,4),(3,5),(3,7),(4,5),(4,6),(5,7),(5,8),(6,7)]
  let t : Plan := sw 0 1 3 (fun | 4 => fin3 0x01458 0x02137 0x34675 | 7 => fin3 0x01758 0x02134 0x35467 | 8 => fin3 0x01854 0x02137 0x34675 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_007,1070935962267628560)),(91,(c3_024,1070935967003914560)),(77,(c3_007,1070935962266580000)),(92,(c3_024,1070935966987137600)),(126,(c3_108,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_105 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,7),(0,9),(1,2),(3,4),(3,5),(3,8),(4,5),(4,6),(5,8),(5,9),(6,7)]
  let t : Plan := sw 0 5 1 (fun | 2 => sw 1 7 5 (fun | 0 => fin3 0x01254 0x03859 0x34675 | 2 => fin3 0x03854 0x07259 0x34675 | 6 => fin3 0x03857 0x04359 0x12546 | _ => .finish []) | 7 => fin3 0x02154 0x03859 0x34675 | 8 => fin3 0x02154 0x03467 0x08359 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_005,1070935695996498960)),(91,(c3_023,1070935773809029440)),(121,(c3_060,1070935902156829200)),(77,(c3_005,1070935695995450400)),(92,(c3_023,1070935773807981120)),(122,(c3_060,1070935902156828960)),(110,(c3_083,1070935829861435445)),(126,(c3_106,1070935910965850640)),(141,(c3_107,1070935975390360080)),(127,(c3_109,1070935910965850640))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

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
private def c3_112 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,7),(0,9),(1,2),(3,4),(3,5),(3,6),(4,5),(4,6),(6,7),(6,8),(8,9)]
  let t : Plan := sw 1 3 2 (fun | 4 => fin3 0x01453 0x02364 0x07689 | 5 => fin3 0x01543 0x02364 0x07689 | 6 => fin3 0x01643 0x02354 0x07689 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_053,1070935705093681680)),(91,(c3_018,1070935773809033520)),(121,(c3_094,1070935910965850640)),(77,(c3_053,1070935705093681440)),(92,(c3_018,1070935773807985200)),(122,(c3_094,1070935910965850400)),(110,(c3_102,1070935842514809360)),(125,(c3_106,1070935910965850640)),(140,(c3_103,1070935971362722320))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_113 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,7),(0,9),(1,2),(3,4),(3,5),(3,8),(4,5),(4,6),(6,7),(6,8),(6,9)]
  let t : Plan := sw 0 1 3 (fun | 4 => sw 3 6 1 (fun | 5 => fin3 0x01467 0x02169 0x34568 | 7 => fin3 0x01437 0x02169 0x35468 | 9 => fin3 0x01439 0x02167 0x35468 | _ => .finish []) | 7 => fin3 0x01769 0x02134 0x35468 | 9 => fin3 0x01967 0x02134 0x35468 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_054,1070935705093681680)),(91,(c3_011,1070935768747426305)),(121,(c3_047,1070935881440117040)),(77,(c3_054,1070935705093681440)),(92,(c3_011,1070935768747426050)),(122,(c3_047,1070935877145150000)),(110,(c3_103,1070935842514809360)),(140,(c3_103,1070935971363828240))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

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
private def c3_116 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,7),(0,9),(1,2),(3,4),(3,5),(3,7),(4,5),(4,6),(6,7),(7,8),(8,9)]
  let t : Plan := sw 0 1 3 (fun | 4 => sw 3 8 1 (fun | 4 => fin3 0x01467 0x02189 0x35487 | 5 => fin3 0x01437 0x02189 0x45876 | 9 => fin3 0x01439 0x02187 0x35467 | _ => .finish []) | 7 => fin3 0x01789 0x02134 0x35467 | 9 => fin3 0x01987 0x02134 0x35467 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_056,1070935705093681680)),(91,(c3_028,1070935773730386240)),(121,(c3_048,1070935898530858800)),(77,(c3_056,1070935705093681440)),(92,(c3_028,1070935773713609280)),(122,(c3_048,1070935898546587440)),(124,(c3_083,1070935898631243060)),(125,(c3_109,1070935910965850640)),(140,(c3_111,1070935975390360080)),(141,(c3_115,1070935975390360080))]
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
private def c3_119 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,9),(1,2),(3,4),(3,5),(3,8),(4,5),(4,6),(4,7),(4,8),(4,9)]
  let t : Plan := sw 1 3 2 (fun | 4 => sw 0 2 1 (fun | 6 => fin3 0x02147 0x03549 0x23846 | 7 => fin3 0x02146 0x03549 0x23847 | 9 => fin3 0x02146 0x03547 0x23849 | _ => .finish []) | 5 => fin3 0x01546 0x02347 0x03849 | 8 => fin3 0x01846 0x02347 0x03549 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_004,1070935636374270480)),(76,(c3_059,1070935705093681680)),(121,(c3_059,1070935910446805520)),(62,(c3_004,1070935636374270240)),(77,(c3_059,1070935705093681440)),(122,(c3_059,1070935910446805280))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_120 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,9),(1,2),(3,4),(3,5),(3,8),(4,5),(4,6),(4,7),(5,8),(5,9)]
  let t : Plan := sw 1 3 2 (fun | 4 => sw 8 4 3 (fun | 1 => fin3 0x01853 0x02346 0x07459 | 6 => fin3 0x01432 0x03547 0x06859 | 7 => fin3 0x01432 0x03546 0x07859 | _ => .finish []) | 5 => fin3 0x01546 0x02347 0x03859 | 8 => fin3 0x01853 0x02346 0x07459 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_011,1070935636374270480)),(76,(c3_016,1070935705093681680)),(121,(c3_064,1070935910933410320)),(62,(c3_011,1070935636374270240)),(77,(c3_016,1070935705093681440)),(122,(c3_064,1070935910933410080)),(126,(c3_106,1070935902895092240)),(127,(c3_106,1070935898600190480))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_121 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(0,6),(0,7),(1,2),(3,4),(3,5),(3,8),(4,5),(4,6),(4,7),(5,9),(8,9)]
  let t : Plan := sw 0 1 3 (fun | 5 => sw 3 4 1 (fun | 6 => fin3 0x01536 0x02147 0x34598 | 7 => fin3 0x01537 0x02146 0x34598 | 8 => fin3 0x01546 0x02147 0x34895 | _ => .finish []) | 6 => fin3 0x01647 0x02135 0x34598 | 7 => fin3 0x01746 0x02135 0x34598 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_012,1070935636374270480)),(121,(c3_046,1070935881455784240)),(136,(c3_046,1070935949906817360)),(62,(c3_012,1070935636374270240)),(122,(c3_046,1070935877160817200)),(137,(c3_046,1070935945611850320)),(126,(c3_109,1070935902156829200)),(141,(c3_109,1070935970859405840)),(127,(c3_109,1070935898130297360)),(142,(c3_109,1070935966832874000))]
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
private def c3_118 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,10),(1,2),(3,4),(3,5),(3,8),(4,5),(4,6),(4,7),(8,9),(9,10)]
  let t : Plan := sw 1 3 2 (fun | 4 => sw 0 2 1 (fun | 6 => fin3 0x02147 0x0389a 0x23546 | 7 => fin3 0x02146 0x0389a 0x23547 | 10 => fin3 0x02146 0x03547 0x2389a | _ => .finish []) | 5 => fin3 0x01546 0x02347 0x0389a | 8 => fin3 0x0189a 0x02346 0x03547 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_003,1070929451621364240)),(76,(c3_058,1070930551132926480)),(121,(c3_086,1070933849381548560)),(136,(c3_095,1070934944598209040)),(62,(c3_003,1070929451621364000)),(77,(c3_058,1070930551132926240)),(122,(c3_086,1070933849381548320)),(137,(c3_095,1070934944598208800)),(139,(c3_119,1070934944598209040)),(154,(c3_082,1070935975387006260)),(140,(c3_120,1070934944598209040)),(155,(c3_121,1070935975390360080)),(126,(c3_105,1070933626897969680)),(141,(c3_122,1070934944598209040)),(127,(c3_105,1070933558178558480)),(142,(c3_122,1070934944346550800))]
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
private def c3_123 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,8),(0,10),(1,2),(3,4),(3,5),(3,9),(4,5),(4,9),(4,10),(6,7),(7,8)]
  let t : Plan := sw 1 3 2 (fun | 4 => sw 5 7 3 (fun | 4 => fin3 0x01476 0x02378 0x0394a | 6 => fin3 0x01456 0x02378 0x0394a | 8 => fin3 0x01458 0x02376 0x0394a | _ => .finish []) | 5 => sw 9 7 4 (fun | 3 => fin3 0x01543 0x02376 0x0874a | 6 => fin3 0x01543 0x02396 0x0874a | 8 => fin3 0x01543 0x02398 0x0674a | _ => .finish []) | 9 => sw 5 7 4 (fun | 3 => fin3 0x01943 0x02376 0x0874a | 6 => fin3 0x01943 0x02356 0x0874a | 8 => fin3 0x01943 0x02358 0x0674a | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_013,1070929451621364240)),(76,(c3_063,1070930551132926480)),(106,(c3_079,1070932750138356240)),(136,(c3_063,1070934931999568400)),(62,(c3_013,1070929451621364000)),(77,(c3_063,1070930551132926240)),(107,(c3_079,1070932750138356000)),(137,(c3_063,1070934931999568160)),(108,(c3_092,1070932685710492995)),(94,(c3_100,1070931650643505680)),(109,(c3_119,1070932750138356240)),(124,(c3_100,1070933849129890320)),(95,(c3_105,1070931650642522640)),(110,(c3_120,1070932750137373200)),(125,(c3_105,1070933849128907280)),(141,(c3_105,1070934931997602320)),(142,(c3_120,1070934931980890640)),(157,(c3_124,1070935975390360080)),(143,(c3_105,1070934931460862480))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_125 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(0,6),(0,8),(1,2),(3,4),(3,5),(3,9),(4,5),(4,10),(6,7),(7,8),(9,10)]
  let t : Plan := sw 1 3 2 (fun | 4 => sw 5 7 3 (fun | 4 => fin3 0x01476 0x02378 0x039a4 | 6 => fin3 0x01456 0x02378 0x039a4 | 8 => fin3 0x01458 0x02376 0x039a4 | _ => .finish []) | 5 => sw 7 9 6 (fun | 3 => fin3 0x01543 0x02378 0x04a96 | 8 => fin3 0x01543 0x02396 0x04a98 | 10 => fin3 0x01543 0x02396 0x04a78 | _ => .finish []) | 9 => sw 5 7 3 (fun | 4 => fin3 0x019a4 0x02376 0x03478 | 6 => fin3 0x019a4 0x02378 0x03456 | 8 => fin3 0x019a4 0x02376 0x03458 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_066,1070930551132926480)),(106,(c3_080,1070932750138356240)),(136,(c3_043,1070934403718660400)),(151,(c3_043,1070935498935316800)),(77,(c3_066,1070930551132926240)),(107,(c3_080,1070932750138356000)),(137,(c3_043,1070934334999183920)),(152,(c3_043,1070935430215840320)),(108,(c3_082,1070932685710492995)),(109,(c3_082,1070932750135002420)),(95,(c3_110,1070931650642522640)),(110,(c3_121,1070932750137373200)),(125,(c3_110,1070933849128907280)),(141,(c3_116,1070934802662961680)),(156,(c3_116,1070935902157750800)),(142,(c3_113,1070934815497470480)),(157,(c3_113,1070935910714192400)),(143,(c3_116,1070934665760879120)),(158,(c3_116,1070935765255668240))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_127 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,8),(1,2),(3,4),(3,5),(3,6),(4,5),(6,7),(6,9),(7,8),(7,9)]
  let t : Plan := sw 1 3 2 (fun | 4 => fin3 0x01453 0x02367 0x06978 | 5 => fin3 0x01543 0x02367 0x06978 | 6 => sw 4 9 3 (fun | 5 => fin3 0x01678 0x02396 0x03597 | 6 => fin3 0x01678 0x02397 0x03546 | 7 => fin3 0x01678 0x02396 0x03547 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_068,1070935636374270480)),(76,(c3_068,1070935705093681680)),(136,(c3_077,1070935974064961040)),(62,(c3_068,1070935636374270240)),(77,(c3_068,1070935705093681440)),(137,(c3_077,1070935973796525600)),(109,(c3_083,1070935842511455540)),(124,(c3_115,1070935910714192400)),(139,(c3_107,1070935962789753360)),(110,(c3_083,1070935842511455285)),(125,(c3_115,1070935910713209360)),(140,(c3_107,1070935958495834640))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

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
private def c3_131 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(0,7),(0,8),(1,2),(3,4),(3,5),(3,9),(4,5),(6,7),(7,8),(7,10),(9,10)]
  let t : Plan := sw 1 3 2 (fun | 4 => sw 7 9 0 (fun | 3 => fin3 0x01453 0x02376 0x087a9 | 6 => fin3 0x01453 0x02396 0x087a9 | 8 => fin3 0x01453 0x02398 0x067a9 | _ => .finish []) | 5 => sw 7 9 0 (fun | 3 => fin3 0x01543 0x02376 0x087a9 | 6 => fin3 0x01543 0x02396 0x087a9 | 8 => fin3 0x01543 0x02398 0x067a9 | _ => .finish []) | 9 => sw 4 6 0 (fun | 3 => fin3 0x019a7 0x02354 0x03678 | 5 => sw 3 6 0 (fun | 2 => fin3 0x019a7 0x02678 0x04356 | 4 => fin3 0x019a7 0x02356 0x04678 | 7 => fin3 0x019a7 0x02356 0x04378 | _ => .finish []) | 7 => fin3 0x019a7 0x02354 0x03478 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_072,1070929451621364240)),(76,(c3_072,1070930551132926480)),(136,(c3_090,1070934944598209040)),(151,(c3_078,1070935498917425520)),(62,(c3_072,1070929451621364000)),(77,(c3_072,1070930551132926240)),(137,(c3_090,1070934944598208800)),(152,(c3_078,1070935430197949040)),(94,(c3_114,1070931650643505680)),(109,(c3_082,1070932750135002420)),(124,(c3_114,1070933849129890320)),(154,(c3_124,1070935975390360080)),(95,(c3_114,1070931650642522640)),(110,(c3_082,1070932750135002165)),(125,(c3_114,1070933849128907280)),(155,(c3_124,1070935975389377040)),(141,(c3_127,1070934944598209040)),(143,(c3_127,1070934936041828880))]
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
private def c3_135 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,8),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(2,5),(2,6),(3,4),(3,7)]
  let t : Plan := sw 1 2 3 (fun | 4 => fin3 0x01243 0x02518 0x16237 | 7 => fin3 0x01273 0x02518 0x14326 | 8 => fin3 0x01528 0x02143 0x16237 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := []
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_134 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,3),(1,4),(1,5),(1,7),(1,8),(1,9),(3,4),(3,8),(5,6),(6,7)]
  let t : Plan := sw 0 1 4 (fun | 5 => fin3 0x01765 0x02134 0x03819 | 7 => fin3 0x01567 0x02134 0x03819 | 8 => sw 4 6 0 (fun | 3 => fin3 0x01563 0x02138 0x06719 | 5 => fin3 0x01543 0x02138 0x06719 | 7 => fin3 0x01743 0x02138 0x06519 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_004,1070935773812109840)),(92,(c3_135,1070935773812109840)),(93,(c3_004,1070935769785435155)),(94,(c3_135,1070935769279184915)),(126,(c3_135,1070935889538277395)),(141,(c3_135,1070935949653140240))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_137 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,8),(1,2),(1,3),(1,4),(1,5),(1,6),(2,5),(2,6),(3,4),(3,5),(5,7),(7,8)]
  let t : Plan := fin3 0x01578 0x02143 0x13526
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(109,(c3_026,1070935971358585425)),(124,(c3_026,1070935975390360065)),(111,(c3_026,1070935971325158225)),(126,(c3_026,1070935975356932865))]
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
private def c3_136 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,3),(1,4),(1,5),(1,6),(2,5),(2,6),(3,4),(3,7),(7,8),(8,9)]
  let t : Plan := sw 1 3 2 (fun | 5 => fin3 0x01352 0x03789 0x14326 | 6 => fin3 0x01362 0x03789 0x14325 | 7 => fin3 0x01789 0x02513 0x14326 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_135,1070935910965850640)),(107,(c3_005,1070935838488277010)),(122,(c3_044,1070935889491337985)),(124,(c3_048,1070935910630506545)),(139,(c3_025,1070935975390360065)),(110,(c3_137,1070935842514809360)),(125,(c3_138,1070935910965850640)),(140,(c3_055,1070935971327923745)),(111,(c3_137,1070935842499080720)),(126,(c3_138,1070935910950122000)),(141,(c3_055,1070935971327927585))]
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
private def c3_139 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,3),(1,4),(1,5),(1,7),(3,4),(3,5),(5,6),(5,8),(6,7),(8,9)]
  let t : Plan := fin3 0x01589 0x02143 0x13567
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_005,1070935773808964880)),(92,(c3_137,1070935773812109840)),(122,(c3_028,1070935902074249985)),(94,(c3_055,1070935773722924865)),(124,(c3_045,1070935881455845425)),(139,(c3_056,1070935970813325825)),(141,(c3_087,1070935949523178545)),(127,(c3_030,1070935881399300945)),(142,(c3_140,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_141 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,3),(1,4),(1,5),(1,7),(3,4),(3,8),(5,6),(5,8),(5,9),(6,7)]
  let t : Plan := sw 0 1 4 (fun | 5 => fin3 0x01765 0x02134 0x03859 | 7 => fin3 0x01567 0x02134 0x03859 | 9 => fin3 0x01583 0x02134 0x17659 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_010,1070935773808964880)),(92,(c3_138,1070935773812109840)),(122,(c3_056,1070935902094631985)),(93,(c3_010,1070935744014995505)),(94,(c3_138,1070935769785435155)),(139,(c3_056,1070935970813264385)),(127,(c3_030,1070935881399292785)),(142,(c3_030,1070935958409859185))]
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
private def c3_143 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,3),(1,4),(1,5),(1,7),(3,4),(3,8),(5,6),(6,7),(6,8),(6,9)]
  let t : Plan := fin3 0x01569 0x02143 0x13867
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(92,(c3_044,1070935752337597185)),(122,(c3_054,1070935902896915505)),(94,(c3_044,1070935744016039985)),(139,(c3_054,1070935971348099585))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_133 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,10),(1,2),(1,3),(1,4),(1,5),(1,7),(3,4),(3,8),(5,6),(6,7),(8,9),(9,10)]
  let t : Plan := sw 6 9 5 (fun | 7 => fin3 0x0159a 0x02143 0x13897 | 8 => fin3 0x0159a 0x02143 0x13867 | 10 => fin3 0x0176a 0x02143 0x13895 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_003,1070931650643505680)),(136,(c3_134,1070934944598209040)),(92,(c3_136,1070931650643505680)),(122,(c3_066,1070933784956896305)),(137,(c3_043,1070934532281737985)),(93,(c3_003,1070931513741280275)),(94,(c3_136,1070931513741280275)),(139,(c3_043,1070934403432595505)),(154,(c3_066,1070935975390360065)),(125,(c3_139,1070933849381548560)),(140,(c3_141,1070934944598209040)),(155,(c3_139,1070935910965707795)),(126,(c3_142,1070933849381548560)),(141,(c3_143,1070934944598209040)),(156,(c3_142,1070935910965707795)),(127,(c3_139,1070933848846774800)),(142,(c3_141,1070934944063435280)),(157,(c3_139,1070935910430934035))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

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
private def c3_146 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,8),(1,2),(1,3),(1,4),(1,7),(1,8),(2,4),(2,6),(3,4),(3,7),(4,5),(5,6)]
  let t : Plan := fin3 0x01342 0x03718 0x12654
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(75,(c3_009,1070935962267628560)),(93,(c3_009,1070935967080464945)),(110,(c3_026,1070935970857435185)),(125,(c3_147,1070935975390360080)),(111,(c3_147,1070935971348022290)),(126,(c3_026,1070935974869345025))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_149 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(1,2),(1,3),(1,4),(1,6),(1,8),(2,5),(2,7),(3,4),(3,8),(5,6),(6,7)]
  let t : Plan := sw 1 5 0 (fun | 3 => fin3 0x02143 0x05276 0x16538 | 4 => fin3 0x02183 0x05276 0x13456 | 8 => fin3 0x02143 0x05276 0x13856 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(78,(c3_007,1070935962538082865)),(108,(c3_007,1070935970591146545)),(79,(c3_147,1070935962791719440)),(109,(c3_147,1070935971348099600)),(125,(c3_147,1070935974602945040)),(127,(c3_147,1070935974569521680))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_145 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,3),(1,4),(1,8),(1,9),(2,5),(2,7),(3,4),(3,8),(5,6),(6,7)]
  let t : Plan := sw 4 6 1 (fun | 3 => fin3 0x01652 0x03819 0x12763 | 5 => fin3 0x01672 0x03819 0x12543 | 7 => fin3 0x01652 0x03819 0x12743 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_014,1070935773812109840)),(91,(c3_135,1070935773812109840)),(78,(c3_005,1070935691955339795)),(93,(c3_016,1070935769785435155)),(108,(c3_005,1070935828857422355)),(79,(c3_146,1070935705093681680)),(94,(c3_140,1070935763577223440)),(109,(c3_146,1070935842499080720)),(125,(c3_146,1070935910178435600)),(140,(c3_025,1070935966832993025)),(126,(c3_140,1070935901018011920)),(141,(c3_149,1070935975390360080)),(127,(c3_146,1070935910145012240)),(142,(c3_025,1070935966296253185))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_144 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,10),(1,2),(1,3),(1,4),(1,9),(1,10),(3,4),(3,9),(5,6),(5,8),(6,7),(7,8)]
  let t : Plan := sw 2 5 0 (fun | 1 => sw 4 7 1 (fun | 3 => fin3 0x01765 0x0391a 0x13785 | 6 => fin3 0x01785 0x0391a 0x13465 | 8 => fin3 0x01765 0x0391a 0x13485 | _ => .finish []) | 6 => sw 8 4 1 (fun | 3 => fin3 0x01385 0x0391a 0x12678 | 5 => fin3 0x01345 0x0391a 0x12678 | 7 => sw 3 7 1 (fun | 0 => fin3 0x01267 0x0581a 0x17439 | 6 => fin3 0x01263 0x0581a 0x17439 | 9 => fin3 0x01743 0x0581a 0x12679 | _ => .finish []) | _ => .finish []) | 8 => sw 6 4 1 (fun | 3 => fin3 0x01365 0x0391a 0x12876 | 5 => fin3 0x01345 0x0391a 0x12876 | 7 => sw 3 7 1 (fun | 0 => fin3 0x01287 0x0561a 0x17439 | 8 => fin3 0x01283 0x0561a 0x17439 | 9 => fin3 0x01743 0x0561a 0x12879 | _ => .finish []) | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(75,(c3_013,1070930551132926480)),(90,(c3_013,1070931650391847440)),(105,(c3_013,1070932750122627600)),(120,(c3_013,1070933849381548560)),(76,(c3_134,1070930551132926480)),(91,(c3_134,1070931650391847440)),(106,(c3_134,1070932750122627600)),(121,(c3_134,1070933849381548560)),(77,(c3_145,1070930551132926480)),(92,(c3_145,1070931650391847440)),(107,(c3_145,1070932750122627600)),(122,(c3_145,1070933849381548560)),(78,(c3_013,1070930486708274195)),(93,(c3_013,1070931585967195155)),(108,(c3_013,1070932685697975315)),(123,(c3_013,1070933784956896275)),(79,(c3_145,1070930486708274195)),(94,(c3_145,1070931585967195155)),(109,(c3_145,1070932685697975315)),(124,(c3_145,1070933784956896275)),(140,(c3_145,1070934541157401875)),(155,(c3_145,1070935498935252240)),(141,(c3_145,1070934540904695315)),(156,(c3_145,1070935498682545680)),(142,(c3_145,1070934541123847955)),(157,(c3_145,1070935498901698320)),(143,(c3_145,1070934540871141395)),(158,(c3_145,1070935498648991760))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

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
private def c3_154 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,8),(1,2),(1,3),(1,4),(2,4),(2,6),(3,4),(3,7),(4,5),(5,6),(5,7),(5,8)]
  let t : Plan := fin3 0x01243 0x02658 0x13754
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(107,(c3_022,1070935970860434450)),(93,(c3_022,1070935966833837075))]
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
private def c3_151 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,3),(1,4),(2,4),(2,6),(3,4),(3,7),(4,5),(5,6),(7,8),(8,9)]
  let t : Plan := fin3 0x01342 0x03789 0x12654
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(75,(c3_020,1070935705093681680)),(121,(c3_146,1070935910965850640)),(107,(c3_032,1070935838488277010)),(122,(c3_060,1070935897559734530)),(93,(c3_020,1070935765255586835)),(124,(c3_060,1070935893564462900)),(139,(c3_032,1070935962272600580)),(110,(c3_152,1070935842514809360)),(125,(c3_154,1070935910965850640)),(140,(c3_155,1070935975390360080)),(111,(c3_155,1070935838472471570)),(126,(c3_154,1070935901890297875)),(141,(c3_152,1070935971347956755))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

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
private def c3_161 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,8),(1,2),(1,3),(1,4),(2,5),(2,6),(3,4),(3,7),(4,5),(4,6),(5,7),(5,8)]
  let t : Plan := fin3 0x01258 0x02643 0x13754
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(111,(c3_159,1070935971348099600)),(126,(c3_159,1070935975374488595))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_157 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,3),(1,4),(2,5),(2,6),(3,4),(3,7),(4,5),(4,6),(7,8),(8,9)]
  let t : Plan := fin3 0x01452 0x03789 0x12643
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_140,1070935896721144080)),(107,(c3_034,1070935838488277010)),(122,(c3_064,1070935902073854210)),(124,(c3_064,1070935910630037300)),(139,(c3_034,1070935975390221060)),(110,(c3_158,1070935842514809360)),(125,(c3_161,1070935910965850640)),(140,(c3_158,1070935971363685395)),(111,(c3_158,1070935842499080720)),(126,(c3_161,1070935910950122000)),(141,(c3_158,1070935971347956755))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_163 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,8),(1,2),(1,3),(1,4),(2,5),(2,7),(3,4),(3,5),(4,5),(4,8),(5,6),(6,7)]
  let t : Plan := sw 0 2 3 (fun | 5 => fin3 0x01345 0x02148 0x23567 | 7 => fin3 0x01348 0x02567 0x12354 | 8 => fin3 0x01452 0x12843 0x23567 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_024,1070935967085638160)),(91,(c3_026,1070935967080395345)),(108,(c3_026,1070935971362510115)),(109,(c3_024,1070935971361461540)),(126,(c3_160,1070935975324368945)),(127,(c3_160,1070935975138701840))]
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
private def c3_165 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,8),(1,2),(1,3),(1,4),(2,5),(2,7),(3,4),(3,6),(4,6),(4,8),(5,6),(6,7)]
  let t : Plan := fin3 0x01348 0x02563 0x12764
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(125,(c3_159,1070935975389238530)),(127,(c3_159,1070935974852368130))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_166 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(1,2),(1,3),(1,4),(2,5),(2,7),(3,4),(3,8),(4,6),(4,8),(5,6),(6,7)]
  let t : Plan := sw 0 3 2 (fun | 4 => fin3 0x01384 0x03256 0x12764 | 6 => fin3 0x01483 0x12563 0x23467 | 8 => fin3 0x01256 0x03148 0x23467 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(122,(c3_033,1070935975374630930)),(78,(c3_026,1070935962539918355)),(108,(c3_026,1070935970592982035)),(125,(c3_160,1070935975324368945)),(127,(c3_160,1070935974787629105))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_162 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,3),(1,4),(2,5),(2,7),(3,4),(3,8),(4,8),(4,9),(5,6),(6,7)]
  let t : Plan := sw 6 8 3 (fun | 4 => fin3 0x01349 0x02563 0x12764 | 5 => fin3 0x01349 0x02763 0x12584 | 7 => fin3 0x01349 0x02563 0x12784 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_023,1070935773812109840)),(91,(c3_048,1070935773460054065)),(122,(c3_039,1070935910965850130)),(78,(c3_045,1070935701051278355)),(93,(c3_046,1070935769785435155)),(108,(c3_045,1070935838488134675)),(79,(c3_060,1070935691969435700)),(94,(c3_064,1070935773459519540)),(109,(c3_060,1070935828871518260)),(125,(c3_163,1070935910965850640)),(140,(c3_164,1070935975390360080)),(126,(c3_165,1070935910965850640)),(141,(c3_166,1070935975390360080)),(127,(c3_163,1070935910431076880)),(142,(c3_164,1070935974855586320))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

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
private def c3_167 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,5),(2,7),(3,4),(3,8),(4,9),(5,6),(6,7),(8,9)]
  let t : Plan := sw 0 2 3 (fun | 4 => sw 6 8 3 (fun | 5 => fin3 0x01432 0x12763 0x24985 | 7 => fin3 0x01432 0x12563 0x24987 | 9 => fin3 0x01432 0x12563 0x24967 | _ => .finish []) | 5 => fin3 0x01234 0x02765 0x13894 | 7 => fin3 0x01234 0x02567 0x13894 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_025,1070935773812109840)),(91,(c3_025,1070935773812109825)),(122,(c3_037,1070935910965850370)),(137,(c3_037,1070935975390298370)),(78,(c3_032,1070935691960259075)),(93,(c3_034,1070935769785439235)),(108,(c3_032,1070935828862341635)),(79,(c3_032,1070935691975922180)),(94,(c3_034,1070935773811970820)),(109,(c3_032,1070935828878004740)),(125,(c3_168,1070935910965850640)),(140,(c3_168,1070935975390298640)),(126,(c3_170,1070935910965850640)),(141,(c3_170,1070935975390298640)),(127,(c3_168,1070935910431076880)),(142,(c3_168,1070935974855524880))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_172 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(1,2),(1,3),(1,4),(2,5),(2,7),(3,4),(3,5),(5,6),(5,8),(6,7),(6,8)]
  let t : Plan := fin3 0x01356 0x02143 0x25867
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_147,1070935974602945040)),(108,(c3_029,1070935970201231955)),(94,(c3_036,1070935967085499140)),(109,(c3_156,1070935971363766290)),(124,(c3_160,1070935975324368945))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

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
private def c3_175 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,7),(1,2),(1,3),(1,4),(2,5),(2,7),(3,4),(3,8),(5,6),(5,7),(5,8),(6,7)]
  let t : Plan := sw 0 7 1 (fun | 3 => fin3 0x02567 0x12734 0x13857 | 5 => fin3 0x02765 0x03417 0x12583 | 6 => fin3 0x02143 0x06527 0x13857 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_022,1070935966026780705)),(93,(c3_061,1070935967054038035)),(79,(c3_061,1070935962250385460)),(94,(c3_159,1070935967054038035)),(109,(c3_022,1070935970860315140))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_174 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,3),(1,4),(2,5),(2,7),(3,4),(3,8),(5,6),(5,8),(5,9),(6,7)]
  let t : Plan := sw 1 7 0 (fun | 3 => fin3 0x02143 0x07259 0x37658 | 4 => fin3 0x02567 0x03859 0x12743 | 6 => fin3 0x02143 0x07259 0x13856 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_030,1070935773812109840)),(91,(c3_138,1070935773812109840)),(93,(c3_062,1070935769785435155)),(108,(c3_054,1070935838488134675)),(79,(c3_060,1070935691969435700)),(94,(c3_161,1070935773812109840)),(109,(c3_154,1070935837733175315)),(139,(c3_168,1070935975390298640)),(127,(c3_173,1070935910431076880)),(142,(c3_175,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_177 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(1,2),(1,3),(1,4),(2,5),(2,7),(3,4),(3,6),(5,6),(5,8),(6,7),(6,8)]
  let t : Plan := fin3 0x01365 0x02143 0x25867
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_026,1070935975357731585)),(79,(c3_022,1070935962791518980)),(109,(c3_153,1070935971363685395)),(124,(c3_159,1070935975389238530))]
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
private def c3_178 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,3),(1,4),(2,5),(2,7),(3,4),(3,6),(5,6),(6,7),(6,8),(8,9)]
  let t : Plan := sw 0 2 3 (fun | 5 => fin3 0x01432 0x05689 0x12763 | 7 => fin3 0x01432 0x07689 0x12563 | 9 => fin3 0x01432 0x12563 0x27689 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_140,1070935901018011920)),(122,(c3_065,1070935889490942210)),(79,(c3_152,1070935705093681680)),(109,(c3_152,1070935842499080720)),(124,(c3_165,1070935910965850640)),(139,(c3_170,1070935975390360080)),(140,(c3_177,1070935975390360080)),(142,(c3_177,1070935974855586320))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_179 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,3),(1,4),(2,5),(2,7),(3,4),(3,8),(5,6),(6,7),(6,8),(6,9)]
  let t : Plan := sw 1 2 3 (fun | 4 => fin3 0x01243 0x02569 0x23867 | 5 => fin3 0x01432 0x03869 0x12765 | 7 => fin3 0x01432 0x03869 0x12567 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_135,1070935773812109840)),(122,(c3_042,1070935910965850130)),(78,(c3_057,1070935701051278355)),(108,(c3_057,1070935838488134675)),(79,(c3_154,1070935705093681680)),(94,(c3_064,1070935773459519540)),(109,(c3_154,1070935842499080720)),(139,(c3_170,1070935975390298640))]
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
private def c3_150 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,10),(1,2),(1,3),(1,4),(2,5),(2,7),(3,4),(3,8),(5,6),(6,7),(8,9),(9,10)]
  let t : Plan := sw 4 6 1 (fun | 3 => fin3 0x01652 0x0389a 0x12763 | 5 => fin3 0x01672 0x0389a 0x12543 | 7 => fin3 0x01652 0x0389a 0x12743 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_017,1070931650643505680)),(91,(c3_136,1070931650643505680)),(136,(c3_145,1070934944598209040)),(122,(c3_031,1070933784957038610)),(137,(c3_063,1070934789979314690)),(78,(c3_051,1070930414214972435)),(93,(c3_058,1070931513741280275)),(108,(c3_051,1070932613236130835)),(79,(c3_151,1070930551132926480)),(94,(c3_157,1070931650643505680)),(109,(c3_151,1070932750122627600)),(139,(c3_162,1070934944598209040)),(154,(c3_167,1070935975390360080)),(125,(c3_171,1070933849381548560)),(140,(c3_174,1070934944598209040)),(155,(c3_176,1070935975390360080)),(126,(c3_178,1070933849381548560)),(141,(c3_179,1070934944598209040)),(156,(c3_180,1070935975390360080)),(127,(c3_171,1070933848846774800)),(142,(c3_174,1070934944063435280)),(157,(c3_176,1070935974855586320))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_183 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(4,5),(5,6),(5,8),(6,7),(7,8)]
  let t : Plan := sw 0 5 6 (fun | 1 => fin3 0x02143 0x05876 0x13245 | 2 => fin3 0x01243 0x05876 0x13254 | 3 => fin3 0x01342 0x05876 0x12354 | 4 => fin3 0x01234 0x02413 0x05876 | 8 => sw 1 6 2 (fun | 3 => fin3 0x01423 0x02678 0x05436 | 4 => fin3 0x01345 0x02678 0x03246 | 7 => fin3 0x01426 0x02345 0x03178 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(105,(c3_038,1070935971348099600)),(91,(c3_021,1070935966833917985)),(106,(c3_033,1070935971363827745)),(121,(c3_021,1070935975390298145)),(92,(c3_021,1070935966833917970)),(107,(c3_033,1070935971363827730)),(122,(c3_021,1070935975390298130)),(93,(c3_021,1070935966833852435)),(108,(c3_033,1070935971363823635)),(123,(c3_021,1070935975390232595)),(109,(c3_038,1070935971347837460))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_182 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4),(4,9),(5,6),(5,8),(6,7),(7,8)]
  let t : Plan := sw 1 5 0 (fun | 2 => sw 7 1 3 (fun | 4 => fin3 0x02349 0x03765 0x24785 | 6 => fin3 0x02349 0x03785 0x14256 | 8 => fin3 0x02349 0x03765 0x14258 | _ => .finish []) | 3 => sw 7 1 2 (fun | 4 => fin3 0x02765 0x03249 0x34785 | 6 => fin3 0x02785 0x03249 0x14356 | 8 => fin3 0x02765 0x03249 0x14358 | _ => .finish []) | 4 => sw 1 7 2 (fun | 3 => fin3 0x02349 0x03765 0x24587 | 6 => fin3 0x02349 0x03165 0x24587 | 8 => fin3 0x02349 0x03185 0x24567 | _ => .finish []) | 6 => sw 1 7 2 (fun | 3 => fin3 0x02349 0x03785 0x14276 | 4 => fin3 0x02785 0x03249 0x13476 | 8 => fin3 0x02349 0x03185 0x14276 | _ => .finish []) | 8 => sw 1 7 2 (fun | 3 => fin3 0x02349 0x03765 0x14278 | 4 => fin3 0x02765 0x03249 0x13478 | 6 => fin3 0x02349 0x03165 0x14278 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(75,(c3_037,1070935705093681680)),(90,(c3_037,1070935773560451600)),(105,(c3_037,1070935842499080720)),(120,(c3_037,1070935910965850640)),(76,(c3_039,1070935705093681185)),(91,(c3_039,1070935773560451105)),(106,(c3_039,1070935842499080225)),(121,(c3_039,1070935910965850145)),(77,(c3_039,1070935705093681170)),(92,(c3_039,1070935773560451090)),(107,(c3_039,1070935842499080210)),(122,(c3_039,1070935910965850130)),(78,(c3_039,1070935705093677075)),(93,(c3_039,1070935773560446995)),(108,(c3_039,1070935842499076115)),(123,(c3_039,1070935910965846035)),(79,(c3_037,1070935705093419540)),(94,(c3_037,1070935773560189460)),(109,(c3_037,1070935842498818580)),(124,(c3_037,1070935910965588500)),(140,(c3_183,1070935975390360080)),(141,(c3_183,1070935971348099600)),(142,(c3_183,1070935974855586320)),(143,(c3_183,1070935970813325840))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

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
private def c3_181 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,10),(1,2),(1,3),(1,4),(2,3),(2,9),(3,4),(5,6),(5,8),(6,7),(7,8),(9,10)]
  let t : Plan := sw 4 5 1 (fun | 3 => sw 1 5 0 (fun | 2 => sw 7 10 0 (fun | 6 => fin3 0x02315 0x03587 0x256a9 | 8 => fin3 0x02315 0x03567 0x258a9 | 9 => fin3 0x02315 0x03567 0x25879 | _ => .finish []) | 6 => fin3 0x02135 0x0329a 0x15876 | 8 => fin3 0x02135 0x0329a 0x15678 | _ => .finish []) | 6 => sw 1 8 3 (fun | 0 => fin3 0x02158 0x0329a 0x34678 | 2 => fin3 0x01582 0x0329a 0x34678 | 7 => sw 6 10 7 (fun | 0 => fin3 0x01583 0x02346 0x129a7 | 4 => fin3 0x01583 0x0217a 0x234a9 | 9 => fin3 0x01583 0x0217a 0x23469 | _ => .finish []) | _ => .finish []) | 8 => sw 1 6 3 (fun | 0 => fin3 0x02156 0x0329a 0x34876 | 2 => fin3 0x01562 0x0329a 0x34876 | 7 => sw 8 10 7 (fun | 0 => fin3 0x01563 0x02348 0x129a7 | 4 => fin3 0x01563 0x0217a 0x234a9 | 9 => fin3 0x01563 0x0217a 0x23489 | _ => .finish []) | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(75,(c3_031,1070930551132926480)),(90,(c3_031,1070931650391847440)),(105,(c3_031,1070932750122627600)),(120,(c3_031,1070933849381548560)),(76,(c3_066,1070930486708274225)),(91,(c3_066,1070931585967195185)),(106,(c3_066,1070932685697975345)),(121,(c3_066,1070933784956896305)),(77,(c3_031,1070930486708416530)),(92,(c3_031,1070931585967337490)),(107,(c3_031,1070932685698117650)),(122,(c3_031,1070933784957038610)),(78,(c3_066,1070930486708274195)),(93,(c3_066,1070931585967195155)),(108,(c3_066,1070932685697975315)),(123,(c3_066,1070933784956896275)),(79,(c3_167,1070930486708274225)),(94,(c3_167,1070931585967195185)),(109,(c3_167,1070932685697975345)),(124,(c3_167,1070933784956896305)),(139,(c3_182,1070934944598209040)),(154,(c3_182,1070935975390359810)),(140,(c3_184,1070934944598209040)),(155,(c3_184,1070935975390359570)),(141,(c3_184,1070934940555948560)),(156,(c3_184,1070935971348099090)),(142,(c3_184,1070934944063435280)),(157,(c3_184,1070935974855585810)),(143,(c3_184,1070934940021174800)),(158,(c3_184,1070935970813325330))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_187 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,3),(1,4),(2,5),(2,9),(3,4),(3,5),(5,6),(5,8),(6,7),(7,8)]
  let t : Plan := sw 4 6 1 (fun | 3 => fin3 0x01652 0x03129 0x35876 | 5 => sw 9 8 2 (fun | 0 => fin3 0x01352 0x03458 0x12876 | 5 => fin3 0x01352 0x03459 0x12876 | 7 => fin3 0x01679 0x02543 0x12853 | _ => .finish []) | 7 => fin3 0x01652 0x03129 0x34785 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_028,1070935765255729680)),(105,(c3_047,1070935842499080720)),(120,(c3_028,1070935902157812240)),(91,(c3_028,1070935765172167425)),(106,(c3_047,1070935821024568065)),(121,(c3_028,1070935902074249985)),(107,(c3_065,1070935821024172290)),(108,(c3_065,1070935842498937875)),(94,(c3_164,1070935773560308755)),(109,(c3_166,1070935842498937875)),(124,(c3_164,1070935910965707795)),(139,(c3_183,1070935975390298370)),(141,(c3_164,1070935958243972610)),(142,(c3_166,1070935958463125250)),(143,(c3_164,1070935958210418690))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_186 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,10),(1,2),(1,3),(1,4),(2,9),(2,10),(3,4),(3,9),(5,6),(5,8),(6,7),(7,8)]
  let t : Plan := sw 4 5 1 (fun | 3 => sw 7 10 0 (fun | 2 => fin3 0x01392 0x03567 0x12785 | 6 => fin3 0x01392 0x03587 0x12a65 | 8 => fin3 0x01392 0x03567 0x12a85 | _ => .finish []) | 6 => sw 10 7 0 (fun | 2 => fin3 0x01392 0x03467 0x12785 | 6 => sw 2 10 0 (fun | 1 => fin3 0x01587 0x0346a 0x1392a | 6 => fin3 0x01587 0x0312a 0x26439 | 9 => fin3 0x01587 0x0312a 0x346a9 | _ => .finish []) | 8 => fin3 0x01392 0x03467 0x12a85 | _ => .finish []) | 8 => sw 10 7 0 (fun | 2 => fin3 0x01392 0x03487 0x12765 | 6 => fin3 0x01392 0x03487 0x12a65 | 8 => sw 2 10 0 (fun | 1 => fin3 0x01567 0x0348a 0x1392a | 8 => fin3 0x01567 0x0312a 0x28439 | 9 => fin3 0x01567 0x0312a 0x348a9 | _ => .finish []) | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(75,(c3_043,1070930551132926480)),(90,(c3_043,1070931650391847440)),(105,(c3_043,1070932750122627600)),(120,(c3_043,1070933849381548560)),(76,(c3_043,1070930138816455425)),(91,(c3_043,1070931238075376385)),(106,(c3_043,1070932337806156545)),(121,(c3_043,1070933437065077505)),(77,(c3_063,1070930460938541570)),(92,(c3_063,1070931560197462530)),(107,(c3_063,1070932659928242690)),(122,(c3_063,1070933759187163650)),(78,(c3_063,1070930486708274195)),(93,(c3_063,1070931585967195155)),(108,(c3_063,1070932685697975315)),(123,(c3_063,1070933784956896275)),(79,(c3_162,1070930486708274195)),(94,(c3_162,1070931585967195155)),(109,(c3_162,1070932685697975315)),(124,(c3_162,1070933784956896275)),(154,(c3_182,1070935975390298370)),(140,(c3_187,1070934944598209040)),(155,(c3_162,1070935958496679170)),(141,(c3_187,1070934940555948560)),(156,(c3_162,1070935958243972610)),(142,(c3_187,1070934944063435280)),(157,(c3_162,1070935958463125250)),(143,(c3_187,1070934940021174800)),(158,(c3_162,1070935958210418690))]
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
private def c3_192 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,10),(1,2),(1,3),(1,4),(3,4),(3,9),(5,6),(5,8),(5,9),(5,10),(6,7),(7,8)]
  let t : Plan := sw 1 7 6 (fun | 0 => fin3 0x02143 0x0785a 0x13956 | 2 => sw 4 8 1 (fun | 3 => fin3 0x0165a 0x02783 0x13958 | 5 => fin3 0x01872 0x0345a 0x13956 | 7 => fin3 0x0165a 0x02743 0x13958 | _ => .finish []) | 3 => fin3 0x0165a 0x02143 0x37859 | 4 => sw 2 8 0 (fun | 1 => fin3 0x01658 0x0395a 0x13478 | 5 => fin3 0x0125a 0x03478 0x13956 | 7 => fin3 0x01658 0x0395a 0x12743 | _ => .finish []) | 8 => fin3 0x0165a 0x02143 0x13958 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_069,1070931650391847440)),(105,(c3_071,1070932750122627600)),(120,(c3_069,1070933849381548560)),(76,(c3_134,1070930551132926480)),(91,(c3_141,1070931650391847440)),(106,(c3_143,1070932750122627600)),(121,(c3_141,1070933849381548560)),(77,(c3_063,1070930460938541570)),(92,(c3_174,1070931650391847440)),(107,(c3_179,1070932750122627600)),(122,(c3_174,1070933849381548560)),(137,(c3_184,1070934944598209040)),(93,(c3_069,1070931585967195155)),(108,(c3_071,1070932685697975315)),(123,(c3_069,1070933784956896275)),(79,(c3_063,1070930521067886900)),(94,(c3_174,1070931585967195155)),(109,(c3_179,1070932685697975315)),(124,(c3_174,1070933784956896275)),(154,(c3_184,1070935975390221315)),(142,(c3_190,1070934944063435280)),(157,(c3_190,1070935974855443475))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_132 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,11),(1,2),(1,3),(1,4),(3,4),(3,9),(5,6),(5,8),(6,7),(7,8),(9,10),(10,11)]
  let t : Plan := sw 2 5 0 (fun | 1 => sw 4 7 1 (fun | 3 => fin3 0x01765 0x039ab 0x13785 | 6 => fin3 0x01785 0x039ab 0x13465 | 8 => fin3 0x01765 0x039ab 0x13485 | _ => .finish []) | 6 => sw 4 7 1 (fun | 3 => fin3 0x01785 0x039ab 0x12673 | 6 => fin3 0x01785 0x039ab 0x12643 | 8 => sw 8 6 5 (fun | 2 => fin3 0x01765 0x039ab 0x12843 | 4 => fin3 0x01265 0x039ab 0x13467 | 7 => fin3 0x01265 0x039ab 0x13487 | _ => .finish []) | _ => .finish []) | 8 => sw 4 7 1 (fun | 3 => fin3 0x01765 0x039ab 0x12873 | 6 => sw 6 8 5 (fun | 2 => fin3 0x01785 0x039ab 0x12643 | 4 => fin3 0x01285 0x039ab 0x13487 | 7 => fin3 0x01285 0x039ab 0x13467 | _ => .finish []) | 8 => fin3 0x01765 0x039ab 0x12843 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(75,(c3_002,1070831595086426640)),(90,(c3_002,1070849187019764240)),(105,(c3_002,1070866779424961040)),(120,(c3_002,1070884371358298640)),(76,(c3_133,1070831595086426640)),(91,(c3_133,1070849187019764240)),(106,(c3_133,1070866779424961040)),(121,(c3_133,1070884371358298640)),(151,(c3_144,1070919482715943440)),(77,(c3_150,1070831595086426640)),(92,(c3_150,1070849187019764240)),(107,(c3_150,1070866779424961040)),(122,(c3_150,1070884371358298640)),(137,(c3_181,1070901959249375760)),(152,(c3_186,1070919482715943440)),(78,(c3_002,1070829404652962835)),(93,(c3_002,1070846996586300435)),(108,(c3_002,1070864588991497235)),(123,(c3_002,1070882180924834835)),(79,(c3_150,1070829404652962835)),(94,(c3_150,1070846996586300435)),(109,(c3_150,1070864588991497235)),(124,(c3_150,1070882180924834835)),(154,(c3_186,1070909724550578225)),(169,(c3_181,1070934944598070275)),(140,(c3_188,1070901959249375760)),(155,(c3_192,1070919482715943440)),(170,(c3_188,1070934944598066195)),(141,(c3_188,1070901955207115280)),(156,(c3_192,1070919478673682960)),(171,(c3_188,1070934940555805715)),(142,(c3_188,1070901958714602000)),(157,(c3_192,1070919482181169680)),(172,(c3_188,1070934944063292435)),(143,(c3_188,1070901954672341520)),(158,(c3_192,1070919478138909200)),(173,(c3_188,1070934940021031955))]
  ⟨E,close E t (by decide +kernel) 12 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_195 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,6),(1,7),(1,8),(1,9),(2,6),(2,7),(3,4),(3,5),(3,8),(4,5)]
  let t : Plan := sw 4 6 1 (fun | 2 => fin3 0x01243 0x02719 0x14538 | 3 => fin3 0x01263 0x02719 0x14538 | 5 => sw 2 1 9 (fun | 4 => fin3 0x01729 0x02183 0x24356 | 6 => fin3 0x01729 0x02143 0x16538 | 8 => fin3 0x01729 0x02143 0x26538 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_135,1070935636374270480)),(76,(c3_135,1070935705093681680)),(62,(c3_044,1070935619194655490)),(77,(c3_044,1070935683619164930)),(93,(c3_083,1070935765138290945)),(108,(c3_083,1070935829562800385)),(94,(c3_087,1070935773694609185)),(109,(c3_087,1070935842414085665)),(139,(c3_023,1070935974871253505)),(95,(c3_087,1070935773693564705)),(110,(c3_087,1070935842413041185)),(140,(c3_023,1070935974602822145))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_196 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,4),(1,7),(1,8),(1,9),(3,4),(3,5),(3,8),(4,5),(4,6),(6,7)]
  let t : Plan := sw 0 4 2 (fun | 5 => fin3 0x01435 0x03819 0x12467 | 6 => fin3 0x01243 0x06719 0x14538 | 9 => fin3 0x01243 0x14538 0x17649 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_011,1070935768747426305)),(77,(c3_060,1070935695981488385)),(92,(c3_087,1070935773694609185)),(108,(c3_014,1070935837730226225)),(110,(c3_094,1070935842465595905)),(140,(c3_060,1070935970859405825)),(126,(c3_065,1070935894218983265)),(141,(c3_087,1070935949788268385))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_197 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,6),(1,7),(1,8),(1,9),(3,4),(3,5),(3,8),(4,5),(4,6),(4,7)]
  let t : Plan := sw 0 5 1 (fun | 2 => fin3 0x03519 0x12546 0x17438 | 4 => fin3 0x02153 0x04619 0x17438 | 9 => fin3 0x02153 0x16438 0x17459 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_135,1070935700559773715)),(62,(c3_044,1070935619194655490)),(77,(c3_064,1070935700479879425)),(139,(c3_044,1070935962791580420)),(140,(c3_064,1070935975357796865))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_198 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,6),(1,7),(1,8),(1,9),(3,4),(3,5),(3,7),(4,5),(6,7),(7,8)]
  let t : Plan := sw 0 4 1 (fun | 2 => sw 5 7 1 (fun | 4 => fin3 0x03419 0x12476 0x15378 | 6 => fin3 0x03419 0x12456 0x15378 | 8 => fin3 0x03419 0x12458 0x15376 | _ => .finish []) | 5 => sw 7 5 1 (fun | 0 => fin3 0x02143 0x07619 0x15378 | 6 => fin3 0x02143 0x05619 0x15378 | 8 => fin3 0x02143 0x05819 0x15376 | _ => .finish []) | 9 => sw 5 7 1 (fun | 4 => fin3 0x02143 0x15376 0x18749 | 6 => fin3 0x02143 0x15378 0x16549 | 8 => fin3 0x02143 0x15376 0x18549 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_135,1070935619223842835)),(76,(c3_135,1070935683648352275)),(62,(c3_065,1070935619194267905)),(77,(c3_065,1070935683618777345)),(94,(c3_065,1070935756780030065)),(124,(c3_065,1070935894218983025)),(139,(c3_065,1070935962791657985)),(95,(c3_065,1070935752485066865)),(125,(c3_065,1070935889924019825)),(140,(c3_065,1070935958496694785))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_194 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,10),(1,2),(1,6),(1,8),(1,9),(1,10),(3,4),(3,5),(3,9),(4,5),(6,7),(7,8)]
  let t : Plan := sw 0 4 1 (fun | 2 => sw 5 7 3 (fun | 4 => fin3 0x0341a 0x12476 0x18739 | 6 => fin3 0x0341a 0x12456 0x18739 | 8 => fin3 0x0341a 0x12458 0x16739 | _ => .finish []) | 5 => sw 7 5 0 (fun | 3 => fin3 0x02143 0x0761a 0x18739 | 6 => fin3 0x02143 0x0781a 0x16539 | 8 => fin3 0x02143 0x0761a 0x18539 | _ => .finish []) | 10 => sw 5 7 3 (fun | 4 => fin3 0x02143 0x16739 0x1874a | 6 => fin3 0x02143 0x1654a 0x18739 | 8 => fin3 0x02143 0x16739 0x1854a | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(105,(c3_075,1070932750138356240)),(61,(c3_134,1070929451621364240)),(76,(c3_134,1070930551132926480)),(62,(c3_063,1070929365721885185)),(77,(c3_063,1070930460938545665)),(107,(c3_195,1070932750138356240)),(93,(c3_100,1070931585963984195)),(108,(c3_119,1070932685710492995)),(123,(c3_100,1070933784953685315)),(94,(c3_196,1070931650643505680)),(109,(c3_197,1070932750138356240)),(124,(c3_196,1070933849129890320)),(154,(c3_063,1070935962791657985)),(95,(c3_196,1070931650642522640)),(110,(c3_197,1070932750137373200)),(125,(c3_196,1070933849128907280)),(155,(c3_063,1070935958496694785)),(142,(c3_198,1070934944598209040)),(157,(c3_195,1070935498917426960))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_201 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,8),(1,2),(1,4),(1,5),(2,4),(2,5),(3,4),(3,5),(3,6),(4,5),(6,7),(7,8)]
  let t : Plan := fin3 0x01452 0x03678 0x12435
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(91,(c3_021,1070935966828802625)),(106,(c3_036,1070935971358528065)),(92,(c3_021,1070935966828802370)),(107,(c3_036,1070935971358527810)),(109,(c3_036,1070935970858149140)),(124,(c3_021,1070935975388139540)),(110,(c3_036,1070935970858148885)),(125,(c3_021,1070935975388135445))]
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
private def c3_202 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,8),(1,2),(1,4),(1,6),(2,4),(2,6),(3,4),(3,5),(3,7),(4,5),(5,7),(5,8)]
  let t : Plan := sw 0 5 1 (fun | 2 => fin3 0x03758 0x12435 0x14526 | 4 => fin3 0x02614 0x03758 0x12435 | 7 => fin3 0x02143 0x07358 0x15426 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_026,1070935971358650945)),(107,(c3_026,1070935971358650690)),(93,(c3_022,1070935966833837075)),(95,(c3_036,1070935966831617045)),(111,(c3_203,1070935971363828240)),(126,(c3_169,1070935974868288545))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_204 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,5),(1,2),(1,4),(1,6),(2,4),(2,6),(3,4),(3,5),(3,7),(4,5),(5,8),(7,8)]
  let t : Plan := sw 0 3 1 (fun | 2 => fin3 0x03785 0x12354 0x13426 | 4 => fin3 0x02614 0x03785 0x12453 | 7 => fin3 0x02145 0x03587 0x13426 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(106,(c3_024,1070935971362845185)),(121,(c3_024,1070935975389254145)),(107,(c3_024,1070935971362844930)),(122,(c3_024,1070935975389253890)),(93,(c3_021,1070935966833852435)),(95,(c3_021,1070935967083413525)),(111,(c3_203,1070935971330011670)),(126,(c3_203,1070935975354454550))]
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
private def c3_206 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,8),(1,2),(1,4),(1,6),(2,4),(2,6),(3,4),(3,5),(3,7),(4,5),(6,7),(6,8)]
  let t : Plan := fin3 0x01268 0x02453 0x14376
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(124,(c3_022,1070935974868049940)),(95,(c3_036,1070935966831617045)),(125,(c3_203,1070935975354454550))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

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
private def c3_208 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,6),(1,7),(2,6),(2,7),(3,4),(3,5),(3,8),(4,5),(4,8),(4,9)]
  let t : Plan := sw 0 4 1 (fun | 2 => sw 1 5 2 (fun | 3 => fin3 0x03849 0x13426 0x14527 | 6 => fin3 0x03849 0x14527 0x24356 | 7 => fin3 0x03849 0x14526 0x24357 | _ => .finish []) | 5 => sw 5 2 3 (fun | 1 => fin3 0x02615 0x03849 0x14327 | 6 => fin3 0x02165 0x03849 0x14327 | 7 => fin3 0x02175 0x03849 0x14326 | _ => .finish []) | 8 => sw 8 2 3 (fun | 1 => fin3 0x02618 0x03549 0x14327 | 6 => fin3 0x02168 0x03549 0x14327 | 7 => fin3 0x02178 0x03549 0x14326 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_135,1070935636374270480)),(76,(c3_048,1070935704741625905)),(121,(c3_048,1070935910899859505)),(62,(c3_135,1070935636374270240)),(77,(c3_048,1070935704724848690)),(122,(c3_048,1070935910883082290)),(93,(c3_042,1070935773761970195)),(108,(c3_042,1070935842481381395)),(94,(c3_094,1070935769670096180)),(109,(c3_094,1070935838388524340)),(95,(c3_202,1070935773811126800)),(110,(c3_202,1070935842513826320)),(126,(c3_202,1070935910444839440)),(141,(c3_185,1070935974298986000)),(127,(c3_202,1070935910428127760)),(142,(c3_185,1070935974298920720))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_209 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,6),(1,7),(2,6),(2,7),(3,4),(3,5),(3,8),(4,5),(4,9),(8,9)]
  let t : Plan := sw 1 3 2 (fun | 4 => fin3 0x01623 0x02714 0x35498 | 5 => sw 2 3 4 (fun | 6 => fin3 0x01542 0x03894 0x16327 | 7 => fin3 0x01542 0x03894 0x16237 | 8 => fin3 0x01623 0x02894 0x15427 | _ => .finish []) | 6 => fin3 0x01723 0x02634 0x35498 | 7 => fin3 0x01623 0x02734 0x35498 | 8 => sw 3 6 0 (fun | 1 => fin3 0x01726 0x02354 0x13498 | 4 => fin3 0x01726 0x02354 0x16498 | 5 => fin3 0x01894 0x02716 0x23456 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_025,1070935705093681665)),(121,(c3_023,1070935910446805505)),(136,(c3_023,1070935974871253505)),(77,(c3_025,1070935705093681410)),(122,(c3_023,1070935910446805250)),(137,(c3_023,1070935974871253250)),(93,(c3_040,1070935756664938515)),(108,(c3_040,1070935825384349715)),(94,(c3_040,1070935756915548180)),(109,(c3_040,1070935825634959380)),(95,(c3_204,1070935773811126800)),(110,(c3_204,1070935842513826320)),(126,(c3_202,1070935910444446230)),(141,(c3_202,1070935974867911190)),(127,(c3_202,1070935910427669015)),(142,(c3_202,1070935974851133975))]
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
private def c3_210 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,6),(1,7),(2,6),(2,7),(3,4),(3,5),(3,6),(4,5),(6,8),(8,9)]
  let t : Plan := sw 4 7 1 (fun | 2 => fin3 0x01243 0x02689 0x14536 | 3 => fin3 0x01273 0x02689 0x14536 | 5 => fin3 0x01689 0x02143 0x26357 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_137,1070935636374270480)),(76,(c3_137,1070935705093681680)),(62,(c3_137,1070935636374270240)),(77,(c3_137,1070935705093681440)),(108,(c3_104,1070935838484923715)),(109,(c3_205,1070935842514809360)),(124,(c3_202,1070935910444839440)),(139,(c3_202,1070935974868955670)),(110,(c3_205,1070935842513826320)),(125,(c3_202,1070935910177452560)),(140,(c3_202,1070935974601568790)),(127,(c3_211,1070935910965850640)),(142,(c3_211,1070935975289696790))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_213 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,7),(1,2),(1,6),(1,7),(2,6),(2,7),(3,4),(3,5),(3,8),(4,5),(6,7),(6,8)]
  let t : Plan := sw 1 4 2 (fun | 0 => sw 0 7 4 (fun | 1 => fin3 0x01627 0x02453 0x34768 | 3 => fin3 0x02617 0x24537 0x34768 | 6 => fin3 0x02716 0x03547 0x24386 | _ => .finish []) | 3 => fin3 0x01627 0x02453 0x13867 | 5 => fin3 0x01672 0x03517 0x24386 | 6 => fin3 0x01762 0x03427 0x35468 | 7 => fin3 0x01627 0x02453 0x34768 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_022,1070935957705285665)),(76,(c3_022,1070935961731817505)),(62,(c3_022,1070935957705285650)),(77,(c3_022,1070935961731817490)),(94,(c3_038,1070935967018283540)),(109,(c3_022,1070935970589859860)),(95,(c3_038,1070935967017234965)),(110,(c3_022,1070935970321424405))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_212 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,6),(1,7),(2,6),(2,7),(3,4),(3,5),(3,8),(4,5),(6,8),(6,9)]
  let t : Plan := sw 4 7 1 (fun | 2 => fin3 0x01269 0x02453 0x14386 | 3 => fin3 0x01453 0x02169 0x26837 | 5 => fin3 0x01269 0x02753 0x14386 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_138,1070935636374270480)),(76,(c3_138,1070935705093681680)),(62,(c3_138,1070935636374270240)),(77,(c3_138,1070935705093681440)),(108,(c3_103,1070935838484923715)),(94,(c3_094,1070935769670096180)),(109,(c3_206,1070935842514809360)),(139,(c3_202,1070935974867911190)),(95,(c3_094,1070935769670095925)),(110,(c3_206,1070935842513826320)),(140,(c3_202,1070935974599479830)),(127,(c3_211,1070935910714192400)),(142,(c3_213,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_214 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(1,2),(1,6),(1,7),(2,6),(2,7),(3,4),(3,5),(3,8),(4,5),(6,9),(8,9)]
  let t : Plan := sw 0 4 1 (fun | 2 => sw 1 5 6 (fun | 2 => fin3 0x03426 0x14527 0x35698 | 3 => fin3 0x03896 0x12654 0x13427 | 7 => fin3 0x03426 0x12754 0x35698 | _ => .finish []) | 5 => sw 2 5 7 (fun | 1 => fin3 0x02615 0x03896 0x14357 | 3 => fin3 0x02143 0x05716 0x23896 | 6 => fin3 0x02143 0x05716 0x35698 | _ => .finish []) | 6 => sw 1 5 7 (fun | 2 => fin3 0x02753 0x14526 0x34698 | 3 => fin3 0x02143 0x13896 0x26457 | 6 => fin3 0x02143 0x26457 0x35698 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_055,1070935632310724385)),(76,(c3_055,1070935701013423905)),(121,(c3_077,1070935910965850145)),(62,(c3_055,1070935632310724370)),(77,(c3_055,1070935701013423890)),(122,(c3_077,1070935910965850130)),(108,(c3_102,1070935838484923715)),(94,(c3_040,1070935756915548180)),(109,(c3_207,1070935842514809360)),(139,(c3_185,1070935974298986000)),(95,(c3_040,1070935752620580885)),(110,(c3_207,1070935842513826320)),(140,(c3_185,1070935974283257360)),(127,(c3_211,1070935910596751895)),(142,(c3_213,1070935975138701840))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_199 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,10),(1,2),(1,6),(1,7),(2,6),(2,7),(3,4),(3,5),(3,8),(4,5),(8,9),(9,10)]
  let t : Plan := sw 0 4 1 (fun | 2 => sw 1 5 2 (fun | 3 => fin3 0x0389a 0x13426 0x14527 | 6 => fin3 0x0389a 0x14527 0x24356 | 7 => fin3 0x0389a 0x14526 0x24357 | _ => .finish []) | 5 => sw 2 5 1 (fun | 3 => fin3 0x02615 0x0389a 0x14327 | 6 => fin3 0x02715 0x0389a 0x14356 | 7 => fin3 0x02615 0x0389a 0x14357 | _ => .finish []) | 10 => sw 1 5 2 (fun | 3 => fin3 0x02613 0x14527 0x34a98 | 6 => fin3 0x02653 0x14527 0x34a98 | 7 => fin3 0x02753 0x14526 0x34a98 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_136,1070929451621364240)),(76,(c3_136,1070930551132926480)),(121,(c3_076,1070933784957038625)),(136,(c3_195,1070934944598209040)),(62,(c3_136,1070929451621364000)),(77,(c3_136,1070930551132926240)),(122,(c3_076,1070933784957038610)),(137,(c3_195,1070934944598208800)),(93,(c3_101,1070931513738069315)),(108,(c3_101,1070932613232919875)),(94,(c3_200,1070931650643505680)),(109,(c3_200,1070932750138356240)),(139,(c3_208,1070934944598209040)),(154,(c3_209,1070935975390360080)),(95,(c3_200,1070931650642522640)),(110,(c3_200,1070932750137373200)),(140,(c3_208,1070934944597226000)),(155,(c3_209,1070935975389377040)),(126,(c3_210,1070933849381548560)),(141,(c3_212,1070934944598209040)),(156,(c3_214,1070935975390360080)),(127,(c3_210,1070933849129890320)),(142,(c3_212,1070934944346550800)),(157,(c3_214,1070935975138701840))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_217 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,8),(1,2),(1,4),(1,7),(2,3),(2,6),(3,4),(3,5),(4,5),(4,6),(6,7),(6,8)]
  let t : Plan := fin3 0x01762 0x03468 0x12354
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(108,(c3_026,1070935971347833875)),(110,(c3_203,1070935971308053830)),(125,(c3_160,1070935975307530800))]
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
private def c3_216 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,4),(1,7),(2,3),(2,8),(3,4),(3,5),(4,5),(4,6),(6,7),(8,9)]
  let t : Plan := sw 0 7 2 (fun | 3 => fin3 0x01289 0x14327 0x35467 | 6 => fin3 0x01289 0x03546 0x14327 | 9 => fin3 0x01453 0x12897 0x23467 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_028,1070935773809029440)),(92,(c3_028,1070935769780400450)),(108,(c3_025,1070935838488134675)),(124,(c3_060,1070935898126820660)),(139,(c3_060,1070935966829643060)),(110,(c3_204,1070935838485054785)),(125,(c3_163,1070935910964867360)),(140,(c3_163,1070935975389376770)),(126,(c3_217,1070935910965850640)),(141,(c3_217,1070935975390359570)),(127,(c3_218,1070935910965850640)),(142,(c3_218,1070935975390359570))]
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
private def c3_219 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,6),(1,7),(2,3),(2,8),(3,4),(3,5),(4,5),(4,6),(4,7),(8,9)]
  let t : Plan := sw 0 1 3 (fun | 6 => fin3 0x01289 0x02346 0x13547 | 7 => fin3 0x01289 0x02347 0x13546 | 9 => fin3 0x01982 0x12346 0x13547 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_025,1070935701067007025)),(124,(c3_064,1070935910882747700)),(139,(c3_064,1070935975307380020)),(125,(c3_165,1070935910933410080)),(140,(c3_165,1070935975357919490)),(126,(c3_220,1070935910965850640)),(141,(c3_220,1070935975390359570)),(127,(c3_220,1070935910714192400)),(142,(c3_220,1070935975138701330))]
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
private def c3_221 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,6),(1,8),(2,3),(2,6),(3,4),(3,5),(4,5),(6,7),(6,9),(7,8)]
  let t : Plan := sw 0 3 1 (fun | 4 => fin3 0x02354 0x03169 0x12678 | 5 => fin3 0x02345 0x03169 0x12678 | 9 => sw 4 7 3 (fun | 5 => fin3 0x02613 0x12378 0x35769 | 6 => fin3 0x02613 0x12378 0x35469 | 8 => fin3 0x02673 0x12396 0x13548 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(105,(c3_077,1070935842514809360)),(61,(c3_056,1070935631796905265)),(76,(c3_056,1070935700516381745)),(108,(c3_109,1070935837728843075)),(123,(c3_103,1070935902909433155)),(94,(c3_060,1070935765251269940)),(109,(c3_220,1070935842514809360)),(124,(c3_218,1070935910714192400)),(139,(c3_164,1070935962791719170)),(95,(c3_060,1070935765251269685)),(110,(c3_220,1070935842513826320)),(125,(c3_218,1070935910713209360)),(140,(c3_164,1070935958496817410)),(143,(c3_222,1070935975390360080))]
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
private def c3_215 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,10),(1,2),(1,6),(1,8),(2,3),(2,9),(3,4),(3,5),(4,5),(6,7),(7,8),(9,10)]
  let t : Plan := sw 0 1 3 (fun | 6 => sw 4 10 3 (fun | 0 => fin3 0x01876 0x02354 0x129a3 | 5 => fin3 0x01876 0x0213a 0x235a9 | 9 => fin3 0x01876 0x0213a 0x23549 | _ => .finish []) | 8 => sw 4 10 3 (fun | 0 => fin3 0x01678 0x02354 0x129a3 | 5 => fin3 0x01678 0x0213a 0x235a9 | 9 => fin3 0x01678 0x0213a 0x23549 | _ => .finish []) | 10 => sw 4 7 3 (fun | 5 => fin3 0x01a92 0x12376 0x13578 | 6 => fin3 0x01a92 0x12378 0x13546 | 8 => fin3 0x01a92 0x12376 0x13548 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(105,(c3_076,1070932750138356240)),(61,(c3_066,1070929387196646705)),(76,(c3_066,1070930486708274225)),(107,(c3_076,1070932685713846290)),(93,(c3_110,1070931585963984195)),(108,(c3_121,1070932685710492995)),(123,(c3_110,1070933784953685315)),(94,(c3_216,1070931650643505680)),(109,(c3_219,1070932750138356240)),(124,(c3_216,1070933849129890320)),(139,(c3_162,1070934931999568160)),(154,(c3_162,1070935962791719170)),(95,(c3_216,1070931650642522640)),(110,(c3_219,1070932750137373200)),(125,(c3_216,1070933849128907280)),(140,(c3_162,1070934927704666400)),(155,(c3_162,1070935958496817410)),(141,(c3_221,1070934944598209040)),(156,(c3_221,1070935975390359570)),(142,(c3_223,1070934944598209040)),(157,(c3_223,1070935975390359570)),(143,(c3_221,1070934936041828880)),(158,(c3_221,1070935966833979410))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_226 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,8),(1,2),(1,4),(1,7),(2,6),(2,8),(3,4),(3,5),(3,6),(4,5),(4,6),(6,7)]
  let t : Plan := sw 0 5 1 (fun | 2 => fin3 0x03528 0x12634 0x15467 | 4 => fin3 0x02143 0x04628 0x15367 | 8 => fin3 0x02143 0x15367 0x26458 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(77,(c3_026,1070935962534953010)),(124,(c3_026,1070935975374430980)),(110,(c3_169,1070935969781657940)),(125,(c3_160,1070935975307522640)),(127,(c3_169,1070935974565971570))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_227 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(1,2),(1,4),(1,7),(2,6),(2,8),(3,4),(3,5),(3,8),(4,5),(4,6),(6,7)]
  let t : Plan := fin3 0x01453 0x02176 0x26438
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(77,(c3_147,1070935962791719200)),(108,(c3_024,1070935971347956755)),(110,(c3_203,1070935971360474435)),(127,(c3_156,1070935974818046240))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_228 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,7),(1,2),(1,4),(1,7),(2,7),(2,8),(3,4),(3,5),(3,8),(4,5),(4,6),(6,7)]
  let t : Plan := sw 0 4 2 (fun | 5 => fin3 0x01435 0x03827 0x12467 | 6 => fin3 0x01276 0x03417 0x24538 | 7 => fin3 0x01453 0x12467 0x27438 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(77,(c3_026,1070935962269717250)),(110,(c3_026,1070935971361588245)),(126,(c3_169,1070935974565971570))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_225 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,4),(1,7),(2,8),(2,9),(3,4),(3,5),(3,8),(4,5),(4,6),(6,7)]
  let t : Plan := sw 6 9 0 (fun | 2 => fin3 0x01453 0x02176 0x26438 | 4 => fin3 0x01453 0x02176 0x28349 | 7 => fin3 0x01792 0x03546 0x12834 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_030,1070935773809029440)),(77,(c3_146,1070935705093681440)),(92,(c3_087,1070935773694609170)),(108,(c3_023,1070935838488134675)),(139,(c3_045,1070935962775790340)),(110,(c3_202,1070935838484923715)),(140,(c3_163,1070935975389253890)),(126,(c3_226,1070935910965850640)),(141,(c3_227,1070935975390360080)),(127,(c3_172,1070935893482211105)),(142,(c3_228,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_229 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,6),(1,7),(2,8),(2,9),(3,4),(3,5),(3,8),(4,5),(4,6),(4,7)]
  let t : Plan := sw 0 5 1 (fun | 2 => fin3 0x03829 0x12546 0x15347 | 4 => fin3 0x02164 0x03829 0x15347 | 9 => sw 4 3 0 (fun | 6 => fin3 0x02154 0x16347 0x28359 | 7 => fin3 0x02154 0x16437 0x28359 | 8 => fin3 0x02164 0x15347 0x28459 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_048,1070935700480271105)),(62,(c3_135,1070935636374270240)),(77,(c3_140,1070935694606088480)),(139,(c3_046,1070935962791518980)),(140,(c3_165,1070935975357796610)),(126,(c3_173,1070935901552051745)),(141,(c3_228,1070935973796524640)),(127,(c3_173,1070935897257084705)),(142,(c3_228,1070935973779747440))]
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
private def c3_230 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,6),(1,8),(2,6),(2,9),(3,4),(3,5),(3,6),(4,5),(6,7),(7,8)]
  let t : Plan := sw 0 4 1 (fun | 2 => fin3 0x03429 0x12678 0x14536 | 5 => sw 2 1 0 (fun | 4 => fin3 0x01635 0x03429 0x12678 | 8 => fin3 0x01435 0x03629 0x12876 | 9 => fin3 0x01435 0x03619 0x12678 | _ => .finish []) | 9 => fin3 0x02943 0x12678 0x14536 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(105,(c3_077,1070935842447701520)),(61,(c3_028,1070935631777571585)),(76,(c3_028,1070935700480271105)),(62,(c3_146,1070935635586855200)),(77,(c3_146,1070935704037896480)),(123,(c3_107,1070935910962496835)),(109,(c3_173,1070935837127542305)),(124,(c3_172,1070935893750646305)),(139,(c3_164,1070935962791657730)),(110,(c3_173,1070935837379200545)),(125,(c3_172,1070935889472456225)),(140,(c3_164,1070935958496694530)),(142,(c3_231,1070935975390360080)),(143,(c3_211,1070935971263164950))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_232 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(1,2),(1,6),(1,8),(2,6),(2,9),(3,4),(3,5),(3,9),(4,5),(6,7),(7,8)]
  let t : Plan := sw 0 4 1 (fun | 2 => fin3 0x03416 0x12678 0x24539 | 5 => fin3 0x02935 0x03416 0x12678 | 6 => sw 1 2 4 (fun | 0 => fin3 0x01643 0x12678 0x24539 | 8 => fin3 0x02453 0x12876 0x26439 | 9 => fin3 0x02453 0x12678 0x16439 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_045,1070935619480724225)),(76,(c3_045,1070935683905233665)),(62,(c3_025,1070935627816899330)),(77,(c3_025,1070935696535327490)),(108,(c3_106,1070935838417093955)),(123,(c3_106,1070935910962496835)),(94,(c3_045,1070935756903621380)),(109,(c3_228,1070935840669315680)),(124,(c3_228,1070935910714192400)),(95,(c3_045,1070935752608654085)),(110,(c3_228,1070935840668332640)),(125,(c3_228,1070935910713209360)),(142,(c3_211,1070935973679085095)),(143,(c3_211,1070935970726294040))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_233 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,6),(1,8),(2,7),(2,9),(3,4),(3,5),(3,7),(4,5),(6,7),(7,8)]
  let t : Plan := sw 3 9 2 (fun | 4 => fin3 0x01672 0x03549 0x12378 | 5 => fin3 0x01672 0x03459 0x12378 | 7 => sw 4 6 1 (fun | 3 => fin3 0x01872 0x03679 0x12354 | 5 => fin3 0x01879 0x02143 0x23567 | 7 => fin3 0x01872 0x03479 0x12354 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_047,1070935619194659585)),(76,(c3_047,1070935683619169025)),(62,(c3_140,1070935630184528160)),(77,(c3_140,1070935698903939360)),(94,(c3_226,1070935773812109840)),(124,(c3_226,1070935910714192400)),(139,(c3_166,1070935962791657730)),(95,(c3_226,1070935773811126800)),(125,(c3_226,1070935910713209360)),(140,(c3_166,1070935958496694530)),(141,(c3_211,1070935973679085095)),(143,(c3_211,1070935965089151015))]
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
private def c3_224 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,10),(1,2),(1,6),(1,8),(2,9),(2,10),(3,4),(3,5),(3,9),(4,5),(6,7),(7,8)]
  let t : Plan := sw 2 3 1 (fun | 4 => sw 10 7 0 (fun | 2 => fin3 0x01672 0x03187 0x24539 | 6 => fin3 0x016a2 0x03187 0x24539 | 8 => fin3 0x018a2 0x03167 0x24539 | _ => .finish []) | 5 => sw 10 7 0 (fun | 2 => fin3 0x01672 0x03187 0x25439 | 6 => fin3 0x016a2 0x03187 0x25439 | 8 => fin3 0x018a2 0x03167 0x25439 | _ => .finish []) | 10 => sw 4 7 3 (fun | 5 => fin3 0x01673 0x0293a 0x13578 | 6 => fin3 0x01873 0x0293a 0x13546 | 8 => fin3 0x01673 0x0293a 0x13548 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(105,(c3_078,1070932750138356240)),(61,(c3_043,1070929108024304385)),(76,(c3_043,1070930138816455425)),(62,(c3_145,1070929451621364000)),(77,(c3_145,1070930551132926240)),(107,(c3_195,1070932750138356000)),(93,(c3_105,1070931585963984195)),(108,(c3_120,1070932685710492995)),(123,(c3_105,1070933784953685315)),(94,(c3_225,1070931650643505680)),(109,(c3_229,1070932750138356240)),(124,(c3_225,1070933849129890320)),(154,(c3_162,1070935962791657730)),(95,(c3_225,1070931650642522640)),(110,(c3_229,1070932750137373200)),(125,(c3_225,1070933849128907280)),(155,(c3_162,1070935958496694530)),(141,(c3_230,1070934944598209040)),(156,(c3_232,1070935975390360080)),(142,(c3_233,1070934944598209040)),(157,(c3_234,1070935975390360080)),(143,(c3_230,1070934936041828880)),(158,(c3_232,1070935966833979920))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_237 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,7),(1,2),(1,4),(1,7),(3,4),(3,5),(3,6),(4,5),(4,6),(6,7),(6,8),(7,8)]
  let t : Plan := sw 0 5 1 (fun | 2 => fin3 0x03687 0x12534 0x15467 | 4 => fin3 0x02143 0x04687 0x15367 | 7 => fin3 0x02143 0x15367 0x45786 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(77,(c3_153,1070935962791719200)),(92,(c3_029,1070935967081513010)),(122,(c3_169,1070935974565971570)),(110,(c3_029,1070935971362640645)),(125,(c3_169,1070935973707396965))]
  ⟨E,close E t (by decide +kernel) 9 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_236 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,4),(1,7),(3,4),(3,5),(3,6),(4,5),(4,6),(6,7),(6,8),(8,9)]
  let t : Plan := sw 0 5 1 (fun | 2 => fin3 0x03689 0x12534 0x15467 | 4 => fin3 0x02143 0x04689 0x15367 | 9 => fin3 0x02143 0x15367 0x45986 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_065,1070935894218983265)),(77,(c3_152,1070935705093681440)),(92,(c3_028,1070935769780400450)),(122,(c3_226,1070935910965850640)),(139,(c3_030,1070935975374492420)),(110,(c3_207,1070935838484923715)),(125,(c3_228,1070935910710838595)),(140,(c3_218,1070935975135347525)),(142,(c3_237,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_238 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,4),(1,7),(3,4),(3,5),(3,8),(4,5),(4,6),(6,7),(6,8),(6,9)]
  let t : Plan := fin3 0x01769 0x02143 0x35468
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(121,(c3_085,1070935910965850625)),(77,(c3_154,1070935705093681440)),(92,(c3_087,1070935773694609170)),(122,(c3_217,1070935910965850640)),(108,(c3_030,1070935838472406035)),(110,(c3_206,1070935838484923715)),(140,(c3_218,1070935975135348035))]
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
private def c3_235 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,10),(1,2),(1,4),(1,7),(3,4),(3,5),(3,8),(4,5),(4,6),(6,7),(8,9),(9,10)]
  let t : Plan := sw 0 4 2 (fun | 5 => fin3 0x01435 0x0389a 0x12467 | 6 => sw 3 6 4 (fun | 5 => fin3 0x01246 0x0389a 0x14567 | 7 => fin3 0x01246 0x0389a 0x14537 | 8 => fin3 0x01453 0x0689a 0x12467 | _ => .finish []) | 10 => fin3 0x01453 0x12467 0x34a98 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_017,1070931650640425280)),(121,(c3_084,1070933784957039105)),(136,(c3_196,1070934944598209040)),(77,(c3_151,1070930551132926240)),(92,(c3_200,1070931650643505680)),(122,(c3_216,1070933849381548560)),(137,(c3_225,1070934944598209040)),(108,(c3_017,1070932613236130835)),(139,(c3_196,1070934815494178115)),(154,(c3_084,1070935975135348020)),(110,(c3_200,1070932613232919875)),(140,(c3_225,1070934815494178115)),(155,(c3_216,1070935910710838595)),(126,(c3_236,1070933849381548560)),(141,(c3_238,1070934944598209040)),(156,(c3_239,1070935975390360080)),(127,(c3_239,1070933784702027075)),(142,(c3_238,1070934815494178115)),(157,(c3_236,1070935910710838595))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_242 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,6),(1,7),(3,4),(3,5),(3,6),(4,5),(4,6),(4,7),(6,8),(8,9)]
  let t : Plan := sw 0 5 1 (fun | 2 => fin3 0x03689 0x12546 0x15347 | 4 => fin3 0x02153 0x04689 0x16347 | 9 => fin3 0x02153 0x16347 0x45986 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_055,1070935705003452225)),(62,(c3_137,1070935636374270240)),(77,(c3_158,1070935705093681440)),(122,(c3_173,1070935901552051745)),(139,(c3_087,1070935975387006260)),(125,(c3_228,1070935910173967715)),(140,(c3_220,1070935975387005765)),(127,(c3_177,1070935881333159750)),(142,(c3_226,1070935962787316835))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_243 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,9),(1,2),(1,6),(1,7),(3,4),(3,5),(3,8),(4,5),(4,6),(4,7),(6,8),(6,9)]
  let t : Plan := fin3 0x01743 0x02169 0x35468
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_138,1070935701067006995)),(62,(c3_138,1070935636374270240)),(77,(c3_161,1070935705093681440)),(122,(c3_220,1070935910965850640)),(140,(c3_220,1070935975387006275)),(127,(c3_177,1070935881333159495)),(142,(c3_177,1070935962722371095))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_241 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,10),(1,2),(1,6),(1,7),(3,4),(3,5),(3,8),(4,5),(4,6),(4,7),(8,9),(9,10)]
  let t : Plan := sw 0 5 1 (fun | 2 => fin3 0x0389a 0x12546 0x15347 | 4 => fin3 0x02164 0x0389a 0x15347 | 10 => sw 1 2 0 (fun | 5 => fin3 0x01643 0x12547 0x35a98 | 6 => fin3 0x01543 0x12647 0x35a98 | 7 => fin3 0x01543 0x12746 0x35a98 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(76,(c3_136,1070930414230701075)),(121,(c3_086,1070933784957039105)),(136,(c3_197,1070934944598209040)),(62,(c3_136,1070929451621364000)),(77,(c3_157,1070930551132926240)),(122,(c3_219,1070933849381548560)),(137,(c3_229,1070934944598209040)),(139,(c3_197,1070934815745836355)),(154,(c3_086,1070935975387006260)),(140,(c3_229,1070934815745836355)),(155,(c3_219,1070935910962496835)),(126,(c3_242,1070933849381548560)),(141,(c3_243,1070934944598209040)),(156,(c3_242,1070935910962496835)),(127,(c3_242,1070933849129890320)),(142,(c3_243,1070934944346550800)),(157,(c3_242,1070935910710838595))]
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
private def c3_246 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,7),(1,2),(1,6),(1,8),(3,4),(3,5),(3,9),(4,5),(4,7),(4,9),(6,7),(7,8)]
  let t : Plan := sw 4 6 1 (fun | 3 => fin3 0x01453 0x02187 0x36749 | 5 => fin3 0x01493 0x02187 0x34765 | 9 => fin3 0x01453 0x02187 0x34769 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_135,1070935606342087440)),(76,(c3_047,1070935675029241905)),(136,(c3_047,1070935949906886705)),(62,(c3_149,1070935636374270240)),(77,(c3_166,1070935705093681440)),(137,(c3_166,1070935962791719200)),(93,(c3_048,1070935769735108355)),(123,(c3_048,1070935898584127235)),(95,(c3_172,1070935743641761605)),(125,(c3_172,1070935880543844165)),(141,(c3_172,1070935949799929670)),(143,(c3_172,1070935949263058760))]
  ⟨E,close E t (by decide +kernel) 10 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_244 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,10),(1,2),(1,6),(1,8),(3,4),(3,5),(3,9),(4,5),(4,9),(4,10),(6,7),(7,8)]
  let t : Plan := sw 0 4 1 (fun | 2 => sw 5 7 4 (fun | 3 => fin3 0x0394a 0x12476 0x14378 | 6 => fin3 0x0394a 0x12478 0x14356 | 8 => fin3 0x0394a 0x12476 0x14358 | _ => .finish []) | 5 => sw 5 7 3 (fun | 0 => fin3 0x02167 0x0394a 0x14378 | 6 => fin3 0x02165 0x0394a 0x14378 | 8 => fin3 0x02185 0x0394a 0x14376 | _ => .finish []) | 9 => sw 9 7 3 (fun | 0 => fin3 0x02167 0x0354a 0x14378 | 6 => fin3 0x02169 0x0354a 0x14378 | 8 => fin3 0x02189 0x0354a 0x14376 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(105,(c3_079,1070932750138356240)),(61,(c3_134,1070929451621364240)),(76,(c3_043,1070930005672411185)),(136,(c3_043,1070934403718660145)),(62,(c3_145,1070929451621364000)),(77,(c3_162,1070930551132926240)),(107,(c3_208,1070932750138356240)),(137,(c3_162,1070934931999568160)),(93,(c3_093,1070931585963984195)),(108,(c3_095,1070932685710492995)),(123,(c3_093,1070933784953685315)),(94,(c3_196,1070931585963984195)),(109,(c3_197,1070932685710492995)),(124,(c3_196,1070933784953685315)),(95,(c3_225,1070931585963983955)),(110,(c3_229,1070932685710492755)),(125,(c3_225,1070933784953685075)),(141,(c3_225,1070934609620960355)),(156,(c3_245,1070935975390360080)),(142,(c3_229,1070934609855841395)),(157,(c3_246,1070935975390360080)),(143,(c3_225,1070934609587405955)),(158,(c3_245,1070935966833979920))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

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
private def c3_247 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,6),(1,8),(3,4),(3,5),(3,9),(4,5),(4,10),(6,7),(7,8),(9,10)]
  let t : Plan := sw 2 3 1 (fun | 4 => sw 2 7 0 (fun | 4 => fin3 0x01674 0x03187 0x354a9 | 6 => fin3 0x01624 0x03187 0x354a9 | 8 => fin3 0x01824 0x03167 0x354a9 | _ => .finish []) | 5 => sw 7 10 4 (fun | 6 => fin3 0x01874 0x02543 0x139a6 | 8 => fin3 0x01674 0x02543 0x139a8 | 9 => fin3 0x01674 0x02543 0x13978 | _ => .finish []) | 9 => sw 5 7 3 (fun | 4 => fin3 0x01673 0x029a4 0x13478 | 6 => fin3 0x01873 0x029a4 0x13456 | 8 => fin3 0x01673 0x029a4 0x13458 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(105,(c3_080,1070932750138356240)),(76,(c3_066,1070930551132926465)),(136,(c3_063,1070934931999568385)),(151,(c3_063,1070935962791657985)),(77,(c3_167,1070930551132926240)),(107,(c3_209,1070932750138356240)),(137,(c3_162,1070934931999568130)),(152,(c3_162,1070935962791657730)),(93,(c3_084,1070931585963984195)),(108,(c3_086,1070932685710492995)),(123,(c3_084,1070933784953685315)),(94,(c3_084,1070931650388493620)),(109,(c3_086,1070932750135002420)),(124,(c3_084,1070933849378194740)),(95,(c3_216,1070931585963983955)),(110,(c3_219,1070932685710492755)),(125,(c3_216,1070933784953685075)),(141,(c3_248,1070934944598209040)),(156,(c3_248,1070935975390298640)),(142,(c3_249,1070934944598209040)),(157,(c3_249,1070935975390298640)),(143,(c3_248,1070934936041828880)),(158,(c3_248,1070935966833918480))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_251 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,7),(1,2),(1,6),(1,8),(3,4),(3,5),(3,6),(4,5),(6,7),(6,9),(7,8),(7,9)]
  let t : Plan := sw 4 8 1 (fun | 3 => fin3 0x01453 0x02167 0x36978 | 5 => fin3 0x01697 0x02143 0x35876 | 7 => fin3 0x01453 0x02167 0x34796 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_087,1070935606195348785)),(76,(c3_087,1070935674914825265)),(62,(c3_172,1070935636374270240)),(77,(c3_172,1070935705093681440)),(137,(c3_231,1070935975390360080)),(123,(c3_115,1070935910962496835)),(109,(c3_087,1070935842511455540)),(124,(c3_240,1070935910714192400)),(139,(c3_172,1070935949799929670)),(110,(c3_087,1070935842511455285)),(125,(c3_240,1070935910713209360)),(140,(c3_172,1070935949799864150))]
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
private def c3_250 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,10),(1,2),(1,6),(1,8),(3,4),(3,5),(3,6),(4,5),(6,7),(6,9),(7,8),(9,10)]
  let t : Plan := sw 2 3 1 (fun | 4 => fin3 0x0169a 0x02453 0x13678 | 5 => fin3 0x0169a 0x02543 0x13678 | 6 => sw 4 7 6 (fun | 3 => fin3 0x01873 0x0269a 0x13546 | 5 => fin3 0x01643 0x0269a 0x13578 | 8 => fin3 0x01643 0x0269a 0x13548 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(105,(c3_076,1070932750071248400)),(61,(c3_139,1070929451621364240)),(76,(c3_139,1070930551132926480)),(62,(c3_171,1070929451621364000)),(77,(c3_171,1070930551132926240)),(107,(c3_210,1070932750138356240)),(137,(c3_230,1070934944598209040)),(123,(c3_114,1070933784953685315)),(109,(c3_242,1070932750138356240)),(124,(c3_239,1070933784953685315)),(139,(c3_225,1070934609620960355)),(154,(c3_248,1070935975390360080)),(110,(c3_242,1070932750137373200)),(125,(c3_239,1070933784953685075)),(140,(c3_225,1070934540901483875)),(155,(c3_248,1070935975389377040)),(157,(c3_251,1070935975390360080)),(143,(c3_252,1070934944598209040)),(158,(c3_233,1070935498397331840))]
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
private def c3_253 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,10),(1,2),(1,6),(1,8),(3,4),(3,5),(3,9),(4,5),(6,7),(6,9),(6,10),(7,8)]
  let t : Plan := sw 4 7 3 (fun | 5 => fin3 0x01873 0x0216a 0x35769 | 6 => fin3 0x01873 0x0216a 0x35469 | 8 => sw 6 8 10 (fun | 4 => fin3 0x01673 0x0218a 0x35469 | 7 => fin3 0x01693 0x0218a 0x35487 | 9 => fin3 0x01673 0x0218a 0x35489 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(105,(c3_078,1070932750071248400)),(61,(c3_141,1070929451621364240)),(76,(c3_141,1070930551132926480)),(62,(c3_174,1070929451621364000)),(77,(c3_174,1070930551132926240)),(107,(c3_212,1070932750138356240)),(137,(c3_221,1070934944598209040)),(108,(c3_122,1070932685710492995)),(123,(c3_113,1070933784953685315)),(94,(c3_196,1070931585963984195)),(109,(c3_243,1070932750138356240)),(124,(c3_238,1070933784953685315)),(154,(c3_248,1070935975390298640)),(95,(c3_196,1070931585963983955)),(110,(c3_243,1070932750137373200)),(125,(c3_238,1070933784953685075)),(155,(c3_248,1070935975389254160)),(143,(c3_252,1070934936041828880)),(158,(c3_254,1070935975390360080))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_255 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,6),(1,2),(1,6),(1,8),(3,4),(3,5),(3,9),(4,5),(6,7),(6,10),(7,8),(9,10)]
  let t : Plan := sw 2 3 1 (fun | 4 => fin3 0x01876 0x02453 0x139a6 | 5 => fin3 0x01876 0x02543 0x139a6 | 9 => sw 4 7 3 (fun | 5 => fin3 0x01673 0x029a6 0x13578 | 6 => fin3 0x01873 0x029a6 0x13546 | 8 => fin3 0x01673 0x029a6 0x13548 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_139,1070929387196646675)),(76,(c3_139,1070930486708274195)),(136,(c3_088,1070934944598209025)),(62,(c3_176,1070929451621364000)),(77,(c3_176,1070930551132926240)),(107,(c3_214,1070932750138356240)),(137,(c3_221,1070934944598208530)),(152,(c3_232,1070935975390360080)),(108,(c3_105,1070932582966101315)),(123,(c3_112,1070933784953685315)),(94,(c3_084,1070931650388493620)),(109,(c3_242,1070932685710492995)),(124,(c3_236,1070933784953685315)),(154,(c3_245,1070935975390360080)),(95,(c3_084,1070931650388493365)),(110,(c3_242,1070932685710492755)),(125,(c3_236,1070933784953685075)),(155,(c3_245,1070935975389377040)),(142,(c3_252,1070934775651646055)),(143,(c3_233,1070934403717542240)),(158,(c3_254,1070935966833979920))]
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
private def c3_257 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,10),(1,2),(1,6),(1,8),(3,4),(3,5),(3,9),(4,5),(6,7),(7,8),(7,9),(7,10)]
  let t : Plan := sw 4 6 1 (fun | 3 => sw 3 2 6 (fun | 1 => fin3 0x01453 0x0267a 0x13978 | 5 => fin3 0x01452 0x0397a 0x12678 | 9 => fin3 0x01453 0x0267a 0x12978 | _ => .finish []) | 5 => fin3 0x0187a 0x02143 0x35679 | 7 => fin3 0x0187a 0x02143 0x35479 | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(61,(c3_143,1070929451621364240)),(76,(c3_143,1070930551132926480)),(136,(c3_090,1070934944598209025)),(62,(c3_179,1070929451621364000)),(77,(c3_179,1070930551132926240)),(107,(c3_195,1070932750138356000)),(137,(c3_223,1070934944598209040)),(93,(c3_117,1070931585963984195)),(123,(c3_117,1070933784953685315)),(94,(c3_238,1070931650643505680)),(109,(c3_197,1070932685710492995)),(124,(c3_238,1070933849129890320)),(154,(c3_249,1070935975390298640)),(95,(c3_238,1070931650642522640)),(110,(c3_197,1070932685710492755)),(125,(c3_238,1070933849128907280)),(155,(c3_249,1070935975389254160))]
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
private def c3_193 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,11),(1,2),(1,6),(1,8),(3,4),(3,5),(3,9),(4,5),(6,7),(7,8),(9,10),(10,11)]
  let t : Plan := sw 2 3 1 (fun | 4 => sw 4 7 2 (fun | 5 => fin3 0x01672 0x039ab 0x13578 | 6 => fin3 0x01872 0x039ab 0x13546 | 8 => fin3 0x01672 0x039ab 0x13548 | _ => .finish []) | 5 => sw 5 7 2 (fun | 4 => fin3 0x01672 0x039ab 0x13478 | 6 => fin3 0x01872 0x039ab 0x13456 | 8 => fin3 0x01672 0x039ab 0x13458 | _ => .finish []) | 9 => sw 4 7 3 (fun | 5 => fin3 0x01673 0x029ab 0x13578 | 6 => fin3 0x01873 0x029ab 0x13546 | 8 => fin3 0x01673 0x029ab 0x13548 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(105,(c3_073,1070866779440689680)),(61,(c3_133,1070814002900447760)),(76,(c3_133,1070831595086426640)),(136,(c3_081,1070900928457224705)),(151,(c3_194,1070919482715943440)),(62,(c3_150,1070814002900447520)),(77,(c3_150,1070831595086426400)),(107,(c3_199,1070866779440689680)),(137,(c3_215,1070901959249375760)),(152,(c3_224,1070919482715943440)),(93,(c3_099,1070846996583089475)),(108,(c3_118,1070864589004014915)),(123,(c3_099,1070882180921623875)),(94,(c3_235,1070849187271422480)),(109,(c3_241,1070866779440689680)),(124,(c3_235,1070884371106640400)),(154,(c3_244,1070919482715943440)),(169,(c3_247,1070935975390360080)),(95,(c3_235,1070849187270439440)),(110,(c3_241,1070866779439706640)),(125,(c3_235,1070884371105657360)),(155,(c3_244,1070919482714960400)),(170,(c3_247,1070935975389377040)),(141,(c3_250,1070901959249375760)),(156,(c3_253,1070919482715943440)),(171,(c3_255,1070935975390360080)),(142,(c3_256,1070901959249375760)),(157,(c3_257,1070919482715943440)),(172,(c3_258,1070935975390360080)),(143,(c3_250,1070901950692995600)),(158,(c3_253,1070919474159563280)),(173,(c3_255,1070935966833979920))]
  ⟨E,close E t (by decide +kernel) 12 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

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
private def c3_259 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,11),(1,2),(1,3),(1,10),(3,4),(3,5),(4,5),(6,7),(6,9),(7,8),(8,9),(10,11)]
  let t : Plan := sw 4 6 3 (fun | 5 => sw 5 0 6 (fun | 1 => sw 5 8 3 (fun | 1 => fin3 0x021ab 0x03876 0x13698 | 7 => fin3 0x021ab 0x03896 0x13675 | 9 => fin3 0x021ab 0x03876 0x13695 | _ => .finish []) | 2 => sw 8 2 1 (fun | 5 => fin3 0x01876 0x031ab 0x35896 | 7 => fin3 0x01896 0x031ab 0x25367 | 9 => fin3 0x01876 0x031ab 0x25369 | _ => .finish []) | 11 => sw 2 8 0 (fun | 1 => fin3 0x01876 0x03698 0x135ba | 7 => fin3 0x01276 0x03698 0x135ba | 9 => fin3 0x01296 0x03678 0x135ba | _ => .finish []) | _ => .finish []) | 7 => sw 2 8 0 (fun | 1 => sw 4 11 5 (fun | 0 => fin3 0x01874 0x03698 0x135ba | 7 => fin3 0x0135b 0x03698 0x187ba | 10 => fin3 0x0135b 0x03698 0x1874a | _ => .finish []) | 7 => sw 4 11 5 (fun | 0 => fin3 0x01274 0x03698 0x135ba | 7 => fin3 0x0127b 0x03698 0x135ba | 10 => fin3 0x0135b 0x03698 0x1274a | _ => .finish []) | 9 => sw 4 10 5 (fun | 1 => fin3 0x01478 0x035ab 0x12963 | 7 => fin3 0x01a53 0x087ab 0x12963 | 11 => fin3 0x01a53 0x0874b 0x12963 | _ => .finish []) | _ => .finish []) | 9 => sw 2 8 0 (fun | 1 => sw 4 11 5 (fun | 0 => fin3 0x01894 0x03678 0x135ba | 9 => fin3 0x0135b 0x03678 0x189ba | 10 => fin3 0x0135b 0x03678 0x1894a | _ => .finish []) | 7 => sw 4 10 5 (fun | 1 => fin3 0x01498 0x035ab 0x12763 | 9 => fin3 0x01a53 0x089ab 0x12763 | 11 => fin3 0x01a53 0x0894b 0x12763 | _ => .finish []) | 9 => sw 4 11 5 (fun | 0 => fin3 0x01294 0x03678 0x135ba | 9 => fin3 0x0129b 0x03678 0x135ba | 10 => fin3 0x0135b 0x03678 0x1294a | _ => .finish []) | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_081,1070849187271422480)),(105,(c3_081,1070866775414157840)),(120,(c3_081,1070884371106640400)),(135,(c3_081,1070901959249375760)),(91,(c3_081,1070848156479271425)),(106,(c3_081,1070865744622006785)),(121,(c3_081,1070883340314489345)),(136,(c3_081,1070900928457224705)),(62,(c3_181,1070814002900447520)),(77,(c3_181,1070831595086426400)),(92,(c3_215,1070849187271422240)),(107,(c3_215,1070866775414157600)),(122,(c3_215,1070884371106640160)),(137,(c3_215,1070901959249375520)),(93,(c3_125,1070848156475917635)),(108,(c3_125,1070865744618652995)),(123,(c3_125,1070883340311135555)),(138,(c3_125,1070900928453870915)),(94,(c3_247,1070848156475917635)),(109,(c3_247,1070865744618652995)),(124,(c3_247,1070883340311135555)),(139,(c3_247,1070900928453870915)),(154,(c3_186,1070909729131544625)),(169,(c3_186,1070927252598112560)),(95,(c3_247,1070848156475917395)),(110,(c3_247,1070865744618652755)),(125,(c3_247,1070883340311135315)),(140,(c3_247,1070900928453870675)),(155,(c3_186,1070909729131483185)),(170,(c3_186,1070927252598051120)),(156,(c3_260,1070919482715943440)),(171,(c3_260,1070935975390360065)),(157,(c3_260,1070919418039775760)),(172,(c3_260,1070935910714192385)),(158,(c3_260,1070919474159563280)),(173,(c3_260,1070935966833979905)),(159,(c3_260,1070919409483395600)),(174,(c3_260,1070935902157812225))]
  ⟨E,close E t (by decide +kernel) 12 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_263 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,10),(1,2),(1,6),(1,10),(3,4),(3,5),(3,6),(4,5),(6,7),(6,9),(7,8),(8,9)]
  let t : Plan := sw 4 8 3 (fun | 5 => sw 1 7 8 (fun | 0 => fin3 0x02167 0x0381a 0x35896 | 2 => fin3 0x01672 0x0381a 0x35896 | 10 => fin3 0x0167a 0x02183 0x35896 | _ => .finish []) | 7 => sw 9 1 8 (fun | 0 => fin3 0x02169 0x0381a 0x35476 | 2 => fin3 0x01692 0x0381a 0x35476 | 10 => fin3 0x0169a 0x02183 0x35476 | _ => .finish []) | 9 => sw 7 1 8 (fun | 0 => fin3 0x02167 0x0381a 0x35496 | 2 => fin3 0x01672 0x0381a 0x35496 | 10 => fin3 0x0167a 0x02183 0x35496 | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(105,(c3_076,1070932613169165840)),(120,(c3_096,1070933849129890320)),(135,(c3_076,1070934803602486800)),(61,(c3_145,1070929112605001235)),(76,(c3_145,1070930143397152275)),(121,(c3_198,1070933849129890320)),(62,(c3_187,1070929451621364000)),(77,(c3_187,1070930551132926240)),(107,(c3_230,1070932746111824160)),(122,(c3_233,1070933849129890080)),(137,(c3_230,1070934944598208800)),(123,(c3_124,1070933849126536515)),(109,(c3_245,1070932746108470595)),(124,(c3_246,1070933849126536515)),(139,(c3_245,1070934944594855235)),(154,(c3_187,1070935498935316800)),(110,(c3_245,1070932746108470355)),(125,(c3_246,1070933849126536275)),(140,(c3_245,1070934944594854995)),(155,(c3_187,1070935498935251280)),(157,(c3_230,1070935494890893680)),(158,(c3_233,1070935498397331840)),(159,(c3_230,1070935494354022800))]
  ⟨E,close E t (by decide +kernel) 11 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_262 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,11),(1,2),(1,10),(1,11),(3,4),(3,5),(3,10),(4,5),(6,7),(6,9),(7,8),(8,9)]
  let t : Plan := sw 1 3 2 (fun | 4 => sw 2 6 0 (fun | 3 => sw 11 8 0 (fun | 1 => fin3 0x01876 0x03698 0x1453a | 7 => fin3 0x01b76 0x03698 0x1453a | 9 => fin3 0x01b96 0x03678 0x1453a | _ => .finish []) | 7 => sw 7 11 0 (fun | 1 => fin3 0x01453 0x06987 0x1723a | 2 => fin3 0x01453 0x06987 0x1a32b | 8 => sw 2 8 7 (fun | 3 => fin3 0x01453 0x06987 0x1a38b | 9 => fin3 0x01b87 0x03296 0x1453a | 11 => fin3 0x01453 0x06987 0x1a32b | _ => .finish []) | _ => .finish []) | 9 => sw 9 11 0 (fun | 1 => fin3 0x01453 0x06789 0x1923a | 2 => fin3 0x01453 0x06789 0x1a32b | 8 => sw 2 8 9 (fun | 3 => fin3 0x01453 0x06789 0x1a38b | 7 => fin3 0x01b89 0x03276 0x1453a | 11 => fin3 0x01453 0x06789 0x1a32b | _ => .finish []) | _ => .finish []) | _ => .finish []) | 5 => sw 2 6 0 (fun | 3 => sw 11 8 0 (fun | 1 => fin3 0x01876 0x03698 0x1543a | 7 => fin3 0x01b76 0x03698 0x1543a | 9 => fin3 0x01b96 0x03678 0x1543a | _ => .finish []) | 7 => sw 7 11 0 (fun | 1 => fin3 0x01543 0x06987 0x1723a | 2 => fin3 0x01543 0x06987 0x1a32b | 8 => sw 2 8 7 (fun | 3 => fin3 0x01543 0x06987 0x1a38b | 9 => fin3 0x01b87 0x03296 0x1543a | 11 => fin3 0x01543 0x06987 0x1a32b | _ => .finish []) | _ => .finish []) | 9 => sw 9 11 0 (fun | 1 => fin3 0x01543 0x06789 0x1923a | 2 => fin3 0x01543 0x06789 0x1a32b | 8 => sw 2 8 9 (fun | 3 => fin3 0x01543 0x06789 0x1a38b | 7 => fin3 0x01b89 0x03276 0x1543a | 11 => fin3 0x01543 0x06789 0x1a32b | _ => .finish []) | _ => .finish []) | _ => .finish []) | 11 => sw 4 6 3 (fun | 5 => sw 2 8 3 (fun | 0 => fin3 0x01a3b 0x03678 0x35698 | 7 => fin3 0x01a3b 0x02763 0x35698 | 9 => fin3 0x01a3b 0x02963 0x35678 | _ => .finish []) | 7 => sw 7 2 3 (fun | 0 => fin3 0x01a3b 0x03547 0x36987 | 4 => fin3 0x01a3b 0x02453 0x36987 | 8 => sw 4 8 2 (fun | 5 => fin3 0x01a3b 0x02473 0x35896 | 7 => fin3 0x01a3b 0x02453 0x36987 | 9 => fin3 0x01a3b 0x02453 0x36947 | _ => .finish []) | _ => .finish []) | 9 => sw 8 2 3 (fun | 0 => fin3 0x01a3b 0x03678 0x35498 | 7 => fin3 0x01a3b 0x02763 0x35498 | 9 => sw 7 9 2 (fun | 4 => fin3 0x01a3b 0x02763 0x35478 | 6 => fin3 0x01a3b 0x02783 0x35496 | 8 => fin3 0x01a3b 0x02763 0x35498 | _ => .finish []) | _ => .finish []) | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_091,1070849187271422480)),(105,(c3_091,1070866775414157840)),(120,(c3_091,1070884371106640400)),(135,(c3_091,1070901959249375760)),(61,(c3_144,1070814002900447760)),(76,(c3_144,1070831595086426640)),(91,(c3_194,1070849187271422480)),(106,(c3_194,1070866775414157840)),(121,(c3_194,1070884371106640400)),(136,(c3_194,1070901959249375760)),(62,(c3_186,1070814002900447520)),(77,(c3_186,1070831595086426400)),(92,(c3_224,1070849187271422240)),(107,(c3_224,1070866775414157600)),(122,(c3_224,1070884371106640160)),(137,(c3_224,1070901959249375520)),(93,(c3_123,1070848156475917635)),(108,(c3_123,1070865744618652995)),(123,(c3_123,1070883340311135555)),(138,(c3_123,1070900928453870915)),(94,(c3_244,1070848156475917635)),(109,(c3_244,1070865744618652995)),(124,(c3_244,1070883340311135555)),(139,(c3_244,1070900928453870915)),(169,(c3_186,1070927252598108480)),(95,(c3_244,1070848156475917395)),(110,(c3_244,1070865744618652755)),(125,(c3_244,1070883340311135315)),(140,(c3_244,1070900928453870675)),(170,(c3_186,1070927252598042960)),(156,(c3_263,1070919482715943440)),(171,(c3_224,1070927252596994400)),(157,(c3_263,1070919418039775760)),(172,(c3_224,1070927248553685360)),(158,(c3_263,1070919474159563280)),(173,(c3_224,1070927252060123520)),(159,(c3_263,1070919409483395600)),(174,(c3_224,1070927248016814480))]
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
private def c3_268 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,11),(1,2),(3,4),(3,5),(3,10),(4,5),(6,7),(6,9),(6,10),(6,11),(7,8),(8,9)]
  let t : Plan := sw 1 8 0 (fun | 2 => sw 4 7 8 (fun | 3 => sw 3 2 7 (fun | 5 => fin3 0x02548 0x03a6b 0x27698 | 8 => fin3 0x0276b 0x03548 0x3896a | 10 => fin3 0x0276b 0x03548 0x2896a | _ => .finish []) | 5 => fin3 0x02843 0x0896b 0x3576a | 6 => fin3 0x02843 0x0896b 0x3546a | _ => .finish []) | 7 => sw 4 1 3 (fun | 2 => fin3 0x02453 0x0896b 0x13a67 | 5 => fin3 0x02153 0x0896b 0x13a67 | 7 => sw 2 7 0 (fun | 1 => fin3 0x03547 0x0896b 0x13a67 | 4 => fin3 0x03a67 0x0896b 0x12453 | 6 => fin3 0x03547 0x0896b 0x126a3 | _ => .finish []) | _ => .finish []) | 9 => sw 4 1 3 (fun | 2 => fin3 0x02453 0x0876b 0x13a69 | 5 => fin3 0x02153 0x0876b 0x13a69 | 9 => sw 2 9 0 (fun | 1 => fin3 0x03549 0x0876b 0x13a69 | 4 => fin3 0x03a69 0x0876b 0x12453 | 6 => fin3 0x03549 0x0876b 0x126a3 | _ => .finish []) | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(105,(c3_128,1070866775414157840)),(120,(c3_130,1070884371106640400)),(135,(c3_128,1070901959249375760)),(61,(c3_192,1070814002900447760)),(76,(c3_192,1070831595086426640)),(91,(c3_194,1070849187271422480)),(106,(c3_253,1070866775414157840)),(121,(c3_257,1070884371106640400)),(136,(c3_253,1070901959249375760)),(151,(c3_260,1070919482715943440)),(62,(c3_192,1070814002900447520)),(77,(c3_192,1070831595086426400)),(92,(c3_194,1070849187271422240)),(107,(c3_253,1070866775414157600)),(122,(c3_257,1070884371106640160)),(137,(c3_253,1070901959249375520)),(152,(c3_260,1070919482715943200)),(108,(c3_128,1070865744618652995)),(123,(c3_130,1070883340311135555)),(138,(c3_128,1070900928453870915)),(94,(c3_194,1070848156475917635)),(109,(c3_253,1070865744618652995)),(124,(c3_257,1070883340311135555)),(139,(c3_253,1070900928453870915)),(169,(c3_260,1070935975387006275)),(95,(c3_194,1070848156475917395)),(110,(c3_253,1070865744618652755)),(125,(c3_257,1070883340311135315)),(140,(c3_253,1070900928453870675)),(170,(c3_260,1070935975387006035)),(158,(c3_266,1070919474159563280)),(173,(c3_266,1070935966830626115))]
  ⟨E,close E t (by decide +kernel) 12 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private def c3_000 : Cert 3 :=
  let E : Pairs := [(0,1),(0,2),(0,3),(0,12),(1,2),(3,4),(3,5),(3,10),(4,5),(6,7),(6,9),(7,8),(8,9),(10,11),(11,12)]
  let t : Plan := sw 1 6 0 (fun | 2 => sw 2 3 6 (fun | 4 => sw 4 8 2 (fun | 5 => fin3 0x02876 0x03abc 0x35896 | 7 => fin3 0x02896 0x03abc 0x35476 | 9 => fin3 0x02876 0x03abc 0x35496 | _ => .finish []) | 5 => sw 5 8 2 (fun | 4 => fin3 0x02876 0x03abc 0x34896 | 7 => fin3 0x02896 0x03abc 0x34576 | 9 => fin3 0x02876 0x03abc 0x34596 | _ => .finish []) | 10 => sw 4 8 3 (fun | 5 => fin3 0x02abc 0x03876 0x35896 | 7 => fin3 0x02abc 0x03896 0x35476 | 9 => fin3 0x02abc 0x03876 0x35496 | _ => .finish []) | _ => .finish []) | 7 => sw 1 10 2 (fun | 3 => sw 4 9 5 (fun | 3 => fin3 0x02abc 0x03596 0x13987 | 6 => sw 8 6 7 (fun | 0 => fin3 0x02abc 0x03598 0x13467 | 4 => fin3 0x02abc 0x03176 0x34895 | 9 => fin3 0x02abc 0x03176 0x34695 | _ => .finish []) | 8 => fin3 0x02abc 0x03596 0x13487 | _ => .finish []) | 7 => sw 4 8 3 (fun | 5 => fin3 0x02abc 0x03896 0x3587a | 7 => fin3 0x02abc 0x03896 0x3547a | 9 => sw 7 9 8 (fun | 4 => fin3 0x02abc 0x03896 0x3547a | 6 => fin3 0x02a76 0x03abc 0x35498 | 10 => fin3 0x02a96 0x03abc 0x35498 | _ => .finish []) | _ => .finish []) | 11 => sw 7 2 8 (fun | 0 => sw 4 9 5 (fun | 3 => fin3 0x03596 0x071bc 0x2893a | 6 => sw 8 6 9 (fun | 0 => fin3 0x03a28 0x071bc 0x34695 | 2 => fin3 0x03596 0x071bc 0x2643a | 4 => fin3 0x03596 0x071bc 0x2843a | _ => .finish []) | 8 => fin3 0x03596 0x071bc 0x2843a | _ => .finish []) | 1 => sw 4 11 3 (fun | 1 => sw 1 12 2 (fun | 0 => fin3 0x01453 0x02896 0x2a3bc | 4 => fin3 0x02896 0x0354c 0x2a3bc | 11 => fin3 0x02896 0x03a2c 0x1453b | _ => .finish []) | 5 => fin3 0x02896 0x035bc 0x12a3b | 12 => fin3 0x02896 0x0354c 0x12a3b | _ => .finish []) | 10 => sw 4 11 5 (fun | 1 => fin3 0x02896 0x035bc 0x143a7 | 3 => fin3 0x02896 0x035bc 0x17a3b | 12 => sw 1 12 11 (fun | 0 => fin3 0x017a3 0x02896 0x34cb5 | 4 => fin3 0x02896 0x035bc 0x143a7 | 7 => fin3 0x02896 0x035bc 0x34c7a | _ => .finish []) | _ => .finish []) | _ => .finish []) | _ => .finish []) | 9 => sw 1 10 2 (fun | 3 => sw 4 7 5 (fun | 3 => fin3 0x02abc 0x03576 0x13789 | 6 => sw 8 6 9 (fun | 0 => fin3 0x02abc 0x03578 0x13469 | 4 => fin3 0x02abc 0x03196 0x34875 | 7 => fin3 0x02abc 0x03196 0x34675 | _ => .finish []) | 8 => fin3 0x02abc 0x03576 0x13489 | _ => .finish []) | 9 => sw 4 8 3 (fun | 5 => fin3 0x02abc 0x03876 0x3589a | 7 => sw 9 7 8 (fun | 4 => fin3 0x02abc 0x03876 0x3549a | 6 => fin3 0x02a96 0x03abc 0x35478 | 10 => fin3 0x02a76 0x03abc 0x35478 | _ => .finish []) | 9 => fin3 0x02abc 0x03876 0x3549a | _ => .finish []) | 11 => sw 9 2 8 (fun | 0 => sw 4 7 5 (fun | 3 => fin3 0x03576 0x091bc 0x2873a | 6 => sw 8 6 7 (fun | 0 => fin3 0x03a28 0x091bc 0x34675 | 2 => fin3 0x03576 0x091bc 0x2643a | 4 => fin3 0x03576 0x091bc 0x2843a | _ => .finish []) | 8 => fin3 0x03576 0x091bc 0x2843a | _ => .finish []) | 1 => sw 4 11 3 (fun | 1 => sw 1 12 2 (fun | 0 => fin3 0x01453 0x02876 0x2a3bc | 4 => fin3 0x02876 0x0354c 0x2a3bc | 11 => fin3 0x02876 0x03a2c 0x1453b | _ => .finish []) | 5 => fin3 0x02876 0x035bc 0x12a3b | 12 => fin3 0x02876 0x0354c 0x12a3b | _ => .finish []) | 10 => sw 4 11 5 (fun | 1 => fin3 0x02876 0x035bc 0x143a9 | 3 => fin3 0x02876 0x035bc 0x19a3b | 12 => sw 1 12 11 (fun | 0 => fin3 0x019a3 0x02876 0x34cb5 | 4 => fin3 0x02876 0x035bc 0x143a9 | 9 => fin3 0x02876 0x035bc 0x34c9a | _ => .finish []) | _ => .finish []) | _ => .finish []) | _ => .finish []) | _ => .finish [])
  let rows : List (ℕ × (Cert 3 × ℕ)) := [(90,(c3_001,1069265890527425040)),(105,(c3_001,1069547361460826640)),(120,(c3_001,1069828839943975440)),(135,(c3_001,1070110310877377040)),(61,(c3_132,1068702940575117840)),(76,(c3_132,1068984415551762960)),(91,(c3_193,1069265890527425040)),(106,(c3_193,1069547361460826640)),(121,(c3_193,1069828839943975440)),(136,(c3_193,1070110310877377040)),(151,(c3_259,1070391717134610960)),(166,(c3_262,1070672092599693840)),(62,(c3_132,1068702940575117600)),(77,(c3_132,1068984415551762720)),(92,(c3_193,1069265890527424800)),(107,(c3_193,1069547361460826400)),(122,(c3_193,1069828839943975200)),(137,(c3_193,1070110310877376800)),(152,(c3_259,1070391717134610720)),(167,(c3_262,1070672092599693600)),(93,(c3_001,1069230843590935875)),(108,(c3_001,1069512314524337475)),(123,(c3_001,1069793793007486275)),(138,(c3_001,1070075263940887875)),(94,(c3_193,1069230843590935875)),(109,(c3_193,1069512314524337475)),(124,(c3_193,1069793793007486275)),(139,(c3_193,1070075263940887875)),(169,(c3_262,1070639107247506755)),(184,(c3_259,1070919482712589635)),(95,(c3_193,1069230843590935635)),(110,(c3_193,1069512314524337235)),(125,(c3_193,1069793793007486035)),(140,(c3_193,1070075263940887635)),(170,(c3_262,1070639107247506515)),(185,(c3_259,1070919482712589395)),(156,(c3_264,1070391717134610960)),(171,(c3_268,1070672092599693840)),(186,(c3_264,1070919482712589635)),(157,(c3_264,1070391652458443280)),(172,(c3_268,1070672027923526160)),(187,(c3_264,1070919418036421955)),(158,(c3_264,1070391708578230800)),(173,(c3_268,1070672084043313680)),(188,(c3_264,1070919474156209475)),(159,(c3_264,1070391643902063120)),(174,(c3_268,1070672019367146000)),(189,(c3_264,1070919409480041795))]
  ⟨E,close E t (by decide +kernel) 13 (by decide) (by decide) (fun i => rows.lookup i) (by decide +kernel)⟩

end BHP.FiveGame.Packed
open BHP.FiveGame.Packed

open SimpleGraph AlspachConjecture
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H4_R1_H4_R1_H1_R1.H3 := c3_000.property
