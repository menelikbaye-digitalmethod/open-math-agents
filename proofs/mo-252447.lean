import OMAStatements.S_mo_252447
import Mathlib

/-!
# A treewidth-two obstruction to covering by two bounded-pathwidth graphs

Source: https://mathoverflow.net/questions/252447

For each proposed bag-size bound, construct a tree of triangle bags. Each
of the two edges incident to a bag's newest vertex gets many child bags
formed by adjoining a fresh common neighbor.

A path decomposition assigns each vertex a nonempty interval of bag
indices. At most the bag-size bound many intervals can contain any given
index. Among the fresh common neighbors of an edge, one avoids both
endpoints of both older intervals in each path decomposition. Every
intersection with an older interval is then strict containment.

On an ordered edge with containment in both decompositions, replace the
edge by the one from its newer vertex to this neighbor. On an edge with
containment only in the first decomposition, keep the older vertex if
the neighbor lies inside the newer vertex's second interval. The
containment rank of the newer vertex in the second decomposition
increases. Otherwise keep the newer vertex, which increases the older
vertex's rank in the first decomposition. The second-only case is
symmetric. These transitions strictly increase a bounded score, while
the tree of bags supplies more transitions than that bound.
-/

namespace OMA.P_mo_252447
open OMA.S_mo_252447

private structure Span where
  lo : ℕ
  hi : ℕ
  ordered : lo ≤ hi

private abbrev Span.Has (s : Span) (i : ℕ) : Prop := s.lo ≤ i ∧ i ≤ s.hi

private abbrev Span.Inside (outer inner : Span) : Prop :=
  outer.lo < inner.lo ∧ inner.hi < outer.hi

private abbrev Span.Apart (a b : Span) : Prop := a.hi < b.lo ∨ b.hi < a.lo

private structure Track (V : Type) [Fintype V] (d : ℕ) where
  span : V → Span
  width : ∀ i, (Finset.univ.filter fun v => (span v).Has i).card ≤ d

private theorem trackOfPath {V : Type} [Fintype V] (G : SimpleGraph V) (w : ℕ)
    (h : HasPathDecomp G w) :
    ∃ A : Track V (w + 1), ∀ u v, G.Adj u v → ¬ (A.span u).Apart (A.span v) := by
  classical
  obtain ⟨n, bags, cover, edges, interval, size⟩ := h
  let visits : V → Finset (Fin n) := fun v => Finset.univ.filter fun i => v ∈ bags i
  have nonempty (v : V) : (visits v).Nonempty := by
    obtain ⟨i, hi⟩ := cover v
    exact ⟨i, by simp [visits, hi]⟩
  let first (v : V) : Fin n := (visits v).min' (nonempty v)
  let last (v : V) : Fin n := (visits v).max' (nonempty v)
  have fir (v : V) : v ∈ bags (first v) := by
    simpa [visits, first] using Finset.min'_mem (visits v) (nonempty v)
  have las (v : V) : v ∈ bags (last v) := by
    simpa [visits, last] using Finset.max'_mem (visits v) (nonempty v)
  have equiv (v : V) (i : Fin n) :
      v ∈ bags i ↔ first v ≤ i ∧ i ≤ last v := by
    constructor
    · intro hv
      have hi : i ∈ visits v := by simp [visits, hv]
      exact ⟨Finset.min'_le _ _ hi, Finset.le_max' _ _ hi⟩
    · exact fun hi => interval v _ _ _ hi.1 hi.2 (fir v) (las v)
  let span (v : V) : Span := ⟨first v, last v, ((equiv v (last v)).mp (las v)).1⟩
  refine ⟨⟨span, ?_⟩, ?_⟩
  · intro i
    by_cases hi : i < n
    · refine (Finset.card_le_card ?_).trans (size ⟨i, hi⟩)
      intro v hv
      have hm := (Finset.mem_filter.mp hv).2
      exact (equiv v ⟨i, hi⟩).mpr hm
    · have hz : (Finset.univ.filter fun v : V => (span v).Has i) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v hv
        have hb := (Finset.mem_filter.mp hv).2.2
        change i ≤ (last v).val at hb
        have := (last v).isLt
        omega
      simp [hz]
  · intro u v huv hap
    obtain ⟨i, hu, hv⟩ := edges u v huv
    have hu' : (span u).Has i := (equiv u i).mp hu
    have hv' : (span v).Has i := (equiv v i).mp hv
    dsimp [Span.Apart, Span.Has] at hap hu' hv'
    omega

-- Count all intervals containing the given interval, including itself.
private abbrev Track.rank {V : Type} [Fintype V] {d : ℕ} (A : Track V d) (v : V) : ℕ :=
  (Finset.univ.filter fun u =>
    (A.span u).lo ≤ (A.span v).lo ∧ (A.span v).hi ≤ (A.span u).hi).card

private theorem Track.rank_le {V : Type} [Fintype V] {d : ℕ} (A : Track V d) (v : V) :
    A.rank v ≤ d := by
  apply le_trans (Finset.card_le_card _) (A.width (A.span v).lo)
  intro u hu
  have h := (Finset.mem_filter.mp hu).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, (A.span v).ordered.trans h.2⟩

private theorem Track.rank_lt {V : Type} [Fintype V] {d : ℕ} (A : Track V d)
    {u v : V} (h : (A.span u).Inside (A.span v)) :
    A.rank u < A.rank v := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'.1.trans h.1.le, h.2.le.trans hx'.2⟩
  · intro heq
    have hmem : v ∈ (Finset.univ.filter fun x =>
        (A.span x).lo ≤ (A.span v).lo ∧ (A.span v).hi ≤ (A.span x).hi) := by simp
    rw [← heq] at hmem
    exact (not_le_of_gt h.1) (Finset.mem_filter.mp hmem).2.1

private theorem inside_or_apart (a b : Span) (hl : ¬ b.Has a.lo) (hr : ¬ b.Has a.hi) :
    a.Inside b ∨ a.Apart b := by
  have := a.ordered
  have := b.ordered
  dsimp [Span.Has, Span.Inside, Span.Apart] at *
  omega

private abbrev Ready {V : Type} [Fintype V] {d : ℕ} (A B : Track V d) (u v : V) : Prop :=
  ((A.span u).Inside (A.span v) ∨ (A.span u).Apart (A.span v)) ∧
  ((B.span u).Inside (B.span v) ∨ (B.span u).Apart (B.span v)) ∧
  ((A.span u).Inside (A.span v) ∨ (B.span u).Inside (B.span v))

-- Containment in exactly one decomposition takes priority, then ranks are compared lexicographically.
private def score {V : Type} [Fintype V] {d : ℕ} (A B : Track V d) (u v : V) : ℕ :=
  if (A.span u).Inside (A.span v) then
    if (B.span u).Inside (B.span v) then A.rank u
    else d + 1 + A.rank u * (d + 1) + B.rank v
  else d + 1 + B.rank u * (d + 1) + A.rank v

private theorem score_le {V : Type} [Fintype V] {d : ℕ} (A B : Track V d) (u v : V) :
    score A B u v ≤ d + 1 + d * (d + 1) + d := by
  unfold score
  split
  · split
    · have := A.rank_le u
      omega
    · exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ (A.rank_le u)) _)
        (B.rank_le v)
  · exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ (B.rank_le u)) _)
      (A.rank_le v)

private theorem advance {V : Type} [Fintype V] {d : ℕ} (A B : Track V d) {u v x : V}
    (huv : Ready A B u v) (hux : Ready A B u x) (hvx : Ready A B v x) :
    (Ready A B u x ∧ score A B u v < score A B u x) ∨
    (Ready A B v x ∧ score A B u v < score A B v x) := by
  rcases huv with ⟨hA | hA, hB | hB, hsome⟩
  · right
    refine ⟨hvx, ?_⟩
    have hu := A.rank_le u
    have hlt := A.rank_lt hA
    unfold score
    rw [if_pos hA, if_pos hB]
    split
    · split <;> omega
    · omega
  · have hnB : ¬ (B.span u).Inside (B.span v) := by
      have := (B.span u).ordered
      have := (B.span v).ordered
      dsimp [Span.Inside, Span.Apart] at *
      omega
    by_cases hxB : (B.span v).Inside (B.span x)
    · have hn := show ¬ (B.span u).Inside (B.span x) from by
        have := (B.span x).ordered
        dsimp [Span.Inside, Span.Apart] at *
        omega
      have hxA := hux.2.2.resolve_right hn
      left
      refine ⟨hux, ?_⟩
      have hlt := B.rank_lt hxB
      simp only [score, if_pos hA, if_neg hnB, if_pos hxA, if_neg hn]
      omega
    · have hxA := hvx.2.2.resolve_right hxB
      right
      refine ⟨hvx, ?_⟩
      have hlt := Nat.mul_le_mul_right (d + 1) (A.rank_lt hA)
      have hb := B.rank_le v
      simp only [score, if_pos hA, if_neg hnB, if_pos hxA, if_neg hxB]
      rw [Nat.succ_mul] at hlt
      omega
  · have hnA : ¬ (A.span u).Inside (A.span v) := by
      have := (A.span u).ordered
      have := (A.span v).ordered
      dsimp [Span.Inside, Span.Apart] at *
      omega
    by_cases hxA : (A.span v).Inside (A.span x)
    · have hn := show ¬ (A.span u).Inside (A.span x) from by
        have := (A.span x).ordered
        dsimp [Span.Inside, Span.Apart] at *
        omega
      left
      refine ⟨hux, ?_⟩
      have hlt := A.rank_lt hxA
      simp only [score, if_neg hnA, if_neg hn]
      omega
    · have hxB := hvx.2.2.resolve_left hxA
      right
      refine ⟨hvx, ?_⟩
      have hlt := Nat.mul_le_mul_right (d + 1) (B.rank_lt hB)
      have ha := A.rank_le v
      simp only [score, if_neg hnA, if_neg hxA]
      rw [Nat.succ_mul] at hlt
      omega
  · exfalso
    have := (A.span u).ordered
    have := (A.span v).ordered
    have := (B.span u).ordered
    have := (B.span v).ordered
    dsimp [Span.Inside, Span.Apart] at *
    omega

end OMA.P_mo_252447

namespace OMA.P_mo_252447
open OMA.S_mo_252447

-- Lists record a path from a node back to the root of the bag tree.
private abbrev Node (B N : ℕ) := {l : List (Bool × Fin B) // l.length ≤ N}

private instance (B N : ℕ) : Finite (Node B N) :=
  Finite.of_injective (fun (t : Node B N) (i : Fin (N + 1)) => t.val[i.val]?) (by
    intro u v h
    apply Subtype.ext
    apply List.ext_getElem?
    intro i
    by_cases hi : i < N + 1
    · exact congrFun h ⟨i, hi⟩
    · have hu := u.property
      have hv := v.property
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)])

private noncomputable instance (B N : ℕ) : Fintype (Node B N) := Fintype.ofFinite _

private def root {B N : ℕ} : Node B N := ⟨[], Nat.zero_le _⟩

private def parent {B N : ℕ} (t : Node B N) : Node B N :=
  ⟨t.val.tail, by
    have ht := t.property
    cases he : t.val <;> simp_all
    omega⟩

private def child {B N : ℕ} (t : Node B N) (h : t.val.length < N) (b : Bool) (i : Fin B) :
    Node B N :=
  ⟨(b, i) :: t.val, by simpa using h⟩

private theorem parent_shorter {B N : ℕ} {t : Node B N} (h : t ≠ root) :
    (parent t).val.length < t.val.length := by
  rcases t with ⟨l, hl⟩
  cases l with
  | nil => exact (h rfl).elim
  | cons a l => simp [parent]

private def bagTree (B N : ℕ) : SimpleGraph (Node B N) :=
  SimpleGraph.fromRel fun t u => t ≠ root ∧ parent t = u

private theorem parent_adj {B N : ℕ} {t : Node B N} (h : t ≠ root) :
    (bagTree B N).Adj t (parent t) := by
  apply (SimpleGraph.fromRel_adj _ _ _).mpr
  refine ⟨?_, Or.inl ⟨h, rfl⟩⟩
  exact fun he => (parent_shorter h).ne (congrArg (fun t : Node B N => t.val.length) he).symm

private theorem bagTree_tree (B N : ℕ) : (bagTree B N).IsTree := by
  classical
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  constructor
  · apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨root, fun t => ?_⟩
    have reach (n : ℕ) (u : Node B N) (hu : u.val.length = n) :
        (bagTree B N).Reachable root u := by
      induction n using Nat.strong_induction_on generalizing u with
      | h n ih =>
        by_cases hr : u = root
        · subst u
          exact SimpleGraph.Reachable.rfl
        · exact (ih _ (hu ▸ parent_shorter hr) _ rfl).trans (parent_adj hr).symm.reachable
    exact reach _ t rfl
  · let toEdge (u : {t : Node B N // t ≠ root}) : (bagTree B N).edgeSet :=
      ⟨s(u.val, parent u.val), (SimpleGraph.mem_edgeSet (G := bagTree B N)).mpr (parent_adj u.property)⟩
    have hinj : Function.Injective toEdge := by
      intro u v h
      have hpair : s(u.val, parent u.val) = s(v.val, parent v.val) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp hpair with ⟨h, _⟩ | ⟨h₁, h₂⟩
      · exact Subtype.ext h
      · have hlt₁ := parent_shorter u.property
        have hlt₂ := parent_shorter v.property
        rw [h₂] at hlt₁
        rw [← h₁] at hlt₂
        exact (lt_asymm hlt₁ hlt₂).elim
    have hsurj : Function.Surjective toEdge := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | h u v =>
        rw [SimpleGraph.mem_edgeSet, bagTree, SimpleGraph.fromRel_adj] at he
        rcases he.2 with ⟨hne, h⟩ | ⟨hne, h⟩
        · exact ⟨⟨u, hne⟩, Subtype.ext (by simp [toEdge, h])⟩
        · exact ⟨⟨v, hne⟩, Subtype.ext (by simp [toEdge, h, Sym2.eq_swap])⟩
    rw [← Nat.card_congr (Equiv.ofBijective toEdge ⟨hinj, hsurj⟩)]
    have hc := Nat.card_congr (Equiv.optionSubtypeNe (root : Node B N))
    simpa [Nat.card_eq_fintype_card] using hc

private abbrev Vertex (B N : ℕ) := Bool ⊕ Node B N

-- Keep one older vertex and the parent bag's newest vertex.
private def pairAt {B N : ℕ} (l : List (Bool × Fin B)) (hl : l.length ≤ N) :
    Vertex B N × Vertex B N :=
  match l with
  | [] => (.inl false, .inl true)
  | (b, _) :: l =>
      let ht : l.length ≤ N := by simp at hl; omega
      let p := pairAt l ht
      (if b then p.2 else p.1, .inr ⟨l, ht⟩)

private def older {B N : ℕ} (t : Node B N) (b : Bool) : Vertex B N :=
  let p := pairAt t.val t.property
  if b then p.2 else p.1

private def bag {B N : ℕ} (t : Node B N) : Finset (Vertex B N) :=
  {older t false, older t true, Sum.inr t}

private theorem older_child {B N : ℕ} (t : Node B N) (h : t.val.length < N)
    (b : Bool) (i : Fin B) :
    older (child t h b i) false = older t b ∧
    older (child t h b i) true = Sum.inr t := by
  constructor <;> rfl

private theorem mem_parent {B N : ℕ} {t : Node B N} {v : Vertex B N} (ht : t ≠ root)
    (hm : v ∈ bag t) (hne : v ≠ Sum.inr t) : v ∈ bag (parent t) := by
  rcases t with ⟨l, hl⟩
  cases l with
  | nil => exact (ht rfl).elim
  | cons a l =>
    rcases a with ⟨b, i⟩
    cases b <;>
      simp_all [bag, older, pairAt, parent, Finset.mem_insert, Finset.mem_singleton]
    aesop

private def birth {B N : ℕ} : Vertex B N → Node B N
  | .inl _ => root
  | .inr t => t

private theorem mem_birth {B N : ℕ} (v : Vertex B N) : v ∈ bag (birth v) := by
  cases v with
  | inl b => cases b <;> simp [bag, birth, older, root, pairAt]
  | inr t => simp [bag, birth]

private theorem predecessor {B N : ℕ} {t : Node B N} {v : Vertex B N}
    (hv : v ∈ bag t) (ht : t ≠ birth v) : t ≠ root ∧ v ∈ bag (parent t) := by
  have htr : t ≠ root := by
    intro he
    subst t
    simp [bag, older, root, pairAt] at hv
    rcases hv with hv | hv | hv <;> exact ht (by simp [hv, birth, root])
  refine ⟨htr, mem_parent htr hv ?_⟩
  intro h
  exact ht (by simp [h, birth])

private def counterGraph (B N : ℕ) : SimpleGraph (Vertex B N) :=
  SimpleGraph.fromRel fun u v => ∃ t : Node B N, u ∈ bag t ∧ v ∈ bag t

private theorem adj_of_bag {B N : ℕ} {t : Node B N} {u v : Vertex B N}
    (hu : u ∈ bag t) (hv : v ∈ bag t) (hne : u ≠ v) : (counterGraph B N).Adj u v :=
  (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne, Or.inl ⟨t, hu, hv⟩⟩

private theorem treeDecomp (B N : ℕ) : HasTreeDecomp (counterGraph B N) 2 := by
  classical
  let e := (Fintype.equivFin (Node B N)).symm
  let T := (bagTree B N).comap e
  refine ⟨Fintype.card (Node B N), T, fun i => bag (e i), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (bagTree_tree B N).isAcyclic.of_comap e.toEmbedding
  · exact (SimpleGraph.Iso.comap e _).connected_iff.mpr (bagTree_tree B N).connected
  · intro v
    exact ⟨e.symm (birth v), by simpa using mem_birth v⟩
  · intro u v h
    rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with ⟨t, hu, hv⟩ | ⟨t, hv, hu⟩
    all_goals exact ⟨e.symm t, by simpa using hu, by simpa using hv⟩
  · intro v
    let S : Set (Fin (Fintype.card (Node B N))) := {i | v ∈ bag (e i)}
    let lift (t : Node B N) (h : v ∈ bag t) : S :=
      ⟨e.symm t, by simpa [S] using h⟩
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨lift (birth v) (mem_birth v), ?_⟩
    have reach (n : ℕ) (t : Node B N) (ht : t.val.length = n) (hv : v ∈ bag t) :
        (T.induce S).Reachable (lift (birth v) (mem_birth v)) (lift t hv) := by
      induction n using Nat.strong_induction_on generalizing t with
      | h n ih =>
        by_cases hm : t = birth v
        · subst t
          exact SimpleGraph.Reachable.rfl
        · obtain ⟨htr, hp⟩ := predecessor hv hm
          have ha : (T.induce S).Adj (lift (parent t) hp) (lift t hv) := by
            change (bagTree B N).Adj (e (e.symm (parent t))) (e (e.symm t))
            simpa using (parent_adj htr).symm
          exact (ih _ (ht ▸ parent_shorter htr) _ rfl hp).trans ha.reachable
    intro i
    have h : v ∈ bag (e i.val) := i.property
    have he : lift (e i.val) h = i := Subtype.ext (e.symm_apply_apply i.val)
    rw [← he]
    exact reach _ _ rfl h
  · intro i
    unfold bag
    exact (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))

end OMA.P_mo_252447

namespace OMA.P_mo_252447
open OMA.S_mo_252447

private abbrev Track.Avoids {V : Type} [Fintype V] {d : ℕ} (A : Track V d) (u x : V) : Prop :=
  ¬ (A.span x).Has (A.span u).lo ∧ ¬ (A.span x).Has (A.span u).hi

private theorem Track.ne_of_avoids {V : Type} [Fintype V] {d : ℕ} (A : Track V d) {u x : V}
    (h : A.Avoids u x) : u ≠ x := by
  rintro rfl
  exact h.1 ⟨le_rfl, (A.span u).ordered⟩

private def Track.endpoints {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (A : Track V d) (u : V) :
    Finset V :=
  (Finset.univ.filter fun x => (A.span x).Has (A.span u).lo) ∪
  (Finset.univ.filter fun x => (A.span x).Has (A.span u).hi)

private theorem Track.mem_endpoints_iff {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (A : Track V d)
    (u x : V) : x ∉ A.endpoints u ↔ A.Avoids u x := by
  simp [Track.endpoints, Track.Avoids]

private theorem Track.card_endpoints {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (A : Track V d) (u : V) :
    (A.endpoints u).card ≤ d + d := by
  unfold Track.endpoints
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (A.width _) (A.width _))

private theorem choose_fresh {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (A B : Track V d) (u v : V)
    (c : Fin (8 * d + 1) ↪ V) :
    ∃ i, A.Avoids u (c i) ∧ A.Avoids v (c i) ∧ B.Avoids u (c i) ∧ B.Avoids v (c i) := by
  let bad := (A.endpoints u ∪ A.endpoints v) ∪ (B.endpoints u ∪ B.endpoints v)
  have hcard : bad.card ≤ 8 * d := by
    have hA := (Finset.card_union_le (A.endpoints u) (A.endpoints v)).trans
      (Nat.add_le_add (A.card_endpoints u) (A.card_endpoints v))
    have hB := (Finset.card_union_le (B.endpoints u) (B.endpoints v)).trans
      (Nat.add_le_add (B.card_endpoints u) (B.card_endpoints v))
    have hh := (Finset.card_union_le (A.endpoints u ∪ A.endpoints v)
      (B.endpoints u ∪ B.endpoints v)).trans (Nat.add_le_add hA hB)
    dsimp only [bad]
    omega
  have hns : ¬ Finset.univ.map c ⊆ bad := by
    intro hs
    have hh := (Finset.card_le_card hs).trans hcard
    simp at hh
  obtain ⟨x, hx, hxb⟩ := Finset.not_subset.mp hns
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
  refine ⟨i, ?_⟩
  simpa only [bad, Finset.mem_union, not_or, Track.mem_endpoints_iff, and_assoc] using hxb

private theorem ready_of_avoids {V : Type} [Fintype V] {d : ℕ} (A B : Track V d) {u x : V}
    (hA : A.Avoids u x) (hB : B.Avoids u x)
    (hcover : ¬ (A.span u).Apart (A.span x) ∨ ¬ (B.span u).Apart (B.span x)) :
    Ready A B u x := by
  have hA' := inside_or_apart _ _ hA.1 hA.2
  have hB' := inside_or_apart _ _ hB.1 hB.2
  exact ⟨hA', hB', hcover.imp (fun h => hA'.resolve_right h) (fun h => hB'.resolve_right h)⟩

private theorem extension {d N : ℕ} (A B : Track (Vertex (8 * d + 1) N) d)
    (cover : ∀ u v, (counterGraph (8 * d + 1) N).Adj u v →
      ¬ (A.span u).Apart (A.span v) ∨ ¬ (B.span u).Apart (B.span v))
    (t : Node (8 * d + 1) N) (b : Bool) (ht : t.val.length < N) :
    ∃ i, Ready A B (older t b) (.inr (child t ht b i)) ∧
      Ready A B (.inr t) (.inr (child t ht b i)) := by
  let c : Fin (8 * d + 1) ↪ Vertex (8 * d + 1) N :=
    ⟨fun i => .inr (child t ht b i), by
      intro i j he
      have hnodes : child t ht b i = child t ht b j := Sum.inr.inj he
      have hlist := congrArg Subtype.val hnodes
      exact congrArg Prod.snd (List.cons.inj hlist).1⟩
  obtain ⟨i, ha, ha', hb, hb'⟩ := choose_fresh A B (older t b) (.inr t) c
  obtain ⟨hfirst, hsecond⟩ := older_child t ht b i
  have hx : c i ∈ bag (child t ht b i) := by
    change Sum.inr (child t ht b i) ∈ bag (child t ht b i)
    simp [bag]
  have hu : older t b ∈ bag (child t ht b i) := by simp [bag, hfirst]
  have hv : Sum.inr t ∈ bag (child t ht b i) := by simp [bag, hsecond]
  refine ⟨i, ready_of_avoids A B ha hb ?_, ready_of_avoids A B ha' hb' ?_⟩
  · exact cover _ _ (adj_of_bag hu hx (A.ne_of_avoids ha))
  · exact cover _ _ (adj_of_bag hv hx (A.ne_of_avoids ha'))

private theorem no_cover (d : ℕ) :
    let N := d + 1 + d * (d + 1) + d + 2
    ¬ ∃ A B : Track (Vertex (8 * d + 1) N) d,
      ∀ u v, (counterGraph (8 * d + 1) N).Adj u v →
        ¬ (A.span u).Apart (A.span v) ∨ ¬ (B.span u).Apart (B.span v) := by
  let limit := d + 1 + d * (d + 1) + d
  let N := limit + 2
  change ¬ ∃ A B : Track (Vertex (8 * d + 1) N) d, _
  rintro ⟨A, B, cover⟩
  have chain (n : ℕ) (hn : n ≤ limit + 1) :
      ∃ (t : Node (8 * d + 1) N) (b : Bool), t.val.length = n + 1 ∧
        Ready A B (older t b) (.inr t) ∧ n ≤ score A B (older t b) (.inr t) := by
    induction n with
    | zero =>
      let t : Node (8 * d + 1) N := root
      have ht : t.val.length < N := by
        change 0 < limit + 2
        omega
      obtain ⟨i, hi, _⟩ := extension A B cover t false ht
      refine ⟨child t ht false i, false, rfl, ?_, Nat.zero_le _⟩
      rw [(older_child t ht false i).1]
      exact hi
    | succ n ih =>
      obtain ⟨t, b, hlen, hready, hscore⟩ := ih (by omega)
      have ht : t.val.length < N := by
        change t.val.length < limit + 2
        omega
      obtain ⟨i, hi, hi'⟩ := extension A B cover t b ht
      rcases advance A B hready hi hi' with ⟨hready', hscore'⟩ | ⟨hready', hscore'⟩
      · refine ⟨child t ht b i, false, ?_, ?_⟩
        · change t.val.length + 1 = n + 1 + 1
          omega
        · rw [(older_child t ht b i).1]
          exact ⟨hready', by omega⟩
      · refine ⟨child t ht b i, true, ?_, ?_⟩
        · change t.val.length + 1 = n + 1 + 1
          omega
        · rw [(older_child t ht b i).2]
          exact ⟨hready', by omega⟩
  obtain ⟨t, b, _, _, hs⟩ := chain (limit + 1) le_rfl
  exact (not_le_of_gt (Nat.lt_succ_self limit)) (hs.trans (score_le A B (older t b) (.inr t)))

end OMA.P_mo_252447

open OMA.P_mo_252447 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252447.main) := by
  intro h
  obtain ⟨f, hf⟩ := h
  let w := f 2
  let d := w + 1
  let N := d + 1 + d * (d + 1) + d + 2
  let G := counterGraph (8 * d + 1) N
  obtain ⟨H₁, H₂, heq, h₁, h₂⟩ := hf 2 _ G (treeDecomp _ _)
  obtain ⟨A, hA⟩ := trackOfPath H₁ w h₁
  obtain ⟨B, hB⟩ := trackOfPath H₂ w h₂
  apply no_cover d
  refine ⟨A, B, fun u v h => ?_⟩
  change G.Adj u v at h
  rw [← heq] at h
  exact h.imp (hA u v) (hB u v)
