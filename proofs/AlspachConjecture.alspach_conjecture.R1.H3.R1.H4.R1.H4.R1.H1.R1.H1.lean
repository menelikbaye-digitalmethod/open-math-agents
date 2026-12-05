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
import Mathlib.Tactic.IntervalCases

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

end OMA.AlspachSwitch
end

/- BHPSwitch_PinList -/
section

end

/- BHPSwitch_SwitchArcs -/
section
namespace OMA.AlspachSwitch

open Multiset SimpleGraph

variable {V : Type*} [DecidableEq V]

def Outside (u v x : V) : Prop := x ≠ u ∧ x ≠ v

instance (u v x : V) : Decidable (Outside u v x) := inferInstanceAs (Decidable (_ ∧ _))

structure EdgeRule (u v : V) (S : Set V) (f : Sym2 V → Sym2 V) : Prop where
  fixed (a b : V) : ((Outside u v a ∧ Outside u v b) ∨
    ((a = u ∨ a = v) ∧ (b = u ∨ b = v))) → f s(a,b) = s(a,b)
  flip (a x : V) : (a = u ∨ a = v) → Outside u v x →
    x ∈ S → f s(a,x) = s(Equiv.swap u v a,x)
  keep (a x : V) : (a = u ∨ a = v) → Outside u v x →
    x ∉ S → f s(a,x) = s(a,x)

end OMA.AlspachSwitch
end

/- BHPSwitch_SwitchEndpoints -/
section
namespace OMA.AlspachSwitch

open SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

end OMA.AlspachSwitch
end

/- BHPSwitch_PackingSwitch -/
section
namespace OMA.AlspachSwitch

open SimpleGraph

open Multiset

variable {V : Type*} [DecidableEq V]

abbrev Family (V : Type*) := Multiset (Cycle (completeGraph V))

def covered (P : Family V) : Multiset (Sym2 V) :=
  P.bind fun C => (C.edges : Multiset (Sym2 V))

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

end OMA.AlspachSwitch
end

/- SwitchEquivalence -/
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch

end BHP
end

/- MatchingSwitch -/
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch

variable {V : Type*} [DecidableEq V]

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

end BHP
end

/- BHPSwitch_PairMap -/
section
namespace OMA.AlspachSwitch

open Multiset

theorem map_route {V W : Type*} (f : V → W) (a b : V) (xs : List V) :
    (route a xs b).map (Sym2.map f) = route (f a) (xs.map f) (f b) := by
  induction xs generalizing a with
  | nil => simp [route]
  | cons x xs ih => simp [route, ih]

end OMA.AlspachSwitch
end

/- BHPSwitch_EmbeddedSwitch -/
section
namespace OMA.AlspachSwitch

open Multiset SimpleGraph

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

end OMA.AlspachSwitch
end

/- EmbeddedMatchingSwitch -/
section
namespace BHP
open Multiset SimpleGraph OMA.AlspachSwitch
variable {V W : Type*} [DecidableEq V] [DecidableEq W]

end BHP
end

/- RestoreMatching -/
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch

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

def Wins (m : ℕ) (E : Multiset (Sym2 W)) := ∀ {n : ℕ} (f : W ↪ Fin n)
    (P : Family (Fin n)) (M : Multiset (Sym2 (Fin n))), MatchingOrEmpty M →
    (covered P + M) + E.map (Sym2.map f) = allEdges (Fin n) →
    ∃ Q : Family (Fin n), covered Q + M = allEdges (Fin n) ∧
      Q.map SimpleGraph.Cycle.length = replicate m 5 + P.map SimpleGraph.Cycle.length

inductive Plan where
  | finish (words : List Five)
  | switch (a b w : W) (next : W → Plan)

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
abbrev Cert (m : ℕ) := {L : Pairs // Closed m L}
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

/- TriangleOutside -/
section
namespace BHP.TriangleOutside
open Multiset SimpleGraph OMA.AlspachSwitch

variable {V : Type*} [DecidableEq V]

def internal (U : Finset V) : Sym2 V → Prop :=
  Sym2.lift ⟨fun a b => a ∈ U ∧ b ∈ U,fun _ _ => propext and_comm⟩

instance (U : Finset V) (e : Sym2 V) : Decidable (internal U e) :=
  Sym2.rec (fun a b => inferInstanceAs (Decidable (a ∈ U ∧ b ∈ U))) (by intros; apply Subsingleton.elim) e

def edgeCount (U : Finset V) (E : Multiset (Sym2 V)) := (E.filter (internal U)).card

private theorem path_bound (U : Finset V) (b : V) (hb : b ∉ U) (xs : List V) (a : V) :
    edgeCount U (route a xs b) +
      (if a ∉ U ∧ ∃ x ∈ xs, x ∈ U then 1 else 0) ≤ (xs.filter (· ∈ U)).length := by
  classical
  have edge (p q : V) : internal U s(p,q) ↔ p ∈ U ∧ q ∈ U := Iff.rfl
  induction xs generalizing a with
  | nil => simp [edgeCount,route,edge,hb]
  | cons x xs ih =>
    have next := ih x
    by_cases ha : a ∈ U <;> by_cases hx : x ∈ U <;>
      by_cases tail : ∃ t ∈ xs, t ∈ U <;>
      simp [edgeCount,route,edge,ha,hx,tail] at next ⊢ <;> omega

theorem cycle_internal_lt (U : Finset V) (C : SimpleGraph.Cycle (completeGraph V))
    {a b : V} (ha : a ∉ U) (ca : a ∈ C.walk.support) (hb : b ∈ U) (cb : b ∈ C.walk.support) :
    edgeCount U C.edges < U.card := by
  classical
  obtain ⟨xs,nd,_,_,he,hm⟩ := read_polygon C a ca
  have bx : b ∈ xs := (List.mem_cons.mp ((hm b).mpr cb)).resolve_left (fun eq => ha (eq ▸ hb))
  have cnt := path_bound U a ha xs a
  rw [if_pos ⟨ha,b,bx,hb⟩] at cnt
  have hn := ((List.nodup_cons.mp nd).2.filter (fun x => decide (x ∈ U)))
  have lim : (xs.filter (· ∈ U)).toFinset ⊆ U := by simp [Finset.subset_iff]
  have card := Finset.card_le_card lim
  rw [List.toFinset_card_of_nodup hn] at card
  rw [he]
  omega

end BHP.TriangleOutside
end

/- OutsideCounts -/
section
namespace BHP.TriangleOutside

open Multiset SimpleGraph OMA.AlspachSwitch
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem edgeCount_matching (U : Finset V) {M : Multiset (Sym2 V)}
    (ok : MatchingOrEmpty M) : 2 * edgeCount U M ≤ U.card := by
  classical
  rcases ok with rfl|⟨mate,_,free,edge⟩
  · simp [edgeCount]
  let E := (M.filter (internal U)).toFinset
  have mk (e : E) : ∃ a b : V, e.val = s(a,b) := by
    induction e.val using Sym2.ind with
    | h a b => exact ⟨a,b,rfl⟩
  choose a b pair using mk
  have facts (e : E) : a e ∈ U ∧ b e ∈ U ∧ a e ≠ b e ∧ mate (a e) = b e ∧ mate (b e) = a e := by
    have h := e.property
    change e.val ∈ (M.filter (internal U)).toFinset at h
    rw [pair,mem_toFinset,mem_filter] at h
    change _ ∧ (a e ∈ U ∧ b e ∈ U) at h
    have hc := count_pos.mpr h.1
    have hc' := hc
    rw [edge] at hc
    rw [Sym2.eq_swap,edge] at hc'
    split at hc <;> split at hc' <;> grind
  let pick (p : E × Bool) : U := if p.2 then ⟨a p.1,(facts p.1).1⟩ else ⟨b p.1,(facts p.1).2.1⟩
  have inj : Function.Injective pick := by
    rintro ⟨e,i⟩ ⟨d,j⟩ h
    have v := congrArg Subtype.val h
    have he := facts e
    have hd := facts d
    have eq : e = d := by
      apply Subtype.ext
      rw [pair,pair]
      cases i <;> cases j <;> simp [pick] at v <;> simp <;> grind
    subst d
    have ne : a e ≠ b e := (facts e).2.2.1
    cases i <;> cases j
    · rfl
    · exact (ne v.symm).elim
    · exact (ne v).elim
    · rfl
  have bound := Fintype.card_le_of_injective pick inj
  have nd : M.Nodup := nodup_iff_count_le_one.mpr (fun e => by
    induction e using Sym2.ind with
    | h a b => rw [edge]; split <;> decide)
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,Fintype.card_coe] at bound
  dsimp only [E] at bound
  rw [Nat.mul_comm,Multiset.toFinset_card_of_nodup (nd.filter _)] at bound
  exact bound

end BHP.TriangleOutside
end

/- AddThreeSelection -/
section
namespace BHP.TriangleOutside

open SimpleGraph Multiset OMA.AlspachSwitch
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem support_size (C : SimpleGraph.Cycle (completeGraph V)) :
    C.walk.support.toFinset.card = C.length := by
  obtain ⟨L,nd,_,len,_,mem⟩ := read_polygon C C.base C.walk.start_mem_support
  rw [show C.walk.support.toFinset = (C.base :: L).toFinset by ext x; simpa using (mem x).symm,
    List.toFinset_card_of_nodup nd,len,List.length_cons]

end BHP.TriangleOutside
end

/- CycleNeighbors -/
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch

end BHP
end

/- TriangleDetach -/
section
namespace BHP.TriangleDetach

open Multiset SimpleGraph OMA.AlspachSwitch

end BHP.TriangleDetach
end

/- TriangleEdgeFacts -/
section
namespace BHP
open SimpleGraph Multiset OMA.AlspachSwitch
variable {V : Type*} [DecidableEq V]

theorem triangle_word_at (A : SimpleGraph.Cycle (completeGraph V)) (u : V) (hu : u ∈ A.walk.support)
    (lA : A.length = 3) : ∃ a b, [u,a,b].Nodup ∧ (A.edges : Multiset (Sym2 V)) = route u [a,b] u ∧
      ∀ t, t ∈ [u,a,b] ↔ t ∈ A.walk.support := by
  obtain ⟨L,nd,_,l,ed,mem⟩ := read_polygon A u hu
  obtain ⟨a,b,rfl⟩ : ∃ a b, L = [a,b] := ⟨_,_,List.eq_getElem_of_length_eq_two L (by omega)⟩
  exact ⟨a,b,nd,ed,mem⟩

end BHP
end

/- PentagonPatterns -/
section
namespace BHP.PentagonPatterns
open Multiset SimpleGraph OMA.AlspachSwitch FiveGame

def trianglePairs (a b c : W) := pathPairs a [b,c] a
def squarePairs (a b c d : W) := pathPairs a [b,c,d] a
def fivePairs (a b c d e : W) := pathPairs a [b,c,d,e] a

def meetTT := trianglePairs 0 1 2 ++ trianglePairs 0 3 4 ++ squarePairs 5 6 7 8
def meetTQ := trianglePairs 0 1 2 ++ trianglePairs 3 4 5 ++ squarePairs 0 6 7 8
def bridgeTT := trianglePairs 0 1 2 ++ trianglePairs 3 4 5 ++ squarePairs 6 7 8 9 ++ fivePairs 0 3 10 11 12
def bridgeTQ := trianglePairs 0 1 2 ++ trianglePairs 3 4 5 ++ squarePairs 6 7 8 9 ++ fivePairs 0 6 10 11 12

structure Certificates : Prop where
  tt : Closed 2 meetTT
  tq : Closed 2 meetTQ
  ttf : Closed 3 bridgeTT
  tqf : Closed 3 bridgeTQ

private theorem read3 {V : Type*} [DecidableEq V] (A : SimpleGraph.Cycle (completeGraph V)) (u : V)
    (hu : u ∈ A.walk.support) (len : A.length = 3) :
    ∃ a b, (A.edges : Multiset (Sym2 V)) = route u [a,b] u := by
  obtain ⟨a,b,_,ed,_⟩ := triangle_word_at A u hu len
  exact ⟨a,b,ed⟩

private theorem read4 {V : Type*} [DecidableEq V] (A : SimpleGraph.Cycle (completeGraph V)) (u : V)
    (hu : u ∈ A.walk.support) (len : A.length = 4) :
    ∃ a b c, (A.edges : Multiset (Sym2 V)) = route u [a,b,c] u := by
  obtain ⟨L,_,_,l,ed,_⟩ := read_polygon A u hu
  have size : L.length = 3 := by omega
  obtain ⟨a,b,c,rfl⟩ : ∃ a b c, L=[a,b,c] := by
    refine ⟨L[0],L[1],L[2],List.ext_getElem (by simpa) ?_⟩
    intro i h _
    have hi : i < 3 := by omega
    interval_cases i <;> rfl
  exact ⟨a,b,c,ed⟩

private theorem read5_edge {V : Type*} [DecidableEq V] (A : SimpleGraph.Cycle (completeGraph V))
    (u v : V) (huv : s(u,v) ∈ A.edges) (len : A.length = 5) :
    ∃ a b c, (A.edges : Multiset (Sym2 V)) = route u [v,a,b,c] u := by
  obtain ⟨L,nd,_,l,ed,_⟩ := read_polygon A u (A.walk.fst_mem_support_of_mem_edges huv)
  have size : L.length = 4 := by omega
  obtain ⟨a,b,c,d,rfl⟩ : ∃ a b c d, L=[a,b,c,d] := by
    refine ⟨L[0],L[1],L[2],L[3],List.ext_getElem (by simpa) ?_⟩
    intro i h _
    have hi : i < 4 := by omega
    interval_cases i <;> rfl
  change s(u,v) ∈ (A.edges : Multiset (Sym2 V)) at huv
  rw [ed] at huv
  simp only [route,mem_cons,mem_singleton,Sym2.eq_iff] at huv
  obtain rfl|rfl : v = a ∨ v = d := by simp [List.nodup_cons] at nd; grind
  · exact ⟨b,c,d,ed⟩
  · exact ⟨c,b,a,ed.trans (route_reverse u u [v,c,b,a])⟩

private theorem map_append (A B : Pairs) : graph (A++B) = graph A + graph B := by simp [graph]

theorem mergeTT (cert : Certificates) {n : ℕ} (hn : 15 ≤ n) (P : Family (Fin n))
    (A B C : SimpleGraph.Cycle (completeGraph (Fin n))) (lA : A.length = 3)
    (lB : B.length = 3) (lC : C.length = 4) (w : Fin n) (aRoot : w ∈ A.walk.support) (bRoot : w ∈ B.walk.support)
    (M : Multiset (Sym2 (Fin n))) (hm : MatchingOrEmpty M)
    (full : covered (A ::ₘ B ::ₘ C ::ₘ P) + M = allEdges (Fin n)) :
    ∃ Q : Family (Fin n), covered Q + M = allEdges (Fin n) ∧
      Q.map SimpleGraph.Cycle.length = replicate 2 5 + P.map SimpleGraph.Cycle.length := by
  obtain ⟨a,b,eA⟩ := read3 A w aRoot lA
  obtain ⟨c,d,eB⟩ := read3 B w bRoot lB
  obtain ⟨e,f,i,eC⟩ := read4 C C.base C.walk.start_mem_support lC
  let g : W → Fin n := ![w,a,b,c,d,C.base,e,f,i,w,w,w,w,w,w]
  apply FiveGame.run hn (⟨meetTT,cert.tt⟩ : Cert 2) g P M hm
  change (covered P + M) + (graph meetTT).map (Sym2.map g) = _
  simp only [meetTT,trianglePairs,squarePairs,map_append,path_graph,Multiset.map_add,map_route]
  simp only [covered,cons_bind] at full ⊢
  rw [eA,eB,eC] at full
  change _ + (route w [a,b] w + route w [c,d] w + route C.base [e,f,i] C.base) = _
  convert full using 1
  ac_rfl

theorem mergeTQ (cert : Certificates) {n : ℕ} (hn : 15 ≤ n) (P : Family (Fin n))
    (A B C : SimpleGraph.Cycle (completeGraph (Fin n))) (lA : A.length = 3)
    (lB : B.length = 3) (lC : C.length = 4) (w : Fin n) (aRoot : w ∈ A.walk.support) (cRoot : w ∈ C.walk.support)
    (M : Multiset (Sym2 (Fin n))) (hm : MatchingOrEmpty M)
    (full : covered (A ::ₘ B ::ₘ C ::ₘ P) + M = allEdges (Fin n)) :
    ∃ Q : Family (Fin n), covered Q + M = allEdges (Fin n) ∧
      Q.map SimpleGraph.Cycle.length = replicate 2 5 + P.map SimpleGraph.Cycle.length := by
  obtain ⟨a,b,eA⟩ := read3 A w aRoot lA
  obtain ⟨c,d,eB⟩ := read3 B B.base B.walk.start_mem_support lB
  obtain ⟨e,f,i,eC⟩ := read4 C w cRoot lC
  let g : W → Fin n := ![w,a,b,B.base,c,d,e,f,i,w,w,w,w,w,w]
  apply FiveGame.run hn (⟨meetTQ,cert.tq⟩ : Cert 2) g P M hm
  change (covered P + M) + (graph meetTQ).map (Sym2.map g) = _
  simp only [meetTQ,trianglePairs,squarePairs,map_append,path_graph,Multiset.map_add,map_route]
  simp only [covered,cons_bind] at full ⊢
  rw [eA,eB,eC] at full
  change _ + (route w [a,b] w + route B.base [c,d] B.base + route w [e,f,i] w) = _
  convert full using 1
  ac_rfl

theorem connectTT (cert : Certificates) {n : ℕ} (hn : 15 ≤ n) (P : Family (Fin n))
    (A B C D : SimpleGraph.Cycle (completeGraph (Fin n))) (lA : A.length = 3)
    (lB : B.length = 3) (lC : C.length = 4) (w z : Fin n) (aRoot : w ∈ A.walk.support) (bRoot : z ∈ B.walk.support) (de : s(w,z) ∈ D.edges) (lD : D.length = 5)
    (M : Multiset (Sym2 (Fin n))) (hm : MatchingOrEmpty M)
    (full : covered (A ::ₘ B ::ₘ C ::ₘ D ::ₘ P) + M = allEdges (Fin n)) :
    ∃ Q : Family (Fin n), covered Q + M = allEdges (Fin n) ∧
      Q.map SimpleGraph.Cycle.length = replicate 3 5 + P.map SimpleGraph.Cycle.length := by
  obtain ⟨a,b,eA⟩ := read3 A w aRoot lA
  obtain ⟨c,d,eB⟩ := read3 B z bRoot lB
  obtain ⟨e,f,i,eC⟩ := read4 C C.base C.walk.start_mem_support lC
  obtain ⟨j,k,l,eD⟩ := read5_edge D w z de lD
  let g : W → Fin n := ![w,a,b,z,c,d,C.base,e,f,i,j,k,l,w,w]
  apply FiveGame.run hn (⟨bridgeTT,cert.ttf⟩ : Cert 3) g P M hm
  change (covered P + M) + (graph bridgeTT).map (Sym2.map g) = _
  simp only [bridgeTT,trianglePairs,squarePairs,fivePairs,map_append,path_graph,Multiset.map_add,map_route]
  simp only [covered,cons_bind] at full ⊢
  rw [eA,eB,eC,eD] at full
  change _ + (route w [a,b] w + route z [c,d] z + route C.base [e,f,i] C.base + route w [z,j,k,l] w) = _
  convert full using 1
  ac_rfl

theorem connectTQ (cert : Certificates) {n : ℕ} (hn : 15 ≤ n) (P : Family (Fin n))
    (A B C D : SimpleGraph.Cycle (completeGraph (Fin n))) (lA : A.length = 3)
    (lB : B.length = 3) (lC : C.length = 4) (w z : Fin n) (aRoot : w ∈ A.walk.support) (cRoot : z ∈ C.walk.support) (de : s(w,z) ∈ D.edges) (lD : D.length = 5)
    (M : Multiset (Sym2 (Fin n))) (hm : MatchingOrEmpty M)
    (full : covered (A ::ₘ B ::ₘ C ::ₘ D ::ₘ P) + M = allEdges (Fin n)) :
    ∃ Q : Family (Fin n), covered Q + M = allEdges (Fin n) ∧
      Q.map SimpleGraph.Cycle.length = replicate 3 5 + P.map SimpleGraph.Cycle.length := by
  obtain ⟨a,b,eA⟩ := read3 A w aRoot lA
  obtain ⟨c,d,eB⟩ := read3 B B.base B.walk.start_mem_support lB
  obtain ⟨e,f,i,eC⟩ := read4 C z cRoot lC
  obtain ⟨j,k,l,eD⟩ := read5_edge D w z de lD
  let g : W → Fin n := ![w,a,b,B.base,c,d,z,e,f,i,j,k,l,w,w]
  apply FiveGame.run hn (⟨bridgeTQ,cert.tqf⟩ : Cert 3) g P M hm
  change (covered P + M) + (graph bridgeTQ).map (Sym2.map g) = _
  simp only [bridgeTQ,trianglePairs,squarePairs,fivePairs,map_append,path_graph,Multiset.map_add,map_route]
  simp only [covered,cons_bind] at full ⊢
  rw [eA,eB,eC,eD] at full
  change _ + (route w [a,b] w + route B.base [c,d] B.base + route z [e,f,i] z + route w [z,j,k,l] w) = _
  convert full using 1
  ac_rfl

end BHP.PentagonPatterns
end

/- PentagonBridge -/
section
namespace BHP.PentagonBridge
open Multiset SimpleGraph OMA.AlspachSwitch TriangleOutside

private theorem cycle_internal_le {V : Type*} [DecidableEq V] (U : Finset V)
    (C : SimpleGraph.Cycle (completeGraph V)) : edgeCount U C.edges ≤ U.card := by
  by_cases inside : ∀ a ∈ C.walk.support, a ∈ U
  · have sub : C.walk.support.toFinset ⊆ U := fun _ ha => inside _ (List.mem_toFinset.mp ha)
    exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans
      ((show (C.edges : Multiset (Sym2 V)).card = C.walk.support.toFinset.card from
        C.walk.length_edges.trans (support_size C).symm).le.trans (Finset.card_le_card sub))
  · push Not at inside
    obtain ⟨a,ca,oa⟩ := inside
    by_cases meet : ∃ b ∈ U, b ∈ C.walk.support
    · obtain ⟨b,hb,cb⟩ := meet
      exact (cycle_internal_lt U C oa ca hb cb).le
    · have zero : edgeCount U C.edges = 0 := by
        by_contra! h
        obtain ⟨e,he⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < edgeCount U C.edges by omega)
        obtain ⟨em,hit⟩ := mem_filter.mp he
        induction e using Sym2.ind with
        | h x y => exact meet ⟨x,hit.1,C.walk.fst_mem_support_of_mem_edges em⟩
      omega

def crossEdges : Finset (Sym2 (Fin 10)) :=
  Finset.univ.filter (Sym2.lift ⟨fun (i j : Fin 10) =>
    decide ((if i < 3 then 0 else if i < 6 then 1 else 2 : ℕ) ≠
      (if j < 3 then 0 else if j < 6 then 1 else 2 : ℕ)),fun _ _ => by simp [ne_comm]⟩ · = true)

theorem cross_size : crossEdges.card = 33 := by decide

private theorem cross_not_diag (e : Sym2 (Fin 10)) (h : e ∈ crossEdges) : ¬e.IsDiag := by
  have ok : ∀ e ∈ crossEdges, ¬ e.IsDiag := by decide
  exact ok e h

theorem short_cycle_bridges {V : Type*} [Fintype V] [DecidableEq V] (f : Fin 10 ↪ V)
    (P X : Family V) (M : Multiset (Sym2 V)) (hm : MatchingOrEmpty M) (few : X.card ≤ 2)
    (full : covered P + covered X + M = allEdges V) :
    ∃ C ∈ P, ∃ e ∈ crossEdges, e.map f ∈ C.edges := by
  classical
  let emb : Sym2 (Fin 10) ↪ Sym2 V := ⟨Sym2.map f,Sym2.map.injective f.injective⟩
  let E := crossEdges.map emb
  let U := Finset.univ.map f
  have size : U.card = 10 := by simp [U]
  have valid (e : Sym2 V) (he : e ∈ E) : e ∈ allEdges V ∧ internal U e := by
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp he
    induction d using Sym2.ind with
    | h i j =>
      have ne : i ≠ j := by rintro rfl; exact cross_not_diag _ hd (by simp)
      exact ⟨mem_edgeFinset.mpr (f.injective.ne ne),by change f i ∈ U ∧ f j ∈ U; simp [U]⟩
  have bound (R : Multiset (Sym2 V)) : (R.filter (· ∈ E)).card ≤ edgeCount U R := by
    apply Multiset.card_le_card
    exact Multiset.monotone_filter_right _ (fun t ht => (valid t ht).2)
  have ex (Q : Family V) : edgeCount U (covered Q) ≤ Q.card * U.card := by
    induction Q using Multiset.induction_on with
    | empty => simp [edgeCount,covered]
    | cons C Q ih =>
      have add : edgeCount U (covered (C ::ₘ Q)) = edgeCount U C.edges + edgeCount U (covered Q) := by
        simp [edgeCount,covered]
      rw [add,card_cons,Nat.add_mul,Nat.one_mul]
      have := cycle_internal_le U C
      omega
  have right : ((allEdges V).filter (· ∈ E)).card = 33 := by
    have eq : (completeGraph V).edgeFinset.filter (· ∈ E) = E := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun h => ⟨(valid x h).1,h⟩⟩
    change ((completeGraph V).edgeFinset.filter (· ∈ E)).card = _
    rw [eq,Finset.card_map,cross_size]
  have counts := congrArg (fun R : Multiset (Sym2 V) => (R.filter (· ∈ E)).card) full
  simp only [filter_add,card_add,right] at counts
  have xlim := ex X
  rw [size] at xlim
  have mlim := edgeCount_matching U hm
  rw [size] at mlim
  have hit : 0 < ((covered P).filter (· ∈ E)).card := by
    have := bound (covered X)
    have := bound M
    omega
  obtain ⟨e,he⟩ := Multiset.card_pos_iff_exists_mem.mp hit
  obtain ⟨pack,inE⟩ := mem_filter.mp he
  obtain ⟨C,cm,em⟩ := mem_bind.mp pack
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp inE
  exact ⟨C,cm,d,hd,em⟩

end BHP.PentagonBridge
end

/- PentagonUseBridge -/
section
namespace BHP.PentagonPatterns
open SimpleGraph Multiset OMA.AlspachSwitch

theorem use_bridge (cert : Certificates) {n : ℕ} (hn : 15 ≤ n) (P : Family (Fin n))
    (A B C D : SimpleGraph.Cycle (completeGraph (Fin n))) (la : A.length = 3)
    (lb : B.length = 3) (lc : C.length = 4) (ld : D.length = 3 ∨ D.length = 4 ∨ D.length = 5)
    (w z : Fin n) (wa : w ∈ A.walk.support) (other : z ∈ B.walk.support ∨ z ∈ C.walk.support)
    (de : s(w,z) ∈ D.edges) (M : Multiset (Sym2 (Fin n))) (hm : MatchingOrEmpty M)
    (full : covered (A ::ₘ B ::ₘ C ::ₘ D ::ₘ P) + M = allEdges (Fin n)) :
    ∃ Q : Family (Fin n), covered Q + M = allEdges (Fin n) ∧
      Q.map SimpleGraph.Cycle.length = replicate 2 5 + (D.length ::ₘ P.map SimpleGraph.Cycle.length) := by
  have wd := D.walk.fst_mem_support_of_mem_edges de
  rcases ld with l3|l4|l5
  · obtain ⟨Q,eQ,lQ⟩ := mergeTT cert hn (B ::ₘ P) A D C la l3 lc w wa wd M hm (by
      simp only [covered,cons_bind] at full ⊢
      convert full using 1
      ac_rfl)
    exact ⟨Q,eQ,by simpa only [map_cons,lb,l3] using lQ⟩
  · obtain ⟨Q,eQ,lQ⟩ := mergeTQ cert hn (C ::ₘ P) A B D la lb l4 w wa wd M hm (by
      simp only [covered,cons_bind] at full ⊢
      convert full using 1
      ac_rfl)
    exact ⟨Q,eQ,by simpa only [map_cons,lc,l4] using lQ⟩
  · have finish : replicate 3 5 + P.map SimpleGraph.Cycle.length =
        replicate 2 5 + (D.length ::ₘ P.map SimpleGraph.Cycle.length) := by
      rw [l5,show replicate 3 5 = (5 : ℕ) ::ₘ replicate 2 5 from rfl]
      simp only [← singleton_add]
      ac_rfl
    rcases other with zb|zc
    · obtain ⟨Q,eq,len⟩ := connectTT cert hn P A B C D la lb lc w z wa zb de l5 M hm full
      exact ⟨Q,eq,len.trans finish⟩
    · obtain ⟨Q,eq,len⟩ := connectTQ cert hn P A B C D la lb lc w z wa zc de l5 M hm full
      exact ⟨Q,eq,len.trans finish⟩

def Bridges {V : Type*} (A B C D : SimpleGraph.Cycle (completeGraph V)) : Prop :=
  ∃ w z, s(w,z) ∈ D.edges ∧ ((w ∈ A.walk.support ∧ (z ∈ B.walk.support ∨ z ∈ C.walk.support)) ∨
    (w ∈ B.walk.support ∧ z ∈ C.walk.support))

theorem disjoint_bridge {V : Type*} [Fintype V] [DecidableEq V] (P X : Family V)
    (A B C : SimpleGraph.Cycle (completeGraph V)) (la : A.length = 3)
    (lb : B.length = 3) (lc : C.length = 4)
    (ab : ∀ x ∈ A.walk.support, x ∉ B.walk.support) (ac : ∀ x ∈ A.walk.support, x ∉ C.walk.support)
    (bc : ∀ x ∈ B.walk.support, x ∉ C.walk.support) (M : Multiset (Sym2 V))
    (hm : MatchingOrEmpty M) (few : X.card ≤ 2)
    (full : covered (A ::ₘ B ::ₘ C ::ₘ P) + covered X + M = allEdges V) :
    ∃ D ∈ P, Bridges A B C D := by
  classical
  obtain ⟨a,b,na,_,ma⟩ := triangle_word_at A A.base A.walk.start_mem_support la
  obtain ⟨c,d,nb,_,mb⟩ := triangle_word_at B B.base B.walk.start_mem_support lb
  obtain ⟨L,nc,_,l,_,mc⟩ := read_polygon C C.base C.walk.start_mem_support
  obtain ⟨e,h,i,rfl⟩ : ∃ e h i, L=[e,h,i] := by
    have size : L.length = 3 := by omega
    refine ⟨L[0],L[1],L[2],List.ext_getElem (by simpa) ?_⟩
    intro i hi _
    have lt : i < 3 := by omega
    interval_cases i <;> rfl
  let sA := [A.base,a,b]
  let sB := [B.base,c,d]
  let sC := [C.base,e,h,i]
  let order := sA ++ sB ++ sC
  have nodup : order.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.nodup_append.mpr ⟨na,nb,?_⟩,nc,?_⟩
    · rintro x ha _ hb rfl
      exact ab x ((ma x).mp ha) ((mb x).mp hb)
    · rintro x hx _ hc rfl
      rcases List.mem_append.mp hx with ha|hb
      · exact ac x ((ma x).mp ha) ((mc x).mp hc)
      · exact bc x ((mb x).mp hb) ((mc x).mp hc)
  let f : Fin 10 ↪ V := ⟨order.get,nodup.injective_get⟩
  have sides (j : Fin 10) : (j.val < 3 → f j ∈ A.walk.support) ∧
      (3 ≤ j.val → j.val < 6 → f j ∈ B.walk.support) ∧ (6 ≤ j.val → f j ∈ C.walk.support) := by
    fin_cases j <;> simp [f,order,sA,sB,sC,← ma,← mb,← mc]
  obtain ⟨D,dm,p,pm,edge⟩ := PentagonBridge.short_cycle_bridges f (A ::ₘ B ::ₘ C ::ₘ P) X M hm few full
  have crosses : Bridges A B C D := by
    induction p using Sym2.ind with
    | h j k =>
      change s(f j,f k) ∈ D.edges at edge
      have ne : (if j < 3 then 0 else if j < 6 then 1 else 2 : ℕ) ≠
          (if k < 3 then 0 else if k < 6 then 1 else 2) := of_decide_eq_true (Finset.mem_filter.mp pm).2
      have swap : s(f k,f j) ∈ D.edges := Sym2.eq_swap ▸ edge
      have fj := sides j
      have fk := sides k
      change (if j.val < 3 then 0 else if j.val < 6 then 1 else 2 : ℕ) ≠
          (if k.val < 3 then 0 else if k.val < 6 then 1 else 2) at ne
      split_ifs at ne <;> first | contradiction | (unfold Bridges; grind)
  obtain ⟨w,z,de,sites⟩ := crosses
  have wd := D.walk.fst_mem_support_of_mem_edges de
  have zd := D.walk.snd_mem_support_of_mem_edges de
  have rest : D ∈ P := by
    simp only [mem_cons] at dm
    rcases dm with rfl|rfl|rfl|done
    · grind
    · grind
    · grind
    · exact done
  exact ⟨D,rest,w,z,de,sites⟩

end BHP.PentagonPatterns
end

/- CycleAssembly -/
section
namespace BHP
open SimpleGraph AlspachConjecture
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

open Classical in
noncomputable def coverage (C : Multiset (Cycle G)) (e : Sym2 V) : ℕ :=
  (C.filter fun c => e ∈ c.edges).card

theorem decomposition_iff_coverage [Fintype V] [dv : DecidableEq V] [DecidableRel G.Adj]
    (C : Multiset (Cycle G)) : IsCycleDecomposition G C ↔
      ∀ e ∈ G.edgeFinset, coverage C e = 1 := by
  have h : dv = (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst dv
  rfl

open Classical in
theorem coverage_cons (c : Cycle G) (C : Multiset (Cycle G)) (e : Sym2 V) :
    coverage (c ::ₘ C) e = (if e ∈ c.edges then 1 else 0) + coverage C e := by
  classical
  by_cases h : e ∈ c.edges <;> simp [coverage, h, Nat.add_comm]

end BHP
end

/- Packing -/
section
namespace BHP
open SimpleGraph AlspachConjecture
variable {V : Type*} {G H : SimpleGraph V}

theorem transfer_family (C : Multiset (Cycle G))
    (hs : ∀ c ∈ C, ∀ e ∈ c.edges, e ∈ H.edgeSet) :
    ∃ D : Multiset (Cycle H), lengths D = lengths C ∧ ∀ e, coverage D e = coverage C e := by
  classical
  let pull (c : {c // c ∈ C}) : Cycle H :=
    ⟨c.val.base, c.val.walk.transfer H (hs _ c.property), c.val.isCycle.transfer _⟩
  have he (c : {c // c ∈ C}) : (pull c).edges = c.val.edges := Walk.edges_transfer .. 
  have hl (c : {c // c ∈ C}) : (pull c).length = c.val.length := Walk.length_transfer ..
  refine ⟨C.attach.map pull, ?_, ?_⟩
  · unfold lengths
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl fun c _ => hl c).trans (C.attach_map_val' _)
  · intro e
    unfold coverage
    rw [Multiset.filter_map, Multiset.card_map]
    conv_rhs => rw [← C.attach_map_val, Multiset.filter_map, Multiset.card_map]
    exact congrArg Multiset.card (Multiset.filter_congr (fun c _ => by simp [he]))

theorem edge_of_positive_coverage {C : Multiset (Cycle G)} {e : Sym2 V} (hc : 0 < coverage C e) :
    e ∈ G.edgeSet := by
  classical
  obtain ⟨c,hc⟩ := Multiset.card_pos_iff_exists_mem.mp hc
  exact c.walk.edges_subset_edgeSet (Multiset.mem_filter.mp hc).2

open Classical in
theorem realize_packing [Fintype V] [dv : DecidableEq V] [DecidableRel H.Adj]
    (C : Multiset (Cycle G)) (hc : ∀ e, coverage C e = if e ∈ H.edgeSet then 1 else 0) :
    ∃ D : Multiset (Cycle H), IsCycleDecomposition H D ∧ lengths D = lengths C := by
  classical
  have hdec : dv = (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst dv
  have hs (c) (hm : c ∈ C) (e) (he : e ∈ c.edges) : e ∈ H.edgeSet := by
    by_contra hn
    have hx : 0 < coverage C e := Multiset.card_pos_iff_exists_mem.mpr
      ⟨c,Multiset.mem_filter.mpr ⟨hm,he⟩⟩
    simp [hc,hn] at hx
  obtain ⟨D,hl,hd⟩ := transfer_family C hs
  refine ⟨D,(decomposition_iff_coverage _).mpr (fun e he => ?_),hl⟩
  rw [hd,hc,if_pos (mem_edgeFinset.mp he)]

end BHP
end

/- MatchingEdgeModel -/
section
namespace BHP
open Multiset SimpleGraph AlspachConjecture OMA.AlspachSwitch

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
theorem perfect_matching_edges (I : (completeGraph V).Subgraph) (hI : I.IsPerfectMatching) :
    MatchingOrEmpty I.spanningCoe.edgeFinset.val := by
  classical
  let m (x : V) := (Subgraph.isPerfectMatching_iff.mp hI x).choose
  have adj (x) : I.Adj x (m x) := (Subgraph.isPerfectMatching_iff.mp hI x).choose_spec.1
  have inv (x) : m (m x) = x := hI.1.eq_of_adj_left (adj _) (adj x).symm
  refine Or.inr ⟨m,inv,fun x => (I.adj_sub (adj x)).symm,?_⟩
  intro a b
  by_cases h : m a = b
  · rw [if_pos h]
    exact nodup_iff_count_eq_one.mp I.spanningCoe.edgeFinset.nodup _
      (mem_edgeFinset.mpr (h ▸ adj a))
  · rw [if_neg h,count_eq_zero]
    intro he
    exact h (hI.1.eq_of_adj_left (adj a) (mem_edgeFinset.mp he))

omit [Fintype V] in
theorem count_covered_eq_coverage (C : Family V) (e : Sym2 V) :
    (covered C).count e = coverage C e := by
  classical
  induction C using Multiset.induction_on with
  | empty => simp [covered,coverage]
  | cons c C ih =>
    rw [show covered (c ::ₘ C) = (c.edges : Multiset _) + covered C from cons_bind ..,
      count_add, ih,coverage_cons]
    by_cases h : e ∈ c.edges
    · rw [if_pos h, nodup_iff_count_eq_one.mp (show (c.edges : Multiset (Sym2 V)).Nodup from c.isCycle.isTrail.edges_nodup) _ h]
    · rw [if_neg h, count_eq_zero_of_notMem h]

open Classical in
open Classical in
theorem matching_complement_edges (I : (completeGraph V).Subgraph) :
    (completeGraph V \ I.spanningCoe).edgeFinset.val + I.spanningCoe.edgeFinset.val = allEdges V := by
  classical
  have cnt (s : Finset (Sym2 V)) (e : Sym2 V) : s.val.count e = if e ∈ s then 1 else 0 := by
    by_cases h : e ∈ s
    · exact (nodup_iff_count_eq_one.mp s.nodup _ h).trans (if_pos h).symm
    · rw [if_neg h,count_eq_zero]; exact h
  apply Multiset.ext.mpr
  intro e
  induction e using Sym2.ind with
  | h a b =>
    rw [count_add,full_count]
    simp only [cnt,mem_edgeFinset,mem_edgeSet]
    change (if a ≠ b ∧ ¬ I.Adj a b then 1 else 0) + (if I.Adj a b then 1 else 0) =
      if a = b then 0 else 1
    have ne : I.Adj a b → a ≠ b := fun h => I.adj_sub h
    split_ifs <;> grind

open Classical in
theorem packing_from_decomposition {G : SimpleGraph V} [DecidableRel G.Adj]
    (M : Multiset (Sym2 V)) (model : G.edgeFinset.val + M = allEdges V)
    {D : Multiset (SimpleGraph.Cycle G)} (hd : IsCycleDecomposition G D) :
    ∃ P : Family V, lengths P = lengths D ∧ covered P + M = allEdges V := by
  classical
  obtain ⟨P,lp,cov⟩ := transfer_family (H := completeGraph V) D (fun c _ e he =>
    (SimpleGraph.edgeSet_mono (show G ≤ completeGraph V from le_top)) (c.walk.edges_subset_edgeSet he))
  refine ⟨P,lp,?_⟩
  suffices eq : covered P = G.edgeFinset.val by rw [eq,model]
  apply Multiset.ext.mpr
  intro e
  rw [count_covered_eq_coverage,cov]
  by_cases h : e ∈ G.edgeFinset
  · exact ((decomposition_iff_coverage _).mp hd e h).trans
      (nodup_iff_count_eq_one.mp G.edgeFinset.nodup _ h).symm
  · rw [count_eq_zero_of_notMem h]
    by_contra! pos
    exact h (mem_edgeFinset.mpr (edge_of_positive_coverage (by omega : 0 < coverage D e)))

end BHP
end

/- Ancestor -/
section
namespace BHP
open SimpleGraph AlspachConjecture

def edgeBudget (n : ℕ) := if Odd n then n.choose 2 else n.choose 2 - n / 2

open Classical in
def Realizes (n : ℕ) (a : Multiset ℕ) : Prop :=
  (Odd n → ∃ C : Multiset (Cycle (completeGraph (Fin n))),
    IsCycleDecomposition _ C ∧ lengths C = a) ∧
  (Even n → ∀ I : (completeGraph (Fin n)).Subgraph, I.IsPerfectMatching →
    ∃ C : Multiset (Cycle (completeGraph (Fin n) \ I.spanningCoe)),
      IsCycleDecomposition _ C ∧ lengths C = a)

structure IsAncestorList (n : ℕ) (a : Multiset ℕ) : Prop where
  bounds : ∀ x ∈ a, 3 ≤ x ∧ x ≤ n
  total : a.sum = edgeBudget n
  middle : (a.filter (fun x => 6 ≤ x ∧ x < n)).card ≤ 1
  fives_fours : 3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n
  fives_threes : 2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n
  mixed : 1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n
  four_gap : 1 ≤ a.count 4 → ∀ x, n ≤ x + 2 → x < n → a.count x = 0
  five_gap : 1 ≤ a.count 5 → ∀ x, n ≤ x + 4 → x < n → a.count x = 0

end BHP
end

/- PackingTransfer -/
section
namespace BHP
open SimpleGraph Multiset AlspachConjecture OMA.AlspachSwitch

theorem realizes_of_packing_transfer {n : ℕ} {L R : Multiset ℕ} (old : Realizes n L)
    (trade : ∀ (P : Family (Fin n)) (M : Multiset (Sym2 (Fin n))), MatchingOrEmpty M →
      covered P + M = allEdges (Fin n) → lengths P = L →
      ∃ Q : Family (Fin n), covered Q + M = allEdges (Fin n) ∧ lengths Q = R) : Realizes n R := by
  classical
  have solve (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (M : Multiset (Sym2 (Fin n)))
      (model : G.edgeFinset.val + M = allEdges (Fin n)) (hm : MatchingOrEmpty M)
      (D : Multiset (SimpleGraph.Cycle G)) (hd : IsCycleDecomposition G D) (lD : lengths D = L) :
      ∃ F : Multiset (SimpleGraph.Cycle G), IsCycleDecomposition G F ∧ lengths F = R := by
    obtain ⟨P,hP,full⟩ := packing_from_decomposition M model hd
    obtain ⟨Q,eQ,lQ⟩ := trade P M hm full (hP.trans lD)
    obtain ⟨F,hF,lF⟩ := realize_packing (H := G) Q (by
      intro e
      have cov := add_right_cancel (eQ.trans model.symm)
      rw [← count_covered_eq_coverage,cov]
      by_cases he : e ∈ G.edgeSet
      · rw [if_pos he]
        exact nodup_iff_count_eq_one.mp G.edgeFinset.nodup _ (mem_edgeFinset.mpr he)
      · rw [if_neg he,count_eq_zero]
        exact fun h => he (mem_edgeFinset.mp h))
    exact ⟨F,hF,lF.trans lQ⟩
  constructor
  · intro odd
    obtain ⟨D,hd,len⟩ := old.1 odd
    exact solve _ 0 (by simp [allEdges]) (Or.inl rfl) D hd len
  · intro even I hi
    obtain ⟨D,hd,len⟩ := old.2 even I hi
    let G := completeGraph (Fin n) \ I.spanningCoe
    have same (a b : Fintype G.edgeSet) : (@SimpleGraph.edgeFinset _ G a).val = (@SimpleGraph.edgeFinset _ G b).val :=
      congrArg (fun i => (@SimpleGraph.edgeFinset _ G i).val) (Subsingleton.elim a b)
    apply solve G _ _ (perfect_matching_edges I hi) D hd len
    exact (congrArg (· + _) (same _ _)).trans (matching_complement_edges I)

end BHP
end

/- CycleRemoval -/
section
namespace BHP
open SimpleGraph AlspachConjecture

variable {V : Type*} {G : SimpleGraph V}

theorem extract_cycle {C : Multiset (Cycle G)} {a : Multiset ℕ} {k : ℕ}
    (hl : lengths C = a + {k}) :
    ∃ (c : Cycle G) (D : Multiset (Cycle G)), C = c ::ₘ D ∧ c.length = k ∧ lengths D = a := by
  have hm : k ∈ lengths C := by simp [hl]
  obtain ⟨c,hc,hk⟩ := Multiset.mem_map.mp hm
  obtain ⟨D,rfl⟩ := Multiset.exists_cons_of_mem hc
  refine ⟨c,D,rfl,hk,add_left_cancel (a := ({k} : Multiset ℕ)) ?_⟩
  simpa only [lengths, Multiset.map_cons, hk, Multiset.singleton_add, add_comm a] using hl

end BHP
end

/- PentagonPairTrade -/
section
namespace BHP.PentagonPatterns
open SimpleGraph Multiset AlspachConjecture OMA.AlspachSwitch

theorem merge_pair (cert : Certificates) {n : ℕ} (hn : 15 ≤ n) (P : Family (Fin n))
    (A B C : SimpleGraph.Cycle (completeGraph (Fin n))) (la : A.length = 3)
    (lb : B.length = 3) (lc : C.length = 4) (few : (P.filter fun D => 5 < D.length).card ≤ 2)
    (M : Multiset (Sym2 (Fin n))) (hm : MatchingOrEmpty M)
    (full : covered (A ::ₘ B ::ₘ C ::ₘ P) + M = allEdges (Fin n)) :
    ∃ Q : Family (Fin n), covered Q + M = allEdges (Fin n) ∧
      Q.map SimpleGraph.Cycle.length = replicate 2 5 + P.map SimpleGraph.Cycle.length := by
  classical
  by_cases meets : ∃ w, w ∈ A.walk.support ∧ w ∈ B.walk.support
  · obtain ⟨w,wa,wb⟩ := meets
    exact mergeTT cert hn P A B C la lb lc w wa wb M hm full
  by_cases ac : ∃ w, w ∈ A.walk.support ∧ w ∈ C.walk.support
  · obtain ⟨w,wa,wc⟩ := ac
    exact mergeTQ cert hn P A B C la lb lc w wa wc M hm full
  by_cases bc : ∃ w, w ∈ B.walk.support ∧ w ∈ C.walk.support
  · obtain ⟨w,wb,wc⟩ := bc
    exact mergeTQ cert hn P B A C lb la lc w wb wc M hm (by
      simp only [covered,cons_bind] at full ⊢
      convert full using 1
      ac_rfl)
  let X := P.filter fun D => 5 < D.length
  let S := P.filter fun D => ¬5 < D.length
  have splitP : S + X = P := (add_comm ..).trans (Multiset.filter_add_not _ _)
  obtain ⟨D,dm,w,z,ed,cross⟩ := disjoint_bridge S X A B C la lb lc
    (fun x h h' => meets ⟨x,h,h'⟩) (fun x h h' => ac ⟨x,h,h'⟩) (fun x h h' => bc ⟨x,h,h'⟩)
    M hm few (by
      rw [← splitP] at full
      simp only [covered,cons_bind,add_bind] at full ⊢
      convert full using 1
      ac_rfl)
  have len := (mem_filter.mp dm).2
  have minL := D.isCycle.three_le_length
  change 3 ≤ D.length at minL
  have ld : D.length = 3 ∨ D.length = 4 ∨ D.length = 5 := by omega
  obtain ⟨R,pr⟩ := exists_cons_of_mem (mem_filter.mp dm).1
  rw [pr] at full ⊢
  rw [map_cons]
  rcases cross with ⟨wa,hz⟩|⟨wb,wc⟩
  · exact use_bridge cert hn R A B C D la lb lc ld w z wa hz ed M hm full
  · exact use_bridge cert hn R B A C D lb la lc ld w z wb (.inr wc) ed M hm (by
      simp only [covered,cons_bind] at full ⊢
      convert full using 1
      ac_rfl)

theorem pair_trade (cert : Certificates) {n : ℕ} (hn : 15 ≤ n) (r : Multiset ℕ)
    (few : (r.filter (5 < ·)).card ≤ 2) :
    Realizes n (3 ::ₘ 3 ::ₘ 4 ::ₘ r) → Realizes n (5 ::ₘ 5 ::ₘ r) := by
  intro old
  apply realizes_of_packing_transfer old
  intro P M hm full list
  have take {j} {r : Multiset ℕ} {P' : Family (Fin n)} (eq : lengths P' = j ::ₘ r) :
      ∃ c S, P' = c ::ₘ S ∧ c.length = j ∧ lengths S = r :=
    extract_cycle (k := j) (a := r) (by rw [eq,add_comm,singleton_add])
  obtain ⟨A,S,rfl,la,rest⟩ := take list
  obtain ⟨B,S,rfl,lb,rest⟩ := take rest
  obtain ⟨C,S,rfl,lc,rest⟩ := take rest
  have bound : (S.filter fun D => 5 < D.length).card ≤ 2 := by
    rw [← rest] at few
    simpa only [lengths,filter_map,card_map,Function.comp_def] using few
  obtain ⟨Q,eq,lQ⟩ := merge_pair cert hn S A B C la lb lc bound M hm full
  change S.map SimpleGraph.Cycle.length = r at rest
  exact ⟨Q,eq,by rw [lengths,lQ,rest]; simp [replicate_succ]⟩

end BHP.PentagonPatterns
end

open BHP BHP.FiveGame BHP.PentagonPatterns

open SimpleGraph AlspachConjecture
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1]
  rintro ⟨a,b,c,d⟩ k hk r hr
  have move {m L K} (h : Closed m L) (eq : graph L = graph K) : Closed m K := by
    intro f hs
    rw [← eq] at hs ⊢
    exact h f hs
  exact pair_trade ⟨move a (by decide +kernel),move b (by decide +kernel),
    move c (by decide +kernel),move d (by decide +kernel)⟩ hk r hr
