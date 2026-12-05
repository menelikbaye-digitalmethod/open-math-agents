import OMAStatements.S_arxiv_2302_00760
import Mathlib

/-!
# Open neighborhoods in regular trees (arXiv:2302.00760, Proposition 4.1)

Problem: let `G` be a tree in which every vertex has degree `d ≥ 2`, and let `J` be a nonempty
finite set of vertices.  Then the open neighborhood `N(J)`, the union of the neighbor sets of the
vertices of `J`, has at least `1 + (d - 1) * |J|` elements.

Proof idea.  Pick a vertex `r` of `J` and regard it as the root.  For a vertex `u`, call a
neighbor `c` of `u` a child of `u` when `c` is farther from `r` than `u` is, that is, when
`dist r u < dist r c`.

1. Key fact: a vertex `c` has at most one neighbor `u` with `dist r u ≤ dist r c`.  Indeed, take
   shortest paths from `r` to two such neighbors `u` and `u'`.  Neither path passes through `c`:
   the piece of the path from `r` up to `c` would have length at least `dist r c`, hence at least
   the whole length, so the path would end at `c`, which is different from `u`.  Appending the
   edges from `u` to `c` and from `u'` to `c` gives two paths from `r` to `c`.  A tree has only
   one path between two given vertices, so the two paths agree, and in particular their second to
   last vertices agree: `u = u'`.

2. Consequently the child sets of distinct vertices are disjoint (a common child would have two
   neighbors that are closer to `r`), and every vertex `u` has at least `d - 1` children (a
   neighbor of `u` that is not a child is not farther from `r` than `u`, and by the key fact
   there is at most one such neighbor).  The root `r` has `d` children, because every neighbor
   of `r` has positive distance from `r`.

3. Every child of a vertex of `J` lies in `N(J)`.  Counting the children of the vertices of `J`
   gives `|N(J)| ≥ d + (d - 1) * (|J| - 1) = 1 + (d - 1) * |J|`.
-/

namespace OMA.P230200760

open SimpleGraph

/-- In a tree, a vertex `c` has at most one neighbor that is not farther from `r` than `c`. -/
theorem closer_unique {V : Type} {G : SimpleGraph V} (hT : G.IsTree) (r : V) {c u u' : V}
    (h1 : G.Adj u c) (h2 : G.Adj u' c)
    (d1 : G.dist r u ≤ G.dist r c) (d2 : G.dist r u' ≤ G.dist r c) : u = u' := by
  classical
  -- a shortest walk from `r` to a neighbor `w` of `c` with `dist r w ≤ dist r c` avoids `c`
  have aux : ∀ {w : V} (s : G.Walk r w), s.length = G.dist r w → G.Adj w c →
      G.dist r w ≤ G.dist r c → c ∉ s.support := by
    intro w s hs hadj hle hc
    have hA := s.length_takeUntil_le_length hc
    have hB := SimpleGraph.dist_le (s.takeUntil c hc)
    have hspec := congrArg Walk.length (s.take_spec hc)
    rw [Walk.length_append] at hspec
    have hz : (s.dropUntil c hc).length = 0 := by omega
    exact hadj.ne (Walk.eq_of_length_eq_zero hz).symm
  obtain ⟨p, hp, hpl⟩ := hT.connected.exists_path_of_dist r u
  obtain ⟨q, hq, hql⟩ := hT.connected.exists_path_of_dist r u'
  have P1 : (p.concat h1).IsPath := hp.concat (aux p hpl h1 d1) h1
  have P2 : (q.concat h2).IsPath := hq.concat (aux q hql h2 d2) h2
  have heq : p.concat h1 = q.concat h2 :=
    Subtype.mk.inj ((hT.isAcyclic.subsingleton_path r c).elim ⟨_, P1⟩ ⟨_, P2⟩)
  obtain ⟨hv, -⟩ := Walk.concat_inj heq
  exact hv

/-- The children of `u` when the tree is rooted at `r`. -/
noncomputable def children {V : Type} (G : SimpleGraph V) [G.LocallyFinite] (r u : V) :
    Finset V :=
  (G.neighborFinset u).filter (fun c => G.dist r u < G.dist r c)

theorem mem_children {V : Type} (G : SimpleGraph V) [G.LocallyFinite] (r u c : V) :
    c ∈ children G r u ↔ G.Adj u c ∧ G.dist r u < G.dist r c := by
  unfold children
  rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]

theorem children_subset {V : Type} (G : SimpleGraph V) [G.LocallyFinite] (r u : V) :
    children G r u ⊆ G.neighborFinset u :=
  Finset.filter_subset _ _

/-- Distinct vertices have disjoint child sets. -/
theorem children_disjoint {V : Type} {G : SimpleGraph V} [G.LocallyFinite] (hT : G.IsTree)
    (r : V) {u u' : V} (hne : u ≠ u') : Disjoint (children G r u) (children G r u') := by
  rw [Finset.disjoint_left]
  intro c hc hc'
  rw [mem_children] at hc hc'
  exact hne (closer_unique hT r hc.1 hc'.1 hc.2.le hc'.2.le)

/-- At most one neighbor of `u` is not a child of `u`. -/
theorem card_le_card_children_add_one {V : Type} {G : SimpleGraph V} [G.LocallyFinite]
    (hT : G.IsTree) (r u : V) :
    (G.neighborFinset u).card ≤ (children G r u).card + 1 := by
  have h1 : ((G.neighborFinset u).filter (fun c => ¬ G.dist r u < G.dist r c)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset, not_lt] at ha hb
    exact closer_unique hT r ha.1.symm hb.1.symm ha.2 hb.2
  have h2 := Finset.card_filter_add_card_filter_not (s := G.neighborFinset u)
    (fun c => G.dist r u < G.dist r c)
  calc (G.neighborFinset u).card
      = (children G r u).card
          + ((G.neighborFinset u).filter (fun c => ¬ G.dist r u < G.dist r c)).card := h2.symm
    _ ≤ (children G r u).card + 1 := Nat.add_le_add_left h1 _

/-- Every neighbor of the root is a child of the root. -/
theorem children_root {V : Type} {G : SimpleGraph V} [G.LocallyFinite] (hT : G.IsTree)
    (r : V) : children G r r = G.neighborFinset r := by
  unfold children
  apply Finset.filter_true_of_mem
  intro c hc
  rw [SimpleGraph.mem_neighborFinset] at hc
  rw [SimpleGraph.dist_self]
  exact hT.connected.pos_dist_of_ne hc.ne

end OMA.P230200760

open OMA.P230200760

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_00760.main := by
  intro V _ G _ d hd hT hdeg J hJ
  obtain ⟨r, hr⟩ := hJ
  -- every child of a vertex of `J` lies in the open neighborhood of `J`
  have hsub : J.biUnion (children G r) ⊆ J.biUnion (fun u => G.neighborFinset u) :=
    Finset.biUnion_mono (fun u _ => children_subset G r u)
  have hfin := Finset.card_le_card hsub
  -- the child sets are pairwise disjoint
  have hdisj : (J : Set V).PairwiseDisjoint (children G r) :=
    fun u _ u' _ hne => children_disjoint hT r hne
  rw [Finset.card_biUnion hdisj] at hfin
  -- the root has `d` children and every other vertex has at least `d - 1`
  have hroot : (children G r r).card = d := by
    rw [children_root hT r]
    exact hdeg r
  have hlow : ∀ u ∈ J.erase r, d - 1 ≤ (children G r u).card := by
    intro u _
    have h := card_le_card_children_add_one hT r u
    have h3 : (G.neighborFinset u).card = d := hdeg u
    omega
  have hsum := Finset.card_nsmul_le_sum (J.erase r) (fun u => (children G r u).card) (d - 1) hlow
  rw [smul_eq_mul] at hsum
  have hsplit := Finset.add_sum_erase J (fun u => (children G r u).card) hr
  have hJc : (J.erase r).card + 1 = J.card := Finset.card_erase_add_one hr
  have hmul : (d - 1) * J.card = (J.erase r).card * (d - 1) + (d - 1) := by
    rw [← hJc]
    ring
  omega
