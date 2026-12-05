import FormalConjectures.ErdosProblems.«743»

-- Reduction Erdos743.erdos_743.variants.bounded_degree.R3 of Erdős Problem 743 — bounded degree
-- Credit: @muhuuh
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Bounded degree tree packing: iterative absorption plus the absorbing assignment

This follows the strategy of Joos, Kim, Kühn and Osthus, *Optimal packings of bounded degree
trees* (JEMS 2019, arXiv:1606.03953), outlined in their Section 2.1: iterative absorption into a
small vortex set, finished by an absorbing step that hands the last uncovered edges to removed
leaves. The two parts become the two hypotheses.

* `H1`, everything up to the absorbing step. A small vortex set `A` of host vertices and a set `J`
  of absorbing trees are fixed. For each `k ∈ J` a leaf `ℓ k` of `T k` is removed, and the rest of
  `T k` is embedded so that the neighbour `z k` of the leaf lands in `A` and no other vertex does.
  All other trees are embedded completely. The embedded graphs are pairwise edge-disjoint, and the
  graph `L` of uncovered pairs inside `A` stays dense, with at least `#J` edges. Since the edge
  counts of `T_2, ..., T_n` add up to `n.choose 2`, the condition `#J ≤ #L.edgeFinset` forces every
  pair that leaves `A` to be covered and `L` to have exactly `#J` edges.
  `H1` is a genuine weakening of the target: the target gives `H1` with `A = ∅` and `J = ∅`.
* `H2`, the absorbing step (in the paper: an orientation of the leftover with prescribed
  out-degrees, Section 9). Every uncovered edge of `L` is given to a different absorbing tree, at
  the vertex `f k (z k)` where its missing leaf hangs. It is a Hall-type statement about a dense
  graph and balanced loads, and it mentions no trees.

`main` performs the surgery: each absorbing tree gets its leaf back, mapped to the other end of
the edge `H2` assigns to it. The new maps stay injective (the new leaf image lies in `A`, the old
vertices other than `z k` lie outside `A`), and the leaf edges are distinct edges of `L`, which no
embedded graph covers, so the packing stays edge-disjoint.
-/

namespace OMA.R_Erdos743_erdos_743_variants_bounded_degree_R3

open Finset SimpleGraph
open scoped Classical

/-- An edge of a tree with a leaf put back: either an old edge (the leaf edge removed) or the new
leaf edge `s(f z, y)`. -/
private lemma r3_edge_cases {k n : ℕ} (T : SimpleGraph (Fin k)) (ℓ z : Fin k) (f : Fin k → Fin n)
    (y : Fin n) (hleaf : ∀ w, T.Adj ℓ w ↔ w = z) {u v : Fin n}
    (h : (T.map (Function.update f ℓ y)).Adj u v) :
    ((T.deleteEdges {s(ℓ, z)}).map f).Adj u v ∨ s(u, v) = s(f z, y) := by
  obtain ⟨huv, a, b, hab, rfl, rfl⟩ := h
  have hzl : z ≠ ℓ := fun h => (hleaf z).2 rfl |>.ne h.symm
  by_cases ha : a = ℓ
  · subst ha
    have hb : b = z := (hleaf b).1 hab
    subst hb
    right
    rw [Function.update_self, Function.update_of_ne hzl, Sym2.eq_swap]
  · by_cases hb : b = ℓ
    · subst hb
      have ha' : a = z := (hleaf a).1 hab.symm
      subst ha'
      right
      rw [Function.update_self, Function.update_of_ne hzl]
    · left
      rw [Function.update_of_ne ha, Function.update_of_ne hb] at huv ⊢
      refine ⟨huv, a, b, ?_, rfl, rfl⟩
      refine (deleteEdges_adj).2 ⟨hab, ?_⟩
      intro hmem
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
      rcases hmem with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact ha h1
      · exact hb h2

/-- A tree outside `J` (marked by `ℓ = z`) loses no edge. -/
private lemma r3_deleteEdges_diag {k : ℕ} (T : SimpleGraph (Fin k)) (z : Fin k) :
    T.deleteEdges {s(z, z)} = T := by
  ext a b
  rw [deleteEdges_adj]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    intro hmem
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem
    rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h.ne (h1.trans h2.symm)
    · exact h.ne (h1.trans h2.symm)

/-- Packing up to the absorbing step (Joos, Kim, Kühn and Osthus, Section 2.1). For trees of maximum
degree at most `d` and all large `n`, the trees `T_2, ..., T_n` can be embedded edge-disjointly into
`K_n`, except that each absorbing tree `T k`, `k ∈ J`, misses its leaf `ℓ k` (whose only neighbour
is `z k`; `ℓ k = z k` marks a tree outside `J`, which loses nothing). Each absorbing tree meets the
vortex set `A` exactly in the image of `z k`; these images are spread evenly over `A`; the graph
`L` of uncovered pairs inside `A` has minimum degree at least `7/8 (#A - 1)` and at least `#J`
edges.

Why it holds: for `d ≤ 1` and `n ≥ 3` there are no such trees. For `d ≥ 2` take `#A = a` odd and
about `n^(1/3)`, and `C(a,2)` absorbing trees with `n/4 ≤ k ≤ n/2`, each vertex of `A` receiving
`(a-1)/2` of them; embed them greedily (only `z k` in `A`), which uses `O(n^(2/3))` edges at any
vertex. What is left after removing these trees and all pairs inside `A` is `(ε,1)`-quasirandom
and has exactly as many edges as the remaining trees, among which at least `(1/2+δ) n` have between
`δ n` and `(1-δ) n` vertices. Their main Theorem 1.7 decomposes it into the remaining trees, which
leaves `L` = all pairs inside `A`, with `C(a,2) = #J` edges. -/
def H1 : Prop :=
  ∀ d : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ T : (k : ℕ) → SimpleGraph (Fin k),
    (∀ k ∈ Set.Icc 2 n, (T k).IsTree ∧ (T k).maxDegree ≤ d) →
    ∃ (A : Finset (Fin n)) (J : Finset (Set.Icc 2 n)) (ℓ z : (k : Set.Icc 2 n) → Fin k)
      (f : (k : Set.Icc 2 n) → Fin k → Fin n),
      (∀ k, Function.Injective (f k)) ∧
      (∀ k ∈ J, (∀ w, (T k).Adj (ℓ k) w ↔ w = z k) ∧ f k (z k) ∈ A ∧
        ∀ v, v ≠ ℓ k → v ≠ z k → f k v ∉ A) ∧
      (∀ k ∉ J, ℓ k = z k) ∧
      (∀ k l : Set.Icc 2 n, (k : ℕ) < l →
        Disjoint (((T k).deleteEdges {s(ℓ k, z k)}).map (f k)).edgeSet
          (((T l).deleteEdges {s(ℓ l, z l)}).map (f l)).edgeSet) ∧
      let L : SimpleGraph (Fin n) :=
        (⨆ k : Set.Icc 2 n, ((T k).deleteEdges {s(ℓ k, z k)}).map (f k))ᶜ ⊓
          SimpleGraph.fromRel (fun u v => u ∈ A ∧ v ∈ A)
      (∀ u ∈ A, 7 * (#A - 1) ≤ 8 * L.degree u) ∧
      (∀ u ∈ A, 7 * (#A - 1) ≤ 16 * #{k ∈ J | f k (z k) = u} ∧
        16 * #{k ∈ J | f k (z k) = u} ≤ 9 * (#A - 1)) ∧
      #J ≤ #L.edgeFinset

/-- The absorbing assignment (the role of the orientation lemma in Joos, Kim, Kühn and Osthus,
Section 9). Let `L` be a graph inside a vertex set `A` with minimum degree at least `7/8 (#A - 1)`
on `A`, and let every index `j ∈ J` sit at a vertex `x j ∈ A`, each vertex of `A` carrying between
`7/16 (#A - 1)` and `9/16 (#A - 1)` indices. If `L` has at least `#J` edges, then the indices can be
given pairwise different edges of `L`, each containing the vertex of its index.

Why it holds (Hall's theorem, `a = #A`): let `U` be the vertices of a set of indices, `u = #U`. If
`u - 1 ≤ 5/8 (a - 1)`, the edges meeting `U` number at least `u (7/8 (a-1)) - u (u-1)/2`, which is
at least `u (9/16 (a-1))`, the most indices `U` carries. Otherwise `W = A \ U` has fewer than
`3/8 (a-1)` vertices, carries at least `#W (7/16 (a-1)) ≥ #W (#W-1)/2` indices, and the edges
missing `U` lie inside `W`; with `#J ≤ #L.edgeFinset` this gives Hall's condition again. -/
def H2 : Prop :=
  ∀ (n : ℕ) (ι : Type) (J : Finset ι) (A : Finset (Fin n)) (L : SimpleGraph (Fin n)) (x : ι → Fin n),
    (∀ u v, L.Adj u v → u ∈ A) →
    (∀ u ∈ A, 7 * (#A - 1) ≤ 8 * L.degree u) →
    (∀ j ∈ J, x j ∈ A) →
    (∀ u ∈ A, 7 * (#A - 1) ≤ 16 * #{j ∈ J | x j = u} ∧ 16 * #{j ∈ J | x j = u} ≤ 9 * (#A - 1)) →
    #J ≤ #L.edgeFinset →
    ∃ y : ι → Fin n, (∀ j ∈ J, L.Adj (x j) (y j)) ∧ Set.InjOn (fun j => s(x j, y j)) J

theorem main : H1 → H2 → type_of% @Erdos743.erdos_743.variants.bounded_degree := by
  intro h1 h2 d
  obtain ⟨N, hN⟩ := h1 d
  refine ⟨N, fun n hn T hT => ?_⟩
  obtain ⟨A, J, ℓ, z, f, hinj, hJ, hnJ, hdisj, hrest⟩ := hN n hn T hT
  set C : SimpleGraph (Fin n) :=
    ⨆ k : Set.Icc 2 n, ((T k).deleteEdges {s(ℓ k, z k)}).map (f k) with hC
  set L : SimpleGraph (Fin n) := Cᶜ ⊓ SimpleGraph.fromRel (fun u v => u ∈ A ∧ v ∈ A) with hL
  obtain ⟨hdeg, hload, hcard⟩ := hrest
  have hLadj : ∀ u v, L.Adj u v ↔ (u ≠ v ∧ ¬ C.Adj u v) ∧ (u ∈ A ∧ v ∈ A) := by
    intro u v
    rw [hL, inf_adj, compl_adj, fromRel_adj]
    constructor
    · rintro ⟨h, -, (hr | hr)⟩
      · exact ⟨h, hr⟩
      · exact ⟨h, hr.2, hr.1⟩
    · rintro ⟨h, hr⟩
      exact ⟨h, h.1, Or.inl hr⟩
  have hLA : ∀ u v, L.Adj u v → u ∈ A := fun u v h => ((hLadj u v).1 h).2.1
  obtain ⟨y, hyL, hyinj⟩ := h2 n (Set.Icc 2 n) J A L (fun k => f k (z k)) hLA
    (by convert hdeg) (fun k hk => (hJ k hk).2.1) (by convert hload)
    (by convert hcard)
  -- the new maps: absorbing trees get their leaf back
  let g : (k : Set.Icc 2 n) → Fin k → Fin n := fun k =>
    if k ∈ J then Function.update (f k) (ℓ k) (y k) else f k
  -- every edge of a new image is an old (trimmed) edge, or the leaf edge of an absorbing tree
  have hcases : ∀ (k : Set.Icc 2 n) (u v : Fin n), ((T k).map (g k)).Adj u v →
      (((T k).deleteEdges {s(ℓ k, z k)}).map (f k)).Adj u v ∨
        (k ∈ J ∧ s(u, v) = s(f k (z k), y k)) := by
    intro k u v h
    by_cases hk : k ∈ J
    · have hgk : g k = Function.update (f k) (ℓ k) (y k) := if_pos hk
      rw [hgk] at h
      rcases r3_edge_cases (T k) (ℓ k) (z k) (f k) (y k) (hJ k hk).1 h with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨hk, h'⟩
    · have hgk : g k = f k := if_neg hk
      rw [hgk] at h
      left
      rw [hnJ k hk, r3_deleteEdges_diag]
      exact h
  -- trimmed images are covered by `C`
  have hcov : ∀ (k : Set.Icc 2 n) (u v : Fin n),
      (((T k).deleteEdges {s(ℓ k, z k)}).map (f k)).Adj u v → C.Adj u v := by
    intro k u v h
    rw [hC, iSup_adj]
    exact ⟨k, h⟩
  -- leaf edges are edges of `L`, so no trimmed image covers them
  have hleafL : ∀ k ∈ J, ∀ u v : Fin n, s(u, v) = s(f k (z k), y k) → L.Adj u v := by
    intro k hk u v huv
    have hm : s(f k (z k), y k) ∈ L.edgeSet := (mem_edgeSet L).2 (hyL k hk)
    rw [← huv] at hm
    exact (mem_edgeSet L).1 hm
  refine ⟨g, ?_, ?_⟩
  · -- injectivity
    intro k
    by_cases hk : k ∈ J
    · have hgk : g k = Function.update (f k) (ℓ k) (y k) := if_pos hk
      rw [hgk]
      obtain ⟨hleaf, hzA, hout⟩ := hJ k hk
      have hyA : y k ∈ A := ((hLadj _ _).1 (hyL k hk)).2.2
      have hzy : f k (z k) ≠ y k := ((hLadj _ _).1 (hyL k hk)).1.1
      have hy_ne : ∀ b, b ≠ ℓ k → y k ≠ f k b := by
        intro b hb hyb
        by_cases hbz : b = z k
        · subst hbz
          exact hzy hyb.symm
        · exact hout b hb hbz (hyb ▸ hyA)
      intro a b hab
      by_cases ha : a = ℓ k
      · by_cases hb : b = ℓ k
        · rw [ha, hb]
        · subst ha
          rw [Function.update_self, Function.update_of_ne hb] at hab
          exact absurd hab (hy_ne b hb)
      · by_cases hb : b = ℓ k
        · subst hb
          rw [Function.update_self, Function.update_of_ne ha] at hab
          exact absurd hab.symm (hy_ne a ha)
        · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
          exact hinj k hab
    · have hgk : g k = f k := if_neg hk
      rw [hgk]
      exact hinj k
  · -- edge-disjointness
    intro k l hkl
    have hkl' : k ≠ l := fun h => (lt_irrefl (k : ℕ)) (h ▸ hkl)
    rw [Set.disjoint_left]
    intro e
    induction e using Sym2.ind with
    | _ u v =>
    intro hk hl
    have hk' := hcases k u v ((mem_edgeSet _).1 hk)
    have hl' := hcases l u v ((mem_edgeSet _).1 hl)
    rcases hk' with hk' | ⟨hkJ, hke⟩ <;> rcases hl' with hl' | ⟨hlJ, hle⟩
    · exact Set.disjoint_left.1 (hdisj k l hkl) ((mem_edgeSet _).2 hk') ((mem_edgeSet _).2 hl')
    · exact ((hLadj u v).1 (hleafL l hlJ u v hle)).1.2 (hcov k u v hk')
    · exact ((hLadj u v).1 (hleafL k hkJ u v hke)).1.2 (hcov l u v hl')
    · exact hkl' (hyinj (Finset.mem_coe.2 hkJ) (Finset.mem_coe.2 hlJ) (hke.symm.trans hle))

end OMA.R_Erdos743_erdos_743_variants_bounded_degree_R3
