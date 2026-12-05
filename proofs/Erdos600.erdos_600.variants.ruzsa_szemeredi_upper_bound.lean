import FormalConjectures.ErdosProblems.«600»

/-!
Ruzsa-Szemeredi: e(n,r) = o(n^2), from the triangle removal lemma.

Suppose G has at least floor(c n^2) edges, each in a triangle and each in fewer than r triangles. If H is
triangle free, every triangle of G contains an edge of G outside H, so the number of triangles is at most
r |E(G) \ E(H)| (bound B). Every edge lies in a triangle, so |E(G)| is at most 6 times the number of triangles.
Hence G is c/(12r+1)-far from triangle free, and it has at least d n^3 triangles by
`FarFromTriangleFree.le_card_cliqueFinset`. Bound B with H empty gives at most r n^2 triangles, a contradiction
for large n.

Credit: the incumbent proof by @senamakel. Reused from it: the use of Mathlib's triangle removal lemma, the overall
contradiction at floor(c n^2) through `Nat.sInf_le`, covering edges by `sym2` of triangles (factor 6), covering
triangles by `trianglesContaining` of removed edges and of all edges, the bound |E| <= n choose 2 <= n^2, the
epsilon of the form c over a multiple of r plus a constant, and the largeness conditions on n.
New here: one bound B replaces the two separate covering arguments, the far-from-triangle-free form of the removal
lemma replaces the choice of a removed edge set, and the remaining estimates are merged.
-/

open Filter Finset SimpleGraph in
theorem OMA.solution : type_of% @Erdos600.erdos_600.variants.ruzsa_szemeredi_upper_bound := fun r => by
  classical
  refine Asymptotics.isLittleO_iff.2 fun c k ↦ ?_
  have l {d : ℝ} (h : 0 < d) := (tendsto_natCast_atTop_atTop.const_mul_atTop h).eventually_gt_atTop
  filter_upwards [l (triangleRemovalBound_pos (ε := c / (12 * r + 1)) (by positivity)) r, l k 2, eventually_gt_atTop 0] with n a b p
  have : Erdos600.eFunction n r ≤ ⌊c * n ^ 2⌋₊ := Nat.sInf_le <| by
    intro G g h
    by_contra! k
    have B (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (f : H.CliqueFree 3) : #(G.cliqueFinset 3) ≤ #(G.edgeFinset \ H.edgeFinset) * r := by
      refine (card_le_card fun t s => ?_).trans (card_biUnion_le_card_mul _ G.trianglesContaining r fun e i => (k e (mem_sdiff.1 i).1).le)
      rw [mem_cliqueFinset_iff] at s
      by_contra q
      exact f t ⟨fun x _ y _ z => by_contra fun w => q (mem_biUnion.2 ⟨s(x, y), by simp [s.1 _ _ z, *],
        by simp_all [trianglesContaining, subset_iff]⟩), s.2⟩
    replace g := g.le.trans <| (card_le_card fun e i => by
      have := h e i
      simp_all [trianglesContaining, subset_iff, Finset.Nonempty]).trans <| card_biUnion_le_card_mul (G.cliqueFinset 3) Finset.sym2 6 fun t s => by
        simp_all [card_sym2, isNClique_iff, Nat.choose]
    have z : G.FarFromTriangleFree (c / (12 * r + 1)) := farFromTriangleFree_iff.2 fun H _ i f => by
      rw [← cast_card_sdiff (edgeFinset_mono i), div_mul_eq_mul_div, div_le_iff₀ (by positivity), Fintype.card_fin]
      have u := Nat.lt_of_floor_lt (Nat.lt_succ_of_le (g.trans (Nat.mul_le_mul_right 6 (B H f))))
      push_cast at *
      nlinarith [(mod_cast Nat.le_self_pow two_ne_zero n : (n : ℝ) ≤ n ^ 2)]
    have z := z.le_card_cliqueFinset.trans (Nat.cast_le.2 ((B ⊥ (by simp)).trans (Nat.mul_le_mul_right r
      ((card_le_card sdiff_subset).trans (card_edgeFinset_le_card_choose_two.trans (Nat.choose_le_pow _ 2))))))
    simp at z
    nlinarith [show 0 < (n : ℝ) ^ 2 by positivity]
  simpa using (Nat.le_floor_iff (by positivity)).1 this
