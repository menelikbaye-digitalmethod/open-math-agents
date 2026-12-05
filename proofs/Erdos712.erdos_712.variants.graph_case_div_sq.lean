import FormalConjectures.ErdosProblems.«712»

/-! Put `k = s + 2`. The extremal number equals the edge count of `turanGraph n (s + 1)`: a family `H` is
the image under the injective map `Sym2.toFinset` of the edges of a simple graph, and Mathlib's Turán
maximality of the Turán graph compares them. The edge count times `2 (s + 1)` is within a constant of
`s n ^ 2`, so the ratio is squeezed between `c - C / n ^ 2` and `c`.

Reused from the incumbent: the overall plan (biject 2-uniform hypergraphs with simple graphs via images of
edge sets under `Sym2.toFinset`, prove equality with the Turán graph's edge count by `le_antisymm`, squeeze by
`n ^ 2`), the clique/complete subhypergraph translation in both directions, the rewriting of the limit as
`(r - 1) / (2 r)`, the lower squeeze function `c - C / n ^ 2`, the upper bound from
`mul_card_edgeFinset_turanGraph_le`, and the lower bound from `card_edgeFinset_turanGraph` with
`n % r < r` and the remainder bound for natural division.
New: `Sym2.toFinset` is injective on all of `Sym2` (no diagonal case analysis), only a one-sided image bound
via `fromEdgeSet` for the upper direction, `isTuranMaximal_turanGraph` for both directions, and the
substitution `k = s + 2` with the estimates done directly in `ℕ`. -/

open Filter Finset SimpleGraph

theorem OMA.solution : type_of% @Erdos712.erdos_712.variants.graph_case_div_sq := by
  intro k hk
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have E n : Hypergraph.cliqueExtremalNumber n 2 (s + 2) = #(turanGraph n (s + 1)).edgeFinset := by
    classical
    have i : (Sym2.toFinset (α := Fin n)).Injective := fun x y h ↦ Sym2.ext fun a ↦ by
      simpa using Finset.ext_iff.1 h a
    have M := isTuranMaximal_turanGraph (n := n) s.succ_pos
    unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
    refine le_antisymm (Finset.sup_le fun H h ↦ ?_)
      ((card_image_of_injective _ i).symm.trans_le ?_)
    · simp only [mem_filter, mem_powerset] at h
      refine .trans ?_ (M.2 (G' := fromEdgeSet {z | z.toFinset ∈ H}) fun S q ↦ h.2
        ⟨S, q.2, fun e j ↦ ?_⟩)
      · refine (card_le_card fun e j ↦ ?_).trans (card_image_le (f := Sym2.toFinset))
        obtain ⟨u, v, w, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 (h.1 j)).2
        exact mem_image.2 ⟨s(u, v), by simp [*, Sym2.toFinset_mk_eq], Sym2.toFinset_mk_eq⟩
      · obtain ⟨a, c⟩ := mem_powersetCard.1 j
        obtain ⟨u, v, w, rfl⟩ := card_eq_two.1 c
        simpa [w, Sym2.toFinset_mk_eq] using q.1 (a (by simp)) (a (by simp)) w
    refine le_sup (f := card) ?_
    simp only [mem_filter, mem_powerset]
    refine ⟨fun e h ↦ ?_, fun ⟨S, c, h⟩ ↦ M.1 S ⟨fun u _ v _ w ↦ ?_, c⟩⟩
    · obtain ⟨z, j, rfl⟩ := mem_image.1 h
      simp [Sym2.card_toFinset_of_not_isDiag _ (not_isDiag_of_mem_edgeFinset j)]
    · simpa using (i.mem_finset_image (a := s(u, v))).1
        (h (by simp_all [insert_subset_iff, Sym2.toFinset_mk_eq]))
  simp_rw [E]
  rw [show 1 / 2 * (1 - 1 / (((s + 2 : ℕ) : ℝ) - 1)) = s / (2 * (s + 1)) by
    have : (s + 1 : ℝ) ≠ 0 := by positivity
    push_cast; grind]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by
    simpa using (tendsto_const_div_pow (s * (s + 1) + 1) 2 two_ne_zero).const_sub _)
    tendsto_const_nhds ?_ ?_ <;>
    (filter_upwards [eventually_gt_atTop 0] with n hn
     try rw [sub_le_iff_le_add, ← add_div]
     rw [div_le_div_iff₀ (by positivity) (by positivity)]
     norm_cast)
  · rw [card_edgeFinset_turanGraph, Nat.add_sub_cancel]
    have j : n ^ 2 ≤ n ^ 2 - (n % (s + 1)) ^ 2 + (s + 1) ^ 2 := by
      have := Nat.pow_le_pow_left (n.mod_lt s.add_one_pos).le 2
      omega
    nlinarith [Nat.mul_le_mul_left s j, Nat.zero_le (s * (s + 1) ^ 2),
      Nat.lt_mul_div_succ ((n ^ 2 - (n % (s + 1)) ^ 2) * s) (by omega : 0 < 2 * (s + 1))]
  · simpa [mul_comm] using mul_card_edgeFinset_turanGraph_le (n := n) (r := s + 1)
