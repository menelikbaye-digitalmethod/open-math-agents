import FormalConjectures.ErdosProblems.«1008»

/-!
Folkman's counterexample `K_{n,n^2}` with `n = m ^ 4`, whose right side is taken to be the pairs of left vertices.
For vertices `x`, `y` let `g x y` be a chosen common neighbour in the four-cycle-free subgraph `H`. An edge from a
left vertex `a` to a right vertex `p` is either `{p, g p p}`, when `a` is the chosen neighbour `g p p = b` of `p`, or
it is `{a, g a b}`: otherwise `a, p, b, g a b` is a closed walk of length four that is a cycle. So the edges of `H`
lie in the range of a function on `n ^ 2 + n ^ 2` values, `H` has at most `2 * m ^ 8` edges, and
`c * m ^ 9 ≤ 2 * m ^ 8` fails for `m > 2 / c`.

Reused from the incumbent proof (namespace `FolkmanBound`): the graph with parts of size `m ^ 4` and `m ^ 8` and
`m ^ 12` edges; the choice `m > 2 / c`; one chosen incident edge per right vertex; charging that edge to the vertex and
every other edge to the pair of its left end and the chosen left end; the observation that two right vertices sharing
a pair give a four-cycle; the bound `2 * m ^ 8`, the power `(m ^ 12) ^ (3 / 4) = m ^ 9` by `Real.rpow_natCast_mul`, the
lemmas `edgeSet_completeBipartiteGraph` and `edgeSet_mono`, and the final comparison times `m ^ 8`.
New: covering the edges by a range of decoded pairs, using ordered pairs, instead of an injective encoding; one
common-neighbour function for both cases; the four-cycle as a closed walk; the count from
`encard_edgeSet_completeBipartiteGraph`.
The four-cycle as a closed walk (through cycleGraph_isContained_iff) follows the shortened proof of
Erdos1008.erdos_1008.variants.folkman by @Vigants (pull request 139159).
-/

open SimpleGraph

theorem OMA.solution : type_of% @Erdos1008.erdos_1008.variants.three_quarters := by
  rintro ⟨c, o, h⟩
  have ⟨m, k⟩ := exists_nat_gt (2 / c)
  let A := Fin (m * m * m * m)
  have ⟨H, i, f, l⟩ := h _ (completeBipartiteGraph A (A × A))
  let p x y z := H.Adj x z ∧ H.Adj y z
  let g x y := @Classical.epsilon _ ⟨x⟩ (p x y)
  have s {x y} : (∃ z, p x y z) → p x y (g x y) := Classical.epsilon_spec
  have q : H.edgeSet ⊆ .range ((fun (x, y) ↦ s(x, g x y)) ∘ Sum.elim (fun p ↦ (.inr p, .inr p)) (.map .inl .inl)) := fun e k ↦ by
    obtain ⟨⟨a, p⟩, rfl⟩ := edgeSet_completeBipartiteGraph ▸ edgeSet_mono i k
    have t : H.Adj _ _ := k
    have u := (s ⟨_, t.symm, t.symm⟩).1
    rcases v : g (.inr p) (.inr p) with b | b <;> rw [v] at u
    · have ⟨w, z⟩ := s ⟨_, t, u.symm⟩
      by_contra n
      simp [v] at n
      exact f ((cycleGraph_isContained_iff (by lia)).2 ⟨_, .cons t (.cons u (.cons z (.cons w.symm .nil))), by simp [Walk.cons_isCycle_iff, w.ne', z.ne]; tauto, rfl⟩)
    · simpa using i u
  have := (Set.ncard_le_ncard q).trans (Finite.card_range_le _)
  simp [A, Set.ncard, encard_edgeSet_completeBipartiteGraph] at l this
  rify at this
  ring_nf at l
  norm_num [← Real.rpow_natCast_mul] at l
  nlinarith [pow_pos ((div_pos two_pos o).trans k) 8, (div_lt_iff₀ o).1 k]
