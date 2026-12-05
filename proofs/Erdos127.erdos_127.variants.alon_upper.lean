import FormalConjectures.ErdosProblems.«127»

/-!
Alon's upper bound, by disjoint unions of cliques. By strong recursion, for each `m` the lemma `Q` builds a
graph with `m` edges: the largest clique `K_n` with at most `m` edges, plus the graph already built for the
`r < n` remaining edges. Each clique costs at most `n ^ 2` in four times the cut, so a bipartite subgraph `H`
has `4 * e(H) ≤ 2 * m + h`, where `h ^ 2 ≤ 32 * m` and `(h - n) ^ 2 ≤ 32 * r`.

Reused from the incumbent proof: a disjoint sum of cliques with greedily chosen sizes as the extremal graph;
the existence of the greedy decomposition by induction on the number of edges; counting the edges of a sum by
`edgeSetSumEquiv`; splitting a bipartite subgraph of the sum by `comap` along `Sum.inl` and `Sum.inr`; the clique
bound `IsBipartite.four_mul_encard_edgeSet_le` and its cast to naturals; the edge count of a clique as a binomial
coefficient with `Nat.cast_choose_two`; `csSup_le'`; the square root bound by `Real.le_sqrt_of_sq_le`; and the
final step comparing fourth powers by `le_of_pow_le_pow_left₀` and `Real.rpow_mul_natCast`.
New here: one recursive construction with the invariant on `h` replaces the two explicit levels and the star.
-/

open SimpleGraph

lemma Q : ∀ m : ℕ, ∃ (n r h : ℕ) (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      2 * m + n = n ^ 2 + 2 * r ∧ r < n ∧ h ^ 2 ≤ 32 * m ∧ (h - n) ^ 2 ≤ 32 * r ∧
      Nat.card G.edgeSet = m ∧ ∀ H ≤ G, H.IsBipartite → 4 * Nat.card H.edgeSet ≤ 2 * m + h
  | 0 => ⟨1, 0, 0, Empty, inferInstance, ⊥, by simp [Set.eq_empty_of_isEmpty]⟩
  | m + 1 => by
    obtain ⟨n, r, e, l, o⟩ : ∃ n r, 2 * (m + 1) + n = n ^ 2 + 2 * r ∧ r < n ∧ 1 < n := by
      obtain ⟨n, r, _, _, _, _, e, l, _⟩ := Q m
      exact if h : r + 1 < n then ⟨n, r + 1, by omega⟩ else ⟨n + 1, 0, by grind⟩
    have : r < m + 1 := by nlinarith
    obtain ⟨_, _, t, W, _, G, _, _, a, _, b, q⟩ := Q r
    have : t + 6 ≤ 6 * n := by nlinarith
    refine ⟨n, r, n + t, Fin n ⊕ W, inferInstance, ⊤ ⊕g G, e, l, by nlinarith, by simpa, ?_, fun H i j => ?_⟩
    · rw [Nat.card_congr edgeSetSumEquiv, Nat.card_sum, b, Nat.card_coe_set_eq, edgeSet_top, Sym2.ncard_diagSet_compl, Nat.card_fin]
      qify [Nat.cast_choose_two] at e ⊢
      linarith
    obtain ⟨A, B, rfl⟩ : ∃ A B, H = A ⊕g B := ⟨H.comap .inl, H.comap .inr, by
      ext x y; have := @i x y; cases x <;> cases y <;> simp_all⟩
    have h : 4 * (Nat.card A.edgeSet : ℕ∞) ≤ n ^ 2 := by simpa using IsBipartite.four_mul_encard_edgeSet_le j.of_sum_left
    have := q B (fun _ _ => @i (.inr _) (.inr _)) j.of_sum_right
    norm_cast at h
    rw [Nat.card_congr edgeSetSumEquiv, Nat.card_sum]
    omega

theorem OMA.solution : type_of% @Erdos127.erdos_127.variants.alon_upper := by
  refine ⟨8, fun m => le_of_pow_le_pow_left₀ four_ne_zero (by positivity) ?_⟩
  obtain ⟨n, r, h, V, _, G, e, l, _, a, b, q⟩ := Q m
  have : Erdos127.f m ^ 2 ≤ 32 * r := (Nat.pow_le_pow_left (csSup_le' fun k u => by
    obtain ⟨H, i, j, c⟩ := u V G b
    have q : _ * H.edgeSet.ncard ≤ _ := q H i j
    have : 4 * k + n ≤ h + 1 := by
      rify at e q ⊢
      linarith [Real.le_sqrt_of_sq_le (by linarith : (2 * n - 1 : ℝ) ^ 2 ≤ 8 * m + 1)]
    omega) 2).trans a
  rw [mul_pow, ← Real.rpow_mul_natCast (by simp)]
  norm_num
  norm_cast
  nlinarith
