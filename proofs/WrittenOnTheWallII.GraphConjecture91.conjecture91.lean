import FormalConjectures.WrittenOnTheWallII.GraphConjecture91

/-!
Counterexample: the path 0 - 1 - ... - 13 with the four chords 0-3, 4-6, 7-10, 11-13, that is two
4-cycles and two triangles, vertex disjoint, joined in a chain by bridges. The neighbourhood
independence numbers sum to 28, so l = 2. Deleting 6 and 13 leaves a graph coloured by parity, so
b is at least 12. A forest misses a vertex of each of the four disjoint cycles (block 2x/7 of vertex x),
so f is at most 10, and 12 exceeds 1 + 10 * 2 / 2.

Reused from the incumbent (original refutation by @Deldor14, earlier refactor by @MMexicann,
twelve-vertex counterexample from @thatoneguy006): the idea of vertex-disjoint squares joined in a chain
to clique blocks by bridges, vertices in ULift (Fin n), connectivity along the Hamiltonian path of
consecutive vertices, the parity colouring with le_csSup and the bound by t.card_le_univ,
indep_num_eq_computable with evaluation of the sum of neighbourhood independence numbers, csSup_le' with
isAcyclic_iff_free_cycleGraph and explicit embeddings of cycleGraph for the forest bound, and the
final comparison of b with 1 + f * ceil l / 2. New: the fourteen-vertex graph with K4 replaced by two
triangles, the uniform treatment of the four cycles by one formula, and the surjection
from the complement of the forest onto the four blocks.
-/

open SimpleGraph Finset

theorem OMA.solution : type_of% @WrittenOnTheWallII.GraphConjecture91.conjecture91 := fun h ↦ by
  have t {f x : ℕ} {c : ℤ} (q : f ≤ 10) (r : c ≤ 2) (p : 12 ≤ x) : 1 + (f : ℝ) * c / 2 < x := by
    rify at *; nlinarith
  exact (h (.comap (fun x : ULift (Fin 14) ↦ x.1.1)
      (.fromRel fun x y ↦ x + 1 = y ∨ 8 * x + y ∈ [3, 38, 87, 115]))
    ((pathGraph_connected 13).map ⟨.up, by simp [pathGraph_adj]; omega⟩ fun x ↦ ⟨x.1, rfl⟩)).not_gt
    (t (csSup_le' fun n ⟨s, a, e⟩ ↦ by
      have : #(range 4) ≤ #sᶜ := card_le_card_of_surjOn (2 * ·.1.1 / 7) fun k o ↦
        by_contra fun g ↦
          have o := mem_range.1 o
          isAcyclic_iff_free_cycleGraph.1 a (4 - k % 2) (by omega)
            ⟨⟨⟨fun i ↦ ⟨⟨4 * k - k / 2 + i, by omega⟩, by_contra fun m ↦
                g ⟨_, mem_compl.2 m, by simp; omega⟩⟩,
              by interval_cases k <;> simp [cycleGraph_adj'] <;> grind⟩,
              fun _ _ _ ↦ by injections; omega⟩⟩
      simp_all [card_compl]
      omega)
    (by
      simp [averageIndepNeighbors, indepNeighbors, indepNeighborsCard, indep_num_eq_computable,
        Int.ceil_le, div_le_iff₀]
      norm_cast)
    (le_csSup ⟨14, fun _ ⟨t, _, e⟩ ↦ e ▸ t.card_le_univ⟩
      ⟨{⟨6⟩, ⟨13⟩}ᶜ, ⟨fun v ↦ .ofNat 2 v.1.1, @(by decide)⟩, rfl⟩))
