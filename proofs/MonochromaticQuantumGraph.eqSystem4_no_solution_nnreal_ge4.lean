import FormalConjectures.Paper.MonochromaticQuantumGraph

-- Problem: Monochromatic quantum graphs (inherited vertex colorings) — eqSystem4 no solution nnreal ge4
-- Upstream: formal-conjectures FormalConjectures/Paper/MonochromaticQuantumGraph.lean:346 (declaration MonochromaticQuantumGraph.eqSystem4_no_solution_nnreal_ge4)
-- Credit: @philipsaint (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof idea. On four vertices there are three perfect matchings, so the perfect matching sum is
a sum of three products of two edge weights. For each colour `c` the monochromatic sum is `1`,
so one of the three matchings has both its `c`-coloured edges of positive weight. With at least
four colours, two colours `c ≠ d` use the same matching. Mixing them (colour `c` on one edge
of that matching and `d` on the other) gives a non-monochromatic colouring whose sum contains a
positive product, while all weights are nonnegative, contradicting that this sum is `0`.
-/

open MonochromaticQuantumGraph in
open scoped NNReal in
theorem OMA.solution : type_of% @MonochromaticQuantumGraph.eqSystem4_no_solution_nnreal_ge4 := by
  intro D hD ⟨W, hW⟩
  obtain ⟨c, d, hcd, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun c : Fin D => if W (mkEdge 0 1 c c) * W (mkEdge 2 3 c c) ≠ 0 then (0 : Fin 3) else
      if W (mkEdge 0 2 c c) * W (mkEdge 1 3 c c) ≠ 0 then 1 else 2) (by simp; omega)
  have h1 := hW ![c, c, d, d]
  have h2 := hW ![c, d, c, d]
  have h3 := hW ![c, d, d, c]
  have h4 := hW fun _ => c
  have h5 := hW fun _ => d
  simp [pmSumN, pmSumList, pmSumListAux, vertices, List.erase, allEqual, allEqualList,
    hcd, hcd.symm] at h1 h2 h3 h4 h5
  grind
