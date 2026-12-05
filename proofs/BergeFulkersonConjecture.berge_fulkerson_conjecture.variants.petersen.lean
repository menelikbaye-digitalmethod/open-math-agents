import FormalConjectures.Wikipedia.BergeFulkersonConjecture

/-! Petersen's theorem via Tutte's condition and odd cuts.

Reused from the incumbent proof: the overall route (Tutte's theorem plus the bound that every odd
component of G - U sends at least 3 edges to U), the parity count showing an odd set in a cubic
graph has an odd cut, excluding a one-edge cut because that edge would be a bridge, disjointness of
the cuts of different components by a common vertex, edges leaving a component end in U via
`mem_coe_supp_of_adj`, and the upper bound 3 |U| on edge ends at U.

New here: everything is counted with darts. Two applications of one fiber count (darts starting in
S number 3 |S|) and one bipartite double count replace the edge-set definitions and their lemmas;
parity is a single sign-free involution (dart reversal) on a sum in ZMod 2 instead of the handshake
lemma on an induced graph; the bridge step uses `Walk.exists_boundary_dart` instead of an induction
on walks. -/

open Finset SimpleGraph

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.petersen := by
  intro V _ _ G _ h b
  classical
  have f (S : Set V) : #{d : G.Dart | d.fst ∈ S} = S.ncard * 3 := by
    rw [Set.ncard_eq_toFinset_card', card_eq_sum_card_fiberwise (f := (·.fst)) (t := S.toFinset) (by simp [Set.MapsTo])]
    refine sum_const_nat fun v _ => ?_
    rw [← h v, ← dart_fst_fiber_card_eq_degree]
    congr 1
    aesop
  refine tutte.2 fun U => ?_
  let C := ((⊤ : G.Subgraph).deleteVerts U).coe
  let S (c : C.ConnectedComponent) := Subtype.val '' c.supp
  have H := card_mul_le_card_mul (s := C.oddComponents.toFinset) (t := {d : G.Dart | d.fst ∈ U}) (m := 3) (n := 1) (fun c d => d.snd ∈ S c) (fun c i => by
      have a (d : G.Dart) (i : d.snd ∈ S c) : d.fst ∈ S c ↔ d.fst ∉ U := by
        have := d.adj.symm
        exact ⟨by aesop, fun _ => c.mem_coe_supp_of_adj i (by simpa) (by aesop)⟩
      have := sum_involution (s := univ) (f := fun d : G.Dart => (if d.fst ∈ S c then 1 else 0) + if d.fst ∈ U ∧ d.snd ∈ S c then 1 else (0 : ZMod 2))
        (fun d _ => d.symm) (fun d _ => by
          have := a d
          have := a d.symm
          have : (1 + 1 : ZMod 2) = 0 := rfl
          simp only [Dart.symm] at *
          grind) (fun d _ _ => d.symm_ne) (by simp) (by simp)
      simp only [sum_add_distrib, sum_boole, f] at this
      rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff_even, Set.ncard_image_of_injective _ Subtype.val_injective] at this
      have : #{d : G.Dart | d.fst ∈ U ∧ d.snd ∈ S c} ≠ 1 := fun k => by
        obtain ⟨e, k⟩ := card_eq_one.1 k
        simp only [Finset.ext_iff, mem_filter_univ, mem_singleton] at k
        have ⟨j, l⟩ := (k e).2 rfl
        refine b e.edge e.edge_mem (isBridge_iff_forall_walk_mem_edges.2 fun p => ?_)
        obtain ⟨d, m, x, y⟩ := p.exists_boundary_dart (S c)ᶜ (by grind) (by simpa)
        obtain rfl := (k d).1 (by grind)
        exact List.mem_map_of_mem m
      rw [bipartiteAbove, filter_filter]
      simp at i
      grind) fun d _ => card_le_one.2 (by simp [S, bipartiteBelow]; grind)
  rw [f, ← Set.ncard_eq_toFinset_card'] at H
  change ¬_ < C.oddComponents.ncard
  omega
