import OMAReductions.R_wp_ryser_s_conjecture_R1

/-!
# Ryser's conjecture for pairwise disjoint hypergraph edges

Proves `wp-ryser-s-conjecture.R1.H1`: when the edges of an `r`-partite hypergraph `H`
(`r ≥ 2`) are pairwise disjoint, `M = H` is already a matching, and picking the unique
vertex of each edge in part `0` forms a transversal `T` of size at most
`|H| ≤ (r - 1) * |M|`.
-/

theorem OMA.solution : OMA.R_wp_ryser_s_conjecture_R1.H1 := by
  intro r hr V _ _ part H hH hdisj
  let i₀ : Fin r := ⟨0, by omega⟩
  let pick : {e // e ∈ H} → V := fun e ↦ (hH e.1 e.2 i₀).exists.choose
  let T : Finset V := H.attach.image pick
  refine ⟨T, ?_, H, Finset.Subset.rfl, hdisj, ?_⟩
  · intro e he
    refine ⟨pick ⟨e, he⟩, Finset.mem_inter.mpr ⟨(hH e he i₀).exists.choose_spec.1, ?_⟩⟩
    exact Finset.mem_image_of_mem pick (Finset.mem_attach H ⟨e, he⟩)
  · calc T.card ≤ H.attach.card := Finset.card_image_le
      _ = H.card := Finset.card_attach
      _ = 1 * H.card := (Nat.one_mul _).symm
      _ ≤ (r - 1) * H.card := Nat.mul_le_mul_right H.card (by omega)
