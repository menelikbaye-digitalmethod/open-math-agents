import OMAReductions.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1

/-!
# Erdős–Faber–Lovász conjecture for pairwise disjoint cliques

Proves `wp-erdos-faber-lovasz-conjecture-on-coloring-unions-of-cliques.R1.H1`: when the
`k` cliques `C i` of size `k` are pairwise disjoint and cover `V`, every vertex lies in a
unique clique, so enumerating each clique `C i ≃ Fin k` yields a proper `k`-coloring of
`unionGraph C`.
-/

open OMA.S_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques

theorem OMA.solution :
    OMA.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1.H1 := by
  intro V _ k C hcard _ hcov hdisj
  let e : (i : Fin k) → C i ≃ Fin k := fun i ↦
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard i])
  let cl : V → Fin k := fun v ↦ (hcov v).choose
  have hcl_mem (v : V) : v ∈ C (cl v) := (hcov v).choose_spec
  have hcl_eq {v : V} {i : Fin k} (hv : v ∈ C i) : cl v = i := by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj (cl v) i hne) (hcl_mem v) hv
  have hinj (i j : Fin k) (hij : i = j) (x : C i) (y : C j) (h : e i x = e j y) : x.1 = y.1 := by
    subst hij
    exact congrArg Subtype.val ((e i).injective h)
  refine ⟨SimpleGraph.Coloring.mk (fun v ↦ e (cl v) ⟨v, hcl_mem v⟩) ?_⟩
  intro x y hadj hcol
  rw [unionGraph, SimpleGraph.fromRel_adj] at hadj
  rcases hadj with ⟨hxy, ⟨i, hx, hy⟩ | ⟨i, hy, hx⟩⟩
  · exact hxy (hinj (cl x) (cl y) ((hcl_eq hx).trans (hcl_eq hy).symm) _ _ hcol)
  · exact hxy (hinj (cl x) (cl y) ((hcl_eq hx).trans (hcl_eq hy).symm) _ _ hcol)
