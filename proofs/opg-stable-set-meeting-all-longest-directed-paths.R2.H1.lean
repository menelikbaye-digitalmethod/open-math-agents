import OMAReductions.R_opg_stable_set_meeting_all_longest_directed_paths_R2

-- Step opg-stable-set-meeting-all-longest-directed-paths.R2.H1: hypothesis H1 of reduction opg-stable-set-meeting-all-longest-directed-paths.R2
-- Credit: @cee4rd
-- H1 := ∀ (N : ℕ) (D : Digraph (Fin N)), (∀ v, ¬ Relation.TransGen D.Adj v v) →     ∃ S : Set (Fin N), S.Pairwise (fun u v => ¬ D.Adj u v) ∧       ∀ (n : ℕ) (p : Fin (n + 1) → Fin N), IsDirectedPath D p →         (∀ (m : ℕ) (q : Fin (m + 1) → Fin N), IsDirectedPath D q → m ≤ n) →         ∃ i, p i ∈ S

-- The stable set is the set of sources (vertices with no incoming arc). A longest path must start
-- at a source: an arc into its first vertex either extends the path or closes a directed cycle.

open OMA.S_opg_stable_set_meeting_all_longest_directed_paths in
theorem OMA.solution : OMA.R_opg_stable_set_meeting_all_longest_directed_paths_R2.H1 := by
  intro N D hacyc
  refine ⟨{v | ∀ u, ¬ D.Adj u v}, fun a _ _ hb _ => hb a, fun n p hp hmax => ⟨0, fun u hu => ?_⟩⟩
  have reach (j : Fin (n+1)) : Relation.TransGen D.Adj u (p j) := by
    induction j using Fin.induction with
    | zero => exact .single hu
    | succ i ih => exact ih.tail (hp.2 i)
  have fresh : u ∉ Set.range p := fun ⟨j,hj⟩ => hacyc u (hj ▸ reach j)
  have path : IsDirectedPath D (Fin.cons u p) := by
    refine ⟨Fin.cons_injective_iff.mpr ⟨fresh,hp.1⟩, Fin.cases (by simpa using hu) fun j => ?_⟩
    rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
    exact hp.2 j
  have := hmax (n+1) _ path
  omega
