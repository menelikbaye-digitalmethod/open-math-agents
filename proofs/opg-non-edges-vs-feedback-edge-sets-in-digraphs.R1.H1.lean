import OMAReductions.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1

-- Credit: @Oceanswave
/-! Direct proof of `opg-non-edges-vs-feedback-edge-sets-in-digraphs.R1.H1`: a digraph with no
non-adjacent pairs and no directed cycles of length at most 3 is a transitive tournament, hence
has no directed cycle of any length, so `F = ∅` is a valid feedback edge set. -/

theorem OMA.solution : OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1.H1 := by
  intro V _ _ G _ hc hne
  have hirr : ∀ u : V, ¬ G.Adj u u := fun u huu =>
    hc 1 (fun _ => u) (by omega) ⟨le_rfl, fun i j _ => Subsingleton.elim i j, fun _ => huu⟩
  have hasym : ∀ u v : V, G.Adj u v → ¬ G.Adj v u := fun u v huv hvu => by
    have hneuv : u ≠ v := by rintro rfl; exact hirr u huv
    let c : Fin 2 → V := fun i => match i.val with | 0 => u | _ => v
    refine hc 2 c (by omega) ⟨by omega, ?_, ?_⟩
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
        first | rfl | exact (hneuv hij).elim | exact (hneuv hij.symm).elim
    · rintro ⟨i, hi⟩
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · rw [finRotate_of_lt (show 0 < 1 by omega)]; exact huv
      · rw [finRotate_last']; exact hvu
  have hcomp : ∀ u v : V, u ≠ v → G.Adj u v ∨ G.Adj v u := fun u v huv => by
    by_contra h
    have hmem : (u, v) ∈ Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩
    rw [Finset.card_eq_zero.mp hne] at hmem; exact Finset.notMem_empty _ hmem
  have htrans : ∀ u v w : V, G.Adj u v → G.Adj v w → G.Adj u w := fun u v w huv hvw => by
    have hneuv : u ≠ v := by rintro rfl; exact hirr u huv
    have hnevw : v ≠ w := by rintro rfl; exact hirr v hvw
    have hneuw : u ≠ w := by rintro rfl; exact hasym u v huv hvw
    rcases hcomp u w hneuw with huw | hwu
    · exact huw
    · exfalso
      let c : Fin 3 → V := fun i => match i.val with | 0 => u | 1 => v | _ => w
      refine hc 3 c le_rfl ⟨by omega, ?_, ?_⟩
      · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
          first | rfl | exact (hneuv hij).elim | exact (hneuv hij.symm).elim |
            exact (hnevw hij).elim | exact (hnevw hij.symm).elim |
            exact (hneuw hij).elim | exact (hneuw hij.symm).elim
      · rintro ⟨i, hi⟩
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
        · rw [finRotate_of_lt (show 0 < 2 by omega)]; exact huv
        · rw [finRotate_of_lt (show 1 < 2 by omega)]; exact hvw
        · rw [finRotate_last']; exact hwu
  refine ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), fun m c hcyc => ?_, Nat.zero_le _⟩
  rcases hcyc with ⟨hm, _, hstep⟩
  rcases m with _ | n; · omega
  have hstepG : ∀ i : Fin (n + 1), G.Adj (c i) (c (finRotate (n + 1) i)) := fun i => (hstep i).1
  have hreach : ∀ k (hk : k ≤ n), 1 ≤ k →
      G.Adj (c ⟨0, Nat.zero_lt_succ n⟩) (c ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k
    induction k with
    | zero => intro _ h0; omega
    | succ k ih =>
      intro hk _
      have hadjk : G.Adj (c ⟨k, by omega⟩) (c ⟨k + 1, Nat.lt_succ_of_le hk⟩) := by
        have h := hstepG ⟨k, by omega⟩; rw [finRotate_of_lt (show k < n by omega)] at h; exact h
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact hadjk
      · exact htrans _ _ _ (ih (by omega) hkpos) hadjk
  have hlast : G.Adj (c ⟨n, Nat.lt_succ_self n⟩) (c ⟨0, Nat.zero_lt_succ n⟩) := by
    have h := hstepG ⟨n, Nat.lt_succ_self n⟩; rw [finRotate_last'] at h; exact h
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · exact hirr _ hlast
  · exact hirr _ (htrans _ _ _ (hreach n le_rfl hnpos) hlast)
