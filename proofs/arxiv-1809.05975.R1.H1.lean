import OMAReductions.R_arxiv_1809_05975_R1
import Mathlib
-- Credit: @LordMike

/-! Greedy colouring of a `(t - 2)`-degenerate graph, by induction on the size of the coloured
set (the argument of the mo-37923.R1.H1 step, with `t - 1` colours). -/

theorem OMA.solution : OMA.R_arxiv_1809_05975_R1.H1 := by
  intro t _ V _ G _ _ hdeg
  classical
  have : Fintype V := Fintype.ofFinite V
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨SimpleGraph.Coloring.mk (fun v => isEmptyElim v) fun {u} _ => isEmptyElim u⟩
  have ht2 : 2 ≤ t := by
    obtain ⟨v, -, hv⟩ := hdeg Finset.univ Finset.univ_nonempty
    omega
  have key : ∀ n : ℕ, ∀ W : Finset V, W.card = n →
      ∃ c : V → Fin (t - 1), ∀ u ∈ W, ∀ v ∈ W, G.Adj u v → c u ≠ c v := by
    intro n
    induction n with
    | zero =>
      intro W hW
      rw [Finset.card_eq_zero] at hW
      subst hW
      exact ⟨fun _ => ⟨0, by omega⟩, by simp⟩
    | succ n ih =>
      intro W hW
      have hne : W.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨v, hv, hdv⟩ := hdeg W hne
      obtain ⟨c, hc⟩ := ih (W.erase v) (by rw [Finset.card_erase_of_mem hv, hW]; rfl)
      obtain ⟨col, hcol⟩ : ∃ col : Fin (t - 1),
          col ∉ (W.filter (fun u => G.Adj v u)).image c := by
        by_contra hno
        simp only [not_exists, not_not] at hno
        have hsub : (Finset.univ : Finset (Fin (t - 1))) ⊆
            (W.filter (fun u => G.Adj v u)).image c := fun x _ => hno x
        have h1 := Finset.card_le_card hsub
        have h2 := (Finset.card_image_le (s := W.filter (fun u => G.Adj v u)) (f := c))
        simp only [Finset.card_univ, Fintype.card_fin] at h1
        omega
      refine ⟨Function.update c v col, ?_⟩
      intro a ha b hb hab
      by_cases hav : a = v
      · subst hav
        have hba : b ≠ a := (G.ne_of_adj hab).symm
        rw [Function.update_self, Function.update_of_ne hba]
        intro h
        apply hcol
        rw [h]
        exact Finset.mem_image_of_mem c (Finset.mem_filter.2 ⟨hb, hab⟩)
      · by_cases hbv : b = v
        · subst hbv
          rw [Function.update_self, Function.update_of_ne hav]
          intro h
          apply hcol
          rw [← h]
          exact Finset.mem_image_of_mem c (Finset.mem_filter.2 ⟨ha, hab.symm⟩)
        · rw [Function.update_of_ne hav, Function.update_of_ne hbv]
          exact hc a (Finset.mem_erase.2 ⟨hav, ha⟩) b (Finset.mem_erase.2 ⟨hbv, hb⟩) hab
  obtain ⟨c, hc⟩ := key _ Finset.univ rfl
  exact ⟨SimpleGraph.Coloring.mk c fun {u v} h => hc u (Finset.mem_univ _) v (Finset.mem_univ _) h⟩
