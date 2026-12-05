import OMAReductions.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1

-- Credit: @Oceanswave
/-! Direct proof of `opg-directed-cycle-of-length-twice-the-minimum-outdegree.R1.H2.R1.H1`:
for `k = 0` any vertex gives a length-0 path; for `k = 1`, following two out-arcs `v₀ → v₁ → v₂`
yields three pairwise distinct vertices because an oriented graph has no loops or 2-cycles. -/

theorem OMA.solution : OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1.H1 := by
  intro V _ hne G _ k hO _ hdeg hk
  obtain ⟨v₀⟩ := hne
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact ⟨fun _ => v₀, fun i j _ => Fin.ext (by omega), fun i => Fin.elim0 i⟩
  · have hout : ∀ v : V, ∃ w : V, G.Adj v w := fun v => by
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (hdeg v))
      exact ⟨w, (Finset.mem_filter.mp hw).2⟩
    obtain ⟨v₁, h01⟩ := hout v₀
    obtain ⟨v₂, h12⟩ := hout v₁
    have hne01 : v₀ ≠ v₁ := by rintro rfl; exact hO _ _ h01 h01
    have hne12 : v₁ ≠ v₂ := by rintro rfl; exact hO _ _ h12 h12
    have hne02 : v₀ ≠ v₂ := by rintro rfl; exact hO _ _ h01 h12
    let p : Fin 3 → V := fun i => match i.val with | 0 => v₀ | 1 => v₁ | _ => v₂
    refine ⟨p, ?_, ?_⟩
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
        first | rfl | exact (hne01 hij).elim | exact (hne01 hij.symm).elim |
          exact (hne12 hij).elim | exact (hne12 hij.symm).elim |
          exact (hne02 hij).elim | exact (hne02 hij.symm).elim
    · rintro ⟨i, hi⟩
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact h01
      · exact h12
