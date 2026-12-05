import OMAReductions.R_Erdos1199_erdos_1199_R1

-- Step Erdos1199.erdos_1199.R1.H1: hypothesis H1 of reduction Erdos1199.erdos_1199.R1
-- Credit: @ehsanmok

open scoped Pointwise

theorem OMA.solution : OMA.R_Erdos1199_erdos_1199_R1.H1 := by
  intro h color
  obtain ⟨a, b, ha, hab⟩ := h (fun n => decide (color n = 0))
  have hmono : StrictMono a := strictMono_nat_of_lt_succ ha
  refine ⟨Set.range a, Set.infinite_range_of_injective hmono.injective, ?_⟩
  have key : ∀ n ∈ Set.range a + Set.range a, decide (color n = 0) = b := by
    rintro n ⟨x, ⟨i, rfl⟩, y, ⟨j, rfl⟩, rfl⟩
    rcases le_total i j with hij | hij
    · exact hab i j hij
    · grind
  intro n hn m hm
  have h1 := key n hn
  have h2 := key m hm
  rw [← h2] at h1
  grind
