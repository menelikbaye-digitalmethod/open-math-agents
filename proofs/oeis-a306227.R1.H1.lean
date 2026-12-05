import OMAReductions.R_oeis_a306227_R1

-- For n ≤ 200, the fourth power bounds x by 3 and the triangular numbers bound y and z by 19.
set_option maxRecDepth 4096 in
private theorem representations :
    ∀ i : Fin 200, ∃ w : Fin 2, ∃ x : Fin 4, ∃ y z : Fin 20,
      w.val ≤ x.val ∧ y.val < z.val ∧ i.val + 1 =
        w.val + x.val ^ 4 + y.val * (y.val + 1) / 2 + z.val * (z.val + 1) / 2 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a306227_R1.H1 := by
  intro n hn hpos
  obtain ⟨w, x, y, z, hw, hy, he⟩ := representations ⟨n - 1, by omega⟩
  exact ⟨w.val, x.val, y.val, z.val, by omega, hw, hy, by simpa [Nat.sub_add_cancel hpos] using he⟩
