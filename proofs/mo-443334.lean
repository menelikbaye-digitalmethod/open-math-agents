import OMAStatements.S_mo_443334

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443334.main) := by
  intro h
  obtain ⟨⟨⟨x, y⟩, hc⟩⟩ := h (-5) (fun ⟨r, _⟩ => by nlinarith [sq_nonneg r]) ⟨2, 0⟩ ⟨1, 1⟩
  change _ = Ideal.span _ at hc
  have k z := SetLike.ext_iff.1 hc z
  simp only [Submodule.mem_inf, Ideal.mem_span_singleton] at k
  have N {a b : Zsqrtd (-5)} (h : a ∣ b) := map_dvd Zsqrtd.normMonoidHom h
  have a := N ((k _).2 dvd_rfl).1
  have b := N ((k _).2 dvd_rfl).2
  have c := N ((k ⟨6, 0⟩).1 ⟨⟨⟨3, 0⟩, by decide⟩, ⟨1, -1⟩, by decide⟩)
  have d := N ((k ⟨2, 2⟩).1 ⟨⟨⟨1, 1⟩, by decide⟩, ⟨2, 0⟩, by decide⟩)
  simp [Zsqrtd.normMonoidHom, Zsqrtd.norm] at a b c d
  have := Int.le_of_dvd (by decide) d
  obtain ⟨_, _, _, _⟩ : -4 ≤ x ∧ x ≤ 4 ∧ -2 ≤ y ∧ y ≤ 2 := by refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg x, sq_nonneg y]
  interval_cases y <;> interval_cases x <;> norm_num at *
