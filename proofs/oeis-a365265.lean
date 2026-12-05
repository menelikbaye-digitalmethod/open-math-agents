import OMAStatements.S_oeis_a365265

open OMA.S_oeis_a365265

lemma OMA.member882 : isA365265 882 := by
  refine ⟨⟨0, 21, ⟨10, rfl⟩, rfl⟩, ?_, ?_⟩
  · intro t ht hrow
    have hlen : srsRowLen 882 = 41 := by decide +kernel
    rw [hlen] at hrow
    have widths : ∀ j : Fin 41, 0 < srsLegWidth 882 (j.val + 1) := by
      decide +kernel
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    exact widths ⟨u, by omega⟩
  · decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a365265.main) := by
  intro h
  have hlarge : isA365265 7938 :=
    h.1 0 21 3 ⟨10, rfl⟩ OMA.member882 (by decide) ⟨1, rfl⟩ (by decide)
  have hwidth : srsLegWidth 7938 (srsRowLen 7938) = 3 := by decide +kernel
  exact (by decide : (3 : ℤ) ≠ 1) (hwidth.symm.trans hlarge.2.2)
