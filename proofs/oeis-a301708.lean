import OMAStatements.S_oeis_a301708
namespace OMA_A301708_Proof

open OMA.S_oeis_a301708 PowerSeries

theorem a_zero : a 0 = 1 := by
  unfold a
  simp
theorem refute : ¬ (type_of% @main) := by
  intro h
  have h0 := h 0
  rw [a_zero] at h0
  norm_num at h0

end OMA_A301708_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a301708.main) := OMA_A301708_Proof.refute
