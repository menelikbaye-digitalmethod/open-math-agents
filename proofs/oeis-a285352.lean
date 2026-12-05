import OMAStatements.S_oeis_a285352
import Mathlib
namespace OMA.S_oeis_a285352

lemma aval : a 3 = 5 := by
  unfold a
  rw [← show Nat.count (fun i => W i = 0) (5 - 1) = 3 - 1 by decide +kernel,
    Nat.nth_count (p := fun i => W i = 0) (show W (5 - 1) = 0 by decide +kernel)]

end OMA.S_oeis_a285352

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285352.main) := by
  intro h
  obtain ⟨m, ⟨hm1, hm2⟩, _, h⟩ := h
  have h1 := h 3 (by norm_num)
  rw [OMA.S_oeis_a285352.aval] at h1
  grind
