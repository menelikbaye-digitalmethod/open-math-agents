import OMAStatements.S_oeis_a285303
import Mathlib
namespace OMA.S_oeis_a285303

lemma aval : a 1 = 3 := by
  unfold a
  rw [← show Nat.count (fun i => W i = 1) (3 - 1) = 1 - 1 by decide +kernel,
    Nat.nth_count (p := fun i => W i = 1) (show W (3 - 1) = 1 by decide +kernel)]

end OMA.S_oeis_a285303

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285303.main) := by
  intro h
  obtain ⟨m, ⟨hm1, hm2⟩, _, h⟩ := h
  have h1 := h 1 (by norm_num)
  rw [OMA.S_oeis_a285303.aval] at h1
  grind
