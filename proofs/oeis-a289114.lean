import OMAStatements.S_oeis_a289114
import Mathlib

namespace OMA.S_oeis_a289114

lemma aval : a 1 = 3 := by
  unfold a
  rw [← show Nat.count (fun i => W i = 1) (3 - 1) = 1 - 1 by decide +kernel,
    Nat.nth_count (p := fun i => W i = 1) (show W (3 - 1) = 1 by decide +kernel)]

end OMA.S_oeis_a289114

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289114.main) := by
  intro h
  obtain ⟨m, ⟨hm1, hm2⟩, _, h⟩ := h
  have h1 := h 1 (by norm_num)
  rw [OMA.S_oeis_a289114.aval] at h1
  have h2 := h1.2
  push_cast at h2
  norm_num at h2
