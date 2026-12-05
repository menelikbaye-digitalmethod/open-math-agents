import OMAStatements.S_oeis_a289113
import Mathlib
namespace OMA.S_oeis_a289113

lemma aval : a 3 = 4 := by
  unfold a
  rw [← show Nat.count (fun i => W i = 0) (4 - 1) = 3 - 1 by decide +kernel,
    Nat.nth_count (p := fun i => W i = 0) (show W (4 - 1) = 0 by decide +kernel)]

end OMA.S_oeis_a289113

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289113.main) := by
  intro h
  obtain ⟨m, ⟨hm1, hm2⟩, _, h⟩ := h
  have h1 := h 3 (by norm_num)
  rw [OMA.S_oeis_a289113.aval] at h1
  grind
