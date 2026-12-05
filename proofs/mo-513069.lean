import OMAStatements.S_mo_513069

-- First formal refutation by @marcusbuffett, PR #60586.
-- For the primitive triple (1, 2, 2), every positive scaling sends the equal pair to zero.
open OMA.S_mo_513069 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_513069.main) := by
  intro h
  obtain ⟨s, hs, _, hcycle⟩ := h 1 2 2 (by decide) (by decide) (by decide) (by decide)
  have he := (hcycle s (by omega) (Nat.ModEq.refl s)).2.1
  rw [advance, Nat.mod_eq_zero_of_dvd ⟨s, by ring⟩, mul_one] at he
  omega
