import OMAStatements.S_oeis_a356457

open OMA.S_oeis_a356457

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a356457.main) := by
  intro h
  have hex : ∃ m, 0 < m ∧ representationCount m = 7 := ⟨887, by decide +kernel⟩
  have hm : IsLeast {x | 0 < x ∧ representationCount x = 7} (Nat.find hex) :=
    ⟨Nat.find_spec hex, fun _ hx => Nat.find_min' hex hx⟩
  have hle : Nat.find hex ≤ 311 :=
    (h 7 _ (by decide +kernel) hm).2.2 (show 0 < 311 ∧ 7 ≤ representationCount 311 from by decide +kernel)
  have hsmall : ∀ i : Fin 312, representationCount i.val ≠ 7 := by decide +kernel
  exact hsmall ⟨Nat.find hex, by omega⟩ (Nat.find_spec hex).2
