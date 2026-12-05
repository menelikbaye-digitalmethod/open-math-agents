import OMAStatements.S_mo_230382
-- Original accepted refutation: @cclyles (#25544).
-- Shorter proof: @Inference-Error.
-- The full-population sample is a singleton. The proposed bound is zero.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_230382.main) := by
  intro h
  have hx : 1 ≤ (5000 - 1 : ℕ).choose 5000 :=
    (h 5000 5000 (by decide) (by decide) (by decide)).2
      ⟨1, 4999, 1, by decide, by decide, by decide, by decide, by
        rw [show (5000 : ℕ) - 1 = 4999 by decide, Nat.choose_self, Nat.choose_self]⟩
  grind
