import OMAStatements.S_mo_10752

open OMA.S_mo_10752

theorem OMA.solution : type_of% @OMA.S_mo_10752.main := by
  constructor
  · refine ⟨![![1,1,1,0], ![1,1,0,1], ![0,1,0,0], ![1,0,0,0]], ?_⟩
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · unfold Function.Injective window
      decide +kernel
    · simp [ZMod.card]
  · intro r c h w q _ _ a ha
    simpa [ZMod.card, Fintype.card_fun, ← pow_mul, Nat.mul_comm w h] using
      Fintype.card_congr (Equiv.ofBijective _ ha)
